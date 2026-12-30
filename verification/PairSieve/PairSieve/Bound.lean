import PairSieve.Budgets

namespace PairSieve
open Finset

def reward (r : Row) (s : Site) : ℤ :=
  ∑ t ∈ s.pairs, phi r s.single.card (s.avoid t).card
    (competitors s.other t (s.avoid t) Nat.primeFactors).card

def correct (r : Row) (s : Site) : ℤ :=
  slack r 0 s.single.card s.other.card - reward r s

def capacity (s : Site) : ℤ := 2 * (s.single.card : ℤ) + s.other.card

def score (r : Row) (s : Site) (w : ℤ) : ℤ := 6*r.den*w - correct r s

theorem basic_rows : rows.all (fun r => decide (0 < r.den ∧ 0 ≤ r.c)) = true := by
  decide +kernel

theorem signs {r : Row} (hr : r ∈ rows) : 0 < r.den ∧ 0 ≤ r.c :=
  of_decide_eq_true (List.all_eq_true.mp basic_rows r hr)

def Shape (s : Site) : Prop :=
  s.single.card ≤ 4 ∧ (s.single.card = 4 → s.other.card = 0)

instance (s : Site) : Decidable (Shape s) := by unfold Shape; infer_instance

variable {B Q R n : ℕ} {s : Site} {r : Row}

theorem capped_point (hr : r ∈ rows) (hs : Valid B Q R n s)
    (hshape : Shape s) {e : ℤ} (he : e = 0 ∨ e = 1) :
    score r s (e*capacity s) ≤ 6*r.c*e := by
  obtain ⟨h₁,h₂⟩ := hshape
  have hrew : reward r s ≤ slack r e s.single.card s.other.card := by
    unfold reward
    apply subtract_stars s.pairs (fun t => ↑(s.avoid t).card)
      (fun t => ↑(competitors s.other t (s.avoid t) Nat.primeFactors).card)
      hr he (by omega) (by omega) (by omega) (by omega)
    · intro t ht
      refine ⟨by omega, by omega, ?_⟩
      intro hk
      have heq : s.avoid t = ∅ := card_eq_zero.mp (by omega)
      rw [heq]
      exact competitors_empty (hs.marked t ht).1 (hs.marked t ht).2 Nat.primeFactors
    · intro hj
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨sa,ca⟩ := hs.marked _ ha
      obtain ⟨sb,cb⟩ := hs.marked _ hb
      exact (eq_of_subset_of_card_le sa (by omega)).trans
        (eq_of_subset_of_card_le sb (by omega)).symm
  unfold score capacity correct slack at *
  linarith only [hrew]

theorem capped_bound (hr : r ∈ rows) (hs : Valid B Q R n s)
    (hshape : Shape s) {w u : ℤ} (hu : 0 ≤ u)
    (hw : w ≤ capacity s) (hz : u = 0 → w ≤ 0) :
    score r s w ≤ 6*r.c*u := by
  have hd := (signs hr).1
  have hc := (signs hr).2
  by_cases h : u = 0
  · have ht := capped_point hr hs hshape (e := 0) (Or.inl rfl)
    have hn := mul_nonpos_of_nonneg_of_nonpos hd.le (hz h)
    rw [h]
    unfold score at *
    linarith only [hn,ht]
  · have ht := capped_point hr hs hshape (e := 1) (Or.inr rfl)
    have hn := mul_le_mul_of_nonneg_left hw hd.le
    have hp := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) hc
    unfold score at *
    linarith only [hn,ht,hp]

theorem pointwise (hr : r ∈ rows) (hs : Valid B Q R n s) (hq : 0 < Q) (hqb : Q ≤ B)
    (hbig : (large B n).Nonempty) {e : ℤ} (he : e = 0 ∨ e = 1) :
    score r s (e*capacity s) ≤ 6*r.c*e := by
  obtain ⟨p,hp⟩ := hbig
  exact capped_point hr hs (limits_of_prime hs hq hqb hp) he

theorem local_bound (hr : r ∈ rows) (hs : Valid B Q R n s) (hq : 0 < Q) (hqb : Q ≤ B)
    (hbig : (large B n).Nonempty) {w u : ℤ} (hu : 0 ≤ u)
    (hw : w ≤ capacity s) (hz : u = 0 → w ≤ 0) :
    score r s w ≤ 6*r.c*u := by
  obtain ⟨p,hp⟩ := hbig
  exact capped_bound hr hs (limits_of_prime hs hq hqb hp) hu hw hz

/-- A signed estimate using a freely chosen test cost u. The cap can
be selected without a separate estimate for the smooth terms. -/
theorem finite_bound {I : Finset ℕ} (site : ℕ → Site) (w u : ℕ → ℤ) (M : ℤ)
    (hr : r ∈ rows) (hq : 0 < Q) (hqb : Q ≤ B)
    (hs : ∀ n ∈ I, Valid B Q R n (site n))
    (hu : ∀ n ∈ I, 0 ≤ u n)
    (hw : ∀ n ∈ I, w n ≤ capacity (site n))
    (hz : ∀ n ∈ I, (large B n).Nonempty → u n = 0 → w n ≤ 0) :
    (∑ n ∈ I, min M (score r (site n) (w n))) - 6*r.c*(∑ n ∈ I, u n) ≤
      M * ((smooth I B).card : ℤ) := by
  have hc := (signs hr).2
  rw [mul_sum,← sum_sub_distrib]
  have he : M * ((smooth I B).card : ℤ) =
      ∑ n ∈ I, if large B n = ∅ then M else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [he]
  apply sum_le_sum
  intro n hn
  split
  · have hpos := mul_nonneg (show 0 ≤ 6*r.c by omega) (hu n hn)
    exact le_trans (sub_le_self _ hpos) (min_le_left _ _)
  · rename_i h
    have hbig := nonempty_iff_ne_empty.mpr h
    have hl := local_bound hr (hs n hn) hq hqb hbig (hu n hn) (hw n hn) (hz n hn hbig)
    exact sub_nonpos.mpr ((min_le_right _ _).trans hl)

/-- Unconditional incidence version. The cost is the number of distinct
large prime factors, counted with incidence multiplicity across I. -/
theorem divisor_sieve {I : Finset ℕ} (site : ℕ → Site) (M : ℤ)
    (hr : r ∈ rows) (hq : 0 < Q) (hqb : Q ≤ B)
    (hs : ∀ n ∈ I, Valid B Q R n (site n)) :
    (∑ n ∈ I, min M (score r (site n) (capacity (site n)))) -
      6*r.c*(∑ n ∈ I, ((large B n).card : ℤ)) ≤ M * ((smooth I B).card : ℤ) := by
  apply finite_bound _ _ _ _ hr hq hqb hs (fun _ _ => by omega) (fun _ _ => le_rfl)
  intro n _ hb hz
  have ht := card_pos.mpr hb
  omega

end PairSieve

