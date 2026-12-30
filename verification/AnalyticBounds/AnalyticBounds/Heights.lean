import PrimeIntervals.Two

/-! Section 2 of the prime-representatives paper. Split the two selected
integers into exceptional prime powers and residual factors. A height
estimate is stated with integer powers, so no rounding of the average
number of prime divisors enters this step. -/
namespace PrimeBounds
open Grimm Grimm.Powers Finset Real

noncomputable def residual (d n : ℕ) :=
  ∏ p ∈ n.primeFactors \ heavy d n, p ^ n.factorization p

noncomputable def exceptional (d n : ℕ) :=
  ∏ p ∈ heavy d n, p ^ n.factorization p

theorem split_row (d : ℕ) {n : ℕ} (hn : 0 < n) :
    residual d n * exceptional d n = n := by
  classical
  have hs : heavy d n ⊆ n.primeFactors := fun _ h => (mem_filter.mp h).1
  unfold residual exceptional
  rw [prod_sdiff hs]
  exact Nat.factorization_prod_pow_eq_self hn.ne'

theorem residual_bound {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    0 < residual d n ∧ residual d n ≤ d ^ n.primeFactors.card := by
  classical
  have hb : ∀ p ∈ n.primeFactors \ heavy d n, p ^ n.factorization p ≤ d := by
    intro p h
    obtain ⟨hp,he⟩ := mem_sdiff.mp h
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact le_of_not_gt (fun hlt => he (mem_filter.mpr
      ⟨hp,_,hlt,(hp'.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl⟩))
  unfold residual
  constructor
  · exact prod_pos fun p h => pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1).pos _
  · refine (prod_le_prod (fun _ _ => Nat.zero_le _) hb).trans ?_
    rw [prod_const]
    exact Nat.pow_le_pow_right hd (card_le_card sdiff_subset)

theorem light_row {s : Finset ℕ} {d : ℕ} (h : MinimalDefect s)
    (span : ∀ x ∈ s, ∀ y ∈ s, y ≤ x+d) :
    ∃ n ∈ s, heavy d n = ∅ := by
  by_contra! hn
  have hsum : ∑ _n ∈ s, 1 ≤ ∑ n ∈ s, (heavy d n).card :=
    sum_le_sum fun n h => card_pos.mpr (nonempty_iff_ne_empty.mpr (hn n h))
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  exact not_le.mpr (heavy_total h span) hsum

theorem obstruction_size {X : ℝ} (hx : 1 < X) {s : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (h : MinimalDefect s) (lo : ∀ n ∈ s, X ≤ n)
    (span : ∀ x ∈ s, ∀ y ∈ s, y ≤ x+d) :
    log X ≤ ((s.card:ℝ)-1) * log d := by
  obtain ⟨n,hn,he⟩ := light_row h span
  have hp : 0 < n := by exact_mod_cast (zero_lt_one.trans hx).trans_le (lo n hn)
  have hr := split_row d hp
  simp only [exceptional,he,prod_empty,mul_one] at hr
  have hs : n.primeFactors ⊆ support s := fun p ha => mem_biUnion.mpr ⟨n,hn,ha⟩
  have hle : n ≤ d^(support s).card := by
    have hh := (residual_bound hd hp).2
    rw [hr] at hh
    exact hh.trans (Nat.pow_le_pow_right hd (card_le_card hs))
  have hlog := log_le_log (zero_lt_one.trans hx)
    ((lo n hn).trans (show (n:ℝ) ≤ (d:ℝ)^(support s).card by exact_mod_cast hle))
  rw [Real.log_pow] at hlog
  rw [← (deletion h hn).2]
  push_cast
  simpa using hlog

theorem ratio_close {X : ℝ} (hX : 0 < X) {x y d : ℕ} (hxy : x ≠ y)
    (hy : X ≤ y) (h1 : x ≤ y+d) (h2 : y ≤ x+d) :
    0 < |(x:ℝ)/y - 1| ∧ |(x:ℝ)/y - 1| ≤ d/X := by
  have hp := hX.trans_le hy
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp]
  have hl : |(x:ℝ)-y| ≤ d := by
    have ha : (x:ℝ) ≤ y+(d:ℝ) := by exact_mod_cast h1
    have hb : (y:ℝ) ≤ x+(d:ℝ) := by exact_mod_cast h2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨div_pos (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hxy))) hp,
    div_le_div₀ (Nat.cast_nonneg _) hl hX hy⟩

theorem selected_height {s : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (h : MinimalDefect s) (lo : ∀ n ∈ s, 1 < n)
    (span : ∀ x ∈ s, ∀ y ∈ s, y ≤ x+d) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
      (heavy d x).card + (heavy d y).card ≤ 2 ∧
      x = residual d x * exceptional d x ∧ y = residual d y * exceptional d y ∧
      (residual d x * residual d y) ^ s.card ≤ d ^ (6 * ∑ i ∈ s, i.primeFactors.card) := by
  have hpos := lt_of_le_of_lt (Nat.zero_le _) h.1
  obtain ⟨n,hn⟩ := card_pos.mp hpos
  have hpn := Nat.nonempty_primeFactors.mpr (lo n hn)
  have hw := lt_of_lt_of_le (card_pos.mpr hpn)
    (single_le_sum (f := fun i : ℕ => i.primeFactors.card) (fun _ _ => Nat.zero_le _) hn)
  have hs : 2 ≤ s.card := by
    obtain ⟨p,hp⟩ := hpn
    have hh : 0 < (support s).card :=
      card_pos.mpr ⟨p,mem_biUnion.mpr ⟨n,hn,hp⟩⟩
    exact lt_of_lt_of_le (by omega : 1 < (support s).card+1) (Nat.succ_le_of_lt h.1)
  obtain ⟨x,hx,y,hy,hne,hh,hc⟩ := two_members h span hs hw
  have hxp := Nat.zero_lt_one.trans (lo x hx)
  have hyp := Nat.zero_lt_one.trans (lo y hy)
  refine ⟨x,hx,y,hy,hne,hh,(split_row d hxp).symm,(split_row d hyp).symm,?_⟩
  have hm := Nat.mul_le_mul (residual_bound hd hxp).2 (residual_bound hd hyp).2
  rw [← pow_add] at hm
  refine (Nat.pow_le_pow_left hm s.card).trans ?_
  rw [← pow_mul, Nat.mul_comm _ s.card]
  exact Nat.pow_le_pow_right hd hc.le


/-- Necessary size of every minimal failure at the exact proposed exponent. -/
theorem log_interval_size {X : ℝ} (hx : 1 < X) (hl : 1 ≤ log X)
    {s : Finset ℕ} (h : MinimalDefect s)
    (hb : ∀ n ∈ s, X ≤ n ∧ (n:ℝ) ≤ X + (log X)^(3.68812:ℝ)) :
    log X ≤ ((s.card:ℝ)-1) * (3.68812 * log (log X)) := by
  let D := (log X)^(3.68812:ℝ)
  have hp : 1 ≤ D := Real.one_le_rpow hl (by norm_num)
  have hd : 0 < ⌊D⌋₊ := Nat.le_floor (by simpa using hp)
  have span : ∀ x ∈ s, ∀ y ∈ s, y ≤ x+⌊D⌋₊ := by
    intro x hxx y hyy
    by_cases he : y ≤ x
    · omega
    have he' : y-x ≤ ⌊D⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub (by omega : x ≤ y)]
      unfold D
      linarith [(hb y hyy).2,(hb x hxx).1]
    omega
  have hcard : (1:ℝ) ≤ s.card := by
    exact_mod_cast (show 1 ≤ s.card from Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt h.1))
  have hd' : (0:ℝ) < ⌊D⌋₊ := by exact_mod_cast hd
  have hh := log_le_log hd' (Nat.floor_le (zero_le_one.trans hp))
  unfold D at hh
  rw [log_rpow (log_pos hx)] at hh
  exact (obstruction_size hx hd h (fun n hn => (hb n hn).1) span).trans
    (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hcard))

end PrimeBounds
