import PrimeIntervals.Hall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Grimm.Powers
open Finset

noncomputable def heavy (d n : ℕ) := by
  classical
  exact n.primeFactors.filter (fun p => ∃ j : ℕ, d < p^j ∧ p^j ∣ n)

theorem separate {d x y p : ℕ} (hx : p ∈ heavy d x) (hy : p ∈ heavy d y)
    (hlt : x < y) (hd : y ≤ x+d) : False := by
  classical
  obtain ⟨_,j,hj,hj'⟩ := mem_filter.mp hx
  obtain ⟨_,k,hk,hk'⟩ := mem_filter.mp hy
  rcases le_total j k with h|h
  · have hdiv := Nat.dvd_sub (dvd_trans (pow_dvd_pow p h) hk') hj'
    have hle := Nat.le_of_dvd (by omega) hdiv
    omega
  · have hdiv := Nat.dvd_sub hk' (dvd_trans (pow_dvd_pow p h) hj')
    have hle := Nat.le_of_dvd (by omega) hdiv
    omega

theorem heavy_total {s : Finset ℕ} {d : ℕ} (h : MinimalDefect s)
    (hd : ∀ x ∈ s, ∀ y ∈ s, y ≤ x+d) :
    ∑ x ∈ s, (heavy d x).card < s.card := by
  classical
  have hp : (s : Set ℕ).PairwiseDisjoint (heavy d) := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro p ha hb
    rcases lt_or_gt_of_ne hne with e|e
    · exact separate ha hb e (hd x hx y hy)
    · exact separate hb ha e (hd y hy x hx)
  rw [← card_biUnion hp]
  apply lt_of_le_of_lt _ h.1
  apply card_le_card
  intro p hp'
  obtain ⟨x,hx,hp'⟩ := mem_biUnion.mp hp'
  exact mem_biUnion.mpr ⟨x,hx,(mem_filter.mp hp').1⟩

theorem small_pair (s : Finset ℕ) (score : ℕ → ℕ) (T : ℕ) (hs : 2 ≤ s.card)
    (h : ∑ i ∈ s, score i < T * s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ score x + score y < 2*T := by
  by_contra! hbad
  have hb : ∀ x ∈ s, (s.card - 1)*(2*T) + 2*score x ≤
      s.card * score x + ∑ i ∈ s, score i := by
    intro x hx
    have h1 : ∑ _y ∈ s.erase x, 2*T ≤ ∑ y ∈ s.erase x, (score x + score y) := by
      apply sum_le_sum
      intro y hy
      exact hbad x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
    rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul,card_erase_of_mem hx] at h1
    have h2 := sum_erase_add s score hx
    have h3 : (s.card - 1)*score x + score x = s.card * score x := by
      rw [← Nat.succ_mul, show (s.card - 1).succ = s.card by omega]
    omega
  have hsum := sum_le_sum hb
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      ← mul_sum, ← mul_sum] at hsum
  have hm := Nat.mul_lt_mul_of_pos_left h (show 0 < s.card - 1 by omega)
  have hsucc : s.card - 1 + 1 = s.card := by omega
  generalize s.card - 1 = k at hm hsucc hsum
  rw [← hsucc] at hm hsum
  nlinarith only [hm, hsum]

theorem two_members {s : Finset ℕ} {d : ℕ} (h : MinimalDefect s)
    (hd : ∀ x ∈ s, ∀ y ∈ s, y ≤ x+d) (hs : 2 ≤ s.card)
    (hw : 0 < ∑ x ∈ s, x.primeFactors.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
      (heavy d x).card + (heavy d y).card ≤ 2 ∧
      s.card * (x.primeFactors.card+y.primeFactors.card) <
        6 * ∑ i ∈ s, i.primeFactors.card := by
  let W := ∑ i ∈ s, i.primeFactors.card
  let f := fun i : ℕ => 2*W*(heavy d i).card + s.card*i.primeFactors.card
  have hl : ∑ i ∈ s, f i < 3*W*s.card := by
    simp only [f, sum_add_distrib, ← mul_sum]
    have hm := Nat.mul_lt_mul_of_pos_left (heavy_total h hd) (show 0 < 2*W by unfold W; omega)
    unfold W at *
    nlinarith only [hm]
  obtain ⟨x,hx,y,hy,hne,he⟩ := small_pair s f (3*W) hs hl
  refine ⟨x,hx,y,hy,hne,?_,?_⟩
  · by_contra! hb
    have hm := Nat.mul_le_mul_left (2*W) (show 3 ≤ (heavy d x).card + (heavy d y).card by omega)
    unfold f at he
    nlinarith only [he,hm,Nat.zero_le (s.card*x.primeFactors.card),Nat.zero_le (s.card*y.primeFactors.card)]
  · change _ < 6*W
    unfold f at he
    rw [mul_add]
    omega

end Grimm.Powers
