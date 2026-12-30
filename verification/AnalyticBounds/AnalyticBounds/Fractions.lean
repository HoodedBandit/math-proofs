import AnalyticBounds.Additive

/-! Reduce the additive frequencies jl/q for a common step l coprime
to each denominator. The determinant is a nonzero integer, giving
spacing at least 1/Q². -/
namespace PrimeBounds
open Finset

def Reduced (Q a q : ℕ) := a < q ∧ q ≤ Q ∧ a.Coprime q

theorem reduced_eq {Q a b q r : ℕ} (h : Reduced Q a q) (h' : Reduced Q b r)
    (he : a*r = b*q) : a = b ∧ q = r := by
  have hq : q ∣ r := h.2.2.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left q b)
  have hr : r ∣ q := h'.2.2.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left r a)
  have heq := Nat.dvd_antisymm hq hr
  subst r
  exact ⟨Nat.eq_of_mul_eq_mul_right ((Nat.zero_le a).trans_lt h.1) he,rfl⟩

theorem fraction_gap {Q a b q r : ℕ} (h : Reduced Q a q) (h' : Reduced Q b r)
    (hne : ¬(a = b ∧ q = r)) :
    1/(Q:ℝ)^2 ≤ |(a:ℝ)/q - (b:ℝ)/r| := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (Nat.zero_le a).trans_lt h.1
  have hr : 0 < (r:ℝ) := by exact_mod_cast (Nat.zero_le b).trans_lt h'.1
  have hd : (q:ℝ) * r ≤ (Q:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul h.2.1 h'.2.1
  have ha : 1 ≤ |(a:ℝ)*r - (b:ℝ)*q| := by
    rcases lt_or_gt_of_ne (show a*r ≠ b*q from fun he => hne (reduced_eq h h' he)) with ht|ht
    · have hb : (a:ℝ)*r+1 ≤ (b:ℝ)*q := by exact_mod_cast Nat.succ_le_of_lt ht
      linarith [neg_le_abs ((a:ℝ)*r - (b:ℝ)*q)]
    · have hb : (b:ℝ)*q+1 ≤ (a:ℝ)*r := by exact_mod_cast Nat.succ_le_of_lt ht
      linarith [le_abs_self ((a:ℝ)*r - (b:ℝ)*q)]
  rw [div_sub_div _ _ hq.ne' hr.ne',abs_div,abs_of_pos (mul_pos hq hr)]
  rw [mul_comm (b:ℝ) (q:ℝ)] at ha
  exact div_le_div₀ (abs_nonneg _) ha (mul_pos hq hr) hd

theorem fraction_arc {Q a q : ℕ} (h : Reduced Q a q) :
    0 ≤ (a:ℝ)/q ∧ (a:ℝ)/q + 1/(Q:ℝ)^2 ≤ 1 := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (Nat.zero_le a).trans_lt h.1
  have hp : 0 < Q := (Nat.zero_le a).trans_lt (h.1.trans_le h.2.1)
  have hd : (q:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast h.2.1.trans (Nat.le_self_pow (by decide) Q)
  refine ⟨by positivity,(add_le_add le_rfl (one_div_le_one_div_of_le hq hd)).trans ?_⟩
  rw [← add_div,div_le_iff₀ hq,one_mul]
  exact_mod_cast Nat.succ_le_of_lt h.1

theorem scaled_reduced {Q a q l : ℕ} (h : Reduced Q a q) (hl : l.Coprime q) :
    Reduced Q (a*l%q) q := by
  refine ⟨Nat.mod_lt _ ((Nat.zero_le a).trans_lt h.1),h.2.1,?_⟩
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec q (a*l)]
  exact (h.2.2.mul hl).symm

theorem scaled_injective {Q a b q r l : ℕ} (h : Reduced Q a q) (h' : Reduced Q b r)
    (hl : l.Coprime q) (he : a*l%q = b*l%r ∧ q = r) :
    a = b ∧ q = r := by
  obtain ⟨he,rfl⟩ := he
  have hh : a ≡ b [MOD q] := Nat.ModEq.cancel_right_of_coprime hl.symm he
  change a%q = b%q at hh
  rw [Nat.mod_eq_of_lt h.1,Nat.mod_eq_of_lt h'.1] at hh
  exact ⟨hh,rfl⟩

theorem progression_sieve (u : Finset (ℕ × ℕ)) {Q l : ℕ} (hq : 0 < Q)
    (hu : ∀ i ∈ u, Reduced Q i.1 i.2 ∧ l.Coprime i.2)
    (s : Finset ℤ) (c : ℤ → ℂ) {M : ℝ} (hp : 0 < M) (hm : ∀ n ∈ s, |(n:ℝ)| ≤ M) :
    ∑ i ∈ u, ‖trig s c (((i.1*l%i.2:ℕ):ℝ)/i.2)‖^2 ≤
      ((Q:ℝ)^2 + 4*Real.pi*M) * energy s c := by
  let x := fun i : ℕ × ℕ => ((i.1*l%i.2:ℕ):ℝ)/i.2
  have hr (i : ℕ × ℕ) (hi : i ∈ u) := scaled_reduced (hu i hi).1 (hu i hi).2
  have hs : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → 1/(Q:ℝ)^2 ≤ |x i-x j| := by
    intro i hi j hj hne
    apply fraction_gap (hr i hi) (hr j hj)
    intro he
    obtain ⟨h₁,h₂⟩ := scaled_injective (hu i hi).1 (hu j hj).1 (hu i hi).2 he
    exact hne (Prod.ext h₁ h₂)
  simpa only [one_div,inv_inv,x] using additive_sieve u x (by positivity)
    (fun i hi => fraction_arc (hr i hi)) hs s c hp hm

end PrimeBounds
