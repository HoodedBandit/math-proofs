import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The two divisibilities in the exact-equality part of Lemma 4.
No assumption on the order of the valuations is required. -/
namespace SmoothSpacing
open Nat

theorem clear_factor {n m : ℕ} (hn : n ≠ 0) (h : n ∣ m) (v : ℕ) :
    (m:ℝ) * (v/n : ℝ) = ((m/n:ℕ):ℝ) * v := by
  have hh : ((m/n:ℕ):ℝ) * n = m := by exact_mod_cast Nat.div_mul_cancel h
  field_simp

theorem denominator_dvd {a b c d u v w t : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hu : u.Coprime a)
    (h : (u:ℝ)/a + (v:ℝ)/b = (w:ℝ)/c + (t:ℝ)/d) :
    a ∣ b.lcm (c.lcm d) := by
  let m := b.lcm (c.lcm d)
  have hb' : b ∣ m := dvd_lcm_left _ _
  have hc' : c ∣ m := (dvd_lcm_left _ _).trans (dvd_lcm_right _ _)
  have hd' : d ∣ m := (dvd_lcm_right _ _).trans (dvd_lcm_right _ _)
  let z : ℤ := ((m/c:ℕ):ℤ)*w + ((m/d:ℕ):ℤ)*t - ((m/b:ℕ):ℤ)*v
  have hz : (m:ℝ) * ((u:ℝ)/a) = z := by
    unfold z
    simp only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
    have hh := congrArg (fun y : ℝ => (m:ℝ)*y) h
    dsimp only at hh
    rw [mul_add,mul_add,clear_factor hb hb' v,clear_factor hc hc' w,
      clear_factor hd hd' t] at hh
    exact eq_sub_of_add_eq hh
  rw [← mul_div_assoc,div_eq_iff (by positivity : (a:ℝ) ≠ 0),mul_comm (z:ℝ)] at hz
  have he : (m:ℤ)*u = a*z := by exact_mod_cast hz
  have he' : (a:ℤ) ∣ ((m*u:ℕ):ℤ) := ⟨z,by push_cast; exact he⟩
  exact hu.symm.dvd_of_dvd_mul_right (by exact_mod_cast he' : a ∣ m*u)

set_option maxHeartbeats 1500000 in
theorem valuation_bounds (a b c d : ℕ)
    (h₁ : a ≤ max b (max c d)) (h₂ : b ≤ max a (max c d))
    (h₃ : c ≤ max d (max a b)) (h₄ : d ≤ max c (max a b)) :
    2*max a (max b (max c d)) ≤ a+b+c+d ∧
    8*max a (max b (max c d)) +
      2*(min a b + min a c + min a d + min b c + min b d + min c d) ≤
      5*(a+b+c+d) := by
  omega

theorem le_max_three {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (h : a ∣ b.lcm (c.lcm d)) (p : ℕ) :
    a.factorization p ≤ max (b.factorization p)
      (max (c.factorization p) (d.factorization p)) := by
  have hf := (factorization_le_iff_dvd ha (lcm_ne_zero hb (lcm_ne_zero hc hd))).mpr h p
  rwa [factorization_lcm hb (lcm_ne_zero hc hd),factorization_lcm hc hd,
    Finsupp.sup_apply,Finsupp.sup_apply] at hf


theorem denominator_products {a b c d u v w t : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hu : u.Coprime a) (hv : v.Coprime b) (hw : w.Coprime c) (ht : t.Coprime d)
    (h : (u:ℝ)/a + (v:ℝ)/b = (w:ℝ)/c + (t:ℝ)/d) :
    let Q := a.lcm (b.lcm (c.lcm d))
    let G := a.gcd b * a.gcd c * a.gcd d * b.gcd c * b.gcd d * c.gcd d
    Q^2 ∣ a*b*c*d ∧ Q^8 * G^2 ∣ (a*b*c*d)^5 := by
  have h₁ := denominator_dvd ha hb hc hd hu h
  have h₂ := denominator_dvd hb ha hc hd hv ((add_comm _ _).trans h)
  have h₃ := denominator_dvd hc hd ha hb hw h.symm
  have h₄ := denominator_dvd hd hc ha hb ht ((add_comm _ _).trans h.symm)
  have he (p : ℕ) := valuation_bounds _ _ _ _ (le_max_three ha hb hc hd h₁ p)
    (le_max_three hb ha hc hd h₂ p) (le_max_three hc hd ha hb h₃ p)
    (le_max_three hd hc ha hb h₄ p)
  dsimp only
  have hQ := lcm_ne_zero ha (lcm_ne_zero hb (lcm_ne_zero hc hd))
  have hg (x : ℕ) {y : ℕ} (hy : y ≠ 0) : y.gcd x ≠ 0 :=
    (gcd_pos_of_pos_left x (Nat.pos_of_ne_zero hy)).ne'
  have hab := hg b ha
  have hac := hg c ha
  have had := hg d ha
  have hbc := hg c hb
  have hbd := hg d hb
  have hcd := hg d hc
  constructor
  · apply (factorization_le_iff_dvd (by positivity) (by positivity)).mp
    intro p
    rw [factorization_pow,factorization_lcm ha (lcm_ne_zero hb (lcm_ne_zero hc hd)),
      factorization_lcm hb (lcm_ne_zero hc hd),factorization_lcm hc hd,
      factorization_mul (by positivity) hd,factorization_mul (by positivity) hc,
      factorization_mul ha hb]
    simpa only [Finsupp.smul_apply,Finsupp.add_apply,Finsupp.sup_apply,smul_eq_mul] using (he p).1
  · apply (factorization_le_iff_dvd (by positivity) (by positivity)).mp
    intro p
    rw [factorization_mul (by positivity) (by positivity),factorization_pow,
      factorization_pow,factorization_pow,
      factorization_lcm ha (lcm_ne_zero hb (lcm_ne_zero hc hd)),
      factorization_lcm hb (lcm_ne_zero hc hd),factorization_lcm hc hd,
      factorization_mul (by positivity) hcd,factorization_mul (by positivity) hbd,
      factorization_mul (by positivity) hbc,factorization_mul (by positivity) had,
      factorization_mul hab hac,factorization_gcd ha hb,factorization_gcd ha hc,
      factorization_gcd ha hd,factorization_gcd hb hc,factorization_gcd hb hd,
      factorization_gcd hc hd,factorization_mul (by positivity) hd,
      factorization_mul (by positivity) hc,factorization_mul ha hb]
    simpa only [Finsupp.smul_apply,Finsupp.add_apply,Finsupp.sup_apply,
      Finsupp.inf_apply,smul_eq_mul] using (he p).2

end SmoothSpacing
