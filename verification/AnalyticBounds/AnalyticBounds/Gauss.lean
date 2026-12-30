import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
open Finset ZMod DirichletCharacter
open scoped ComplexConjugate

/-! Primitive Dirichlet characters over arbitrary positive moduli. Compute
the norm of the Gauss sum by inversion at -1. -/
namespace PrimeBounds
variable {q : ℕ} [NeZero q]

theorem conj_add (a : ZMod q) : conj (stdAddChar a) = stdAddChar (-a) := by
  rw [AddChar.map_neg_eq_inv,Complex.inv_eq_conj (by rw [stdAddChar_apply]; simp)]

omit [NeZero q] in
theorem conj_char (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    conj (χ a) = χ⁻¹ a :=
  MulChar.star_apply' χ a

theorem gauss_sq (χ : DirichletCharacter ℂ q) (hχ : IsPrimitive χ) :
    ‖gaussSum χ stdAddChar‖^2 = (q:ℝ) := by
  have h := congrFun (dft_dft (χ : ZMod q → ℂ)) (-1)
  simp only [neg_neg,map_one,smul_eq_mul,mul_one] at h
  rw [dft_apply] at h
  simp only [hχ.fourierTransform_eq_inv_mul_gaussSum,mul_neg_one,neg_neg,
    smul_eq_mul,← mul_assoc,← sum_mul] at h
  have he : ∑ j : ZMod q, stdAddChar j * χ⁻¹ (-j) = conj (gaussSum χ stdAddChar) := by
    rw [gaussSum,map_sum]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun j => by
      simp only [Equiv.neg_apply,map_mul,conj_add,conj_char,neg_neg,mul_comm])
  rw [he,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

theorem dual_identity (χ : DirichletCharacter ℂ q) (hχ : IsPrimitive χ) (a : ZMod q) :
    ∑ j : ZMod q, χ j * stdAddChar (j*a) = conj (χ a) * gaussSum χ stdAddChar := by
  rw [conj_char,← gaussSum_mulShift_of_isPrimitive _ hχ,gaussSum]
  apply sum_congr rfl
  intro j _
  rw [AddChar.mulShift_apply]
  simp [mul_comm]

omit [NeZero q] in
theorem conj_unit (χ : DirichletCharacter ℂ q) {a : ZMod q} (ha : IsUnit a) :
    conj (χ a) = χ a⁻¹ := by
  obtain ⟨u,rfl⟩ := ha
  rw [conj_char,MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]

theorem character_orthogonal {a : ZMod q} (ha : IsUnit a) (b : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, conj (χ a) * χ b =
      if a = b then (q.totient:ℂ) else 0 := by
  simp_rw [conj_unit _ ha]
  exact sum_char_inv_mul_char_eq ℂ ha b


noncomputable def charSum (J : Finset (ZMod q)) (b : ZMod q → ℂ)
    (χ : DirichletCharacter ℂ q) := ∑ j ∈ J, χ j * b j

theorem recover (J : Finset (ZMod q)) (b : ZMod q → ℂ) {a : ZMod q}
    (ha : IsUnit a) (hj : a ∈ J) :
    ∑ χ : DirichletCharacter ℂ q, conj (χ a) * charSum J b χ =
      (q.totient:ℂ) * b a := by
  simp only [charSum,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.sum_mul,character_orthogonal ha]
  rw [sum_eq_single_of_mem a hj]
  · simp
  · intro i _ h
    rw [if_neg h.symm,zero_mul]

theorem char_parseval (J : Finset (ZMod q)) (b : ZMod q → ℂ)
    (hu : ∀ a ∈ J, IsUnit a) :
    ∑ χ : DirichletCharacter ℂ q, ‖charSum J b χ‖^2 =
      (q.totient:ℝ) * ∑ a ∈ J, ‖b a‖^2 := by
  apply Complex.ofReal_injective
  have he (χ : DirichletCharacter ℂ q) : ((‖charSum J b χ‖^2:ℝ):ℂ) =
      ∑ a ∈ J, (conj (χ a)*charSum J b χ)*conj (b a) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    rw [show conj (charSum J b χ) = ∑ a ∈ J, conj (χ a*b a) from
      map_sum _ _ _,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul]
    ring
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_sum,Finset.mul_sum]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← Finset.sum_mul,recover J b (hu a ha) ha,mul_assoc,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

noncomputable def units (q : ℕ) [NeZero q] : Finset (ZMod q) := by
  classical
  exact univ.filter IsUnit

noncomputable def additive (s : Finset ℤ) (c : ℤ → ℂ) (f : ℤ → ZMod q)
    (a : ZMod q) : ℂ := ∑ n ∈ s, conj (c n) * stdAddChar (a*f n)

noncomputable def twisted (s : Finset ℤ) (c : ℤ → ℂ) (f : ℤ → ZMod q)
    (χ : DirichletCharacter ℂ q) : ℂ := ∑ n ∈ s, c n * χ (f n)

theorem twisted_expansion (s : Finset ℤ) (c : ℤ → ℂ) (f : ℤ → ZMod q)
    (χ : DirichletCharacter ℂ q) (hχ : IsPrimitive χ) :
    charSum (units q) (additive s c f) χ =
      conj (twisted s c f χ) * gaussSum χ stdAddChar := by
  classical
  unfold charSum
  rw [sum_subset (subset_univ (units q)) (by
    intro a ha hn
    have hh : ¬IsUnit a := fun h => hn (mem_filter.mpr ⟨ha,h⟩)
    rw [MulChar.map_nonunit _ hh,zero_mul])]
  simp only [additive,twisted,Finset.mul_sum,map_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [map_mul,mul_assoc,← dual_identity χ hχ (f n),Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem primitive_bound (s : Finset ℤ) (c : ℤ → ℂ) (f : ℤ → ZMod q)
    (X : Finset (DirichletCharacter ℂ q)) (hx : ∀ χ ∈ X, IsPrimitive χ) :
    ∑ χ ∈ X, ‖twisted s c f χ‖^2 ≤ ∑ a ∈ units q, ‖additive s c f a‖^2 := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  have he (χ : DirichletCharacter ℂ q) (h : χ ∈ X) :
      (q:ℝ)*‖twisted s c f χ‖^2 = ‖charSum (units q) (additive s c f) χ‖^2 := by
    rw [twisted_expansion s c f χ (hx χ h),norm_mul,Complex.norm_conj,mul_pow,
      gauss_sq χ (hx χ h),mul_comm]
  rw [sum_congr rfl he]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [char_parseval (units q) (additive s c f) (fun _ ha => (mem_filter.mp ha).2)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q)
    (sum_nonneg fun _ _ => sq_nonneg _)

end PrimeBounds
