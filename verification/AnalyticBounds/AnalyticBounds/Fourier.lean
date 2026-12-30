import AnalyticBounds.Sampling
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Parseval and differentiation on a single period for the finite
Fourier sums in §12 of the prime-representatives paper. -/
namespace PrimeBounds
open Complex MeasureTheory intervalIntegral Finset
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section

def freq (n : ℤ) : ℂ := (n:ℂ) * (2 * Real.pi * I)
def wave (n : ℤ) (t : ℝ) := exp ((t:ℂ) * freq n)

theorem wave_deriv (n : ℤ) (t : ℝ) : HasDerivAt (wave n) (wave n t * freq n) t := by
  simpa [wave] using ((hasDerivAt_id' t).ofReal_comp.mul_const (freq n)).cexp

theorem wave_cont (n : ℤ) : Continuous (wave n) :=
  continuous_iff_continuousAt.mpr fun t => (wave_deriv n t).continuousAt

theorem wave_mean (n : ℤ) : (∫ t in (0:ℝ)..1, wave n t) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn,wave,freq]
  rw [if_neg hn]
  have hne : freq n ≠ 0 := by
    unfold freq
    exact mul_ne_zero (by exact_mod_cast hn)
      (mul_ne_zero (by exact_mod_cast (by positivity : (2:ℝ)*Real.pi ≠ 0)) I_ne_zero)
  have he := integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun t _ => wave_deriv n t)
    (((wave_cont n).mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at he
  apply mul_right_cancel₀ hne
  rw [he]
  simp [wave,freq,exp_int_mul_two_pi_mul_I]

theorem wave_orthogonal (n m : ℤ) :
    (∫ t in (0:ℝ)..1, wave n t * conj (wave m t)) = if n = m then 1 else 0 := by
  have he (t : ℝ) : wave n t * conj (wave m t) = wave (n-m) t := by
    unfold wave freq
    rw [← exp_conj,← exp_add]
    congr 1
    simp only [map_mul,conj_ofReal,map_intCast,map_ofNat,conj_I,Int.cast_sub]
    ring
  simp_rw [he]
  simp only [wave_mean,sub_eq_zero]

def trig (s : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) := ∑ n ∈ s, c n * wave n t
def dc (c : ℤ → ℂ) (n : ℤ) := c n * freq n
def energy (s : Finset ℤ) (c : ℤ → ℂ) : ℝ := ∑ n ∈ s, ‖c n‖^2

theorem trig_deriv (s : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    HasDerivAt (trig s c) (trig s (dc c) t) t := by
  unfold trig
  apply HasDerivAt.sum
  intro i _
  convert (wave_deriv i t).const_mul (c i) using 1
  unfold dc
  ring

theorem trig_cont (s : Finset ℤ) (c : ℤ → ℂ) : Continuous (trig s c) :=
  continuous_iff_continuousAt.mpr fun t => (trig_deriv s c t).continuousAt

theorem coefficient_integral (s : Finset ℤ) (c : ℤ → ℂ) {n : ℤ} (hn : n ∈ s) :
    (∫ t in (0:ℝ)..1, trig s c t * conj (wave n t)) = c n := by
  have hi (m : ℤ) (_ : m ∈ s) : IntervalIntegrable
      (fun t => c m * wave m t * conj (wave n t)) volume 0 1 :=
    ((continuous_const.mul (wave_cont m)).mul
      (continuous_star.comp (wave_cont n))).intervalIntegrable _ _
  simp only [trig,Finset.sum_mul]
  rw [integral_finset_sum hi,sum_eq_single_of_mem n hn]
  · simp only [mul_assoc,intervalIntegral.integral_const_mul,wave_orthogonal,if_true,mul_one]
  · intro m _ hmn
    simp only [mul_assoc,intervalIntegral.integral_const_mul,wave_orthogonal,if_neg hmn,mul_zero]

theorem parseval (s : Finset ℤ) (c : ℤ → ℂ) :
    (∫ t in (0:ℝ)..1, ‖trig s c t‖^2) = energy s c := by
  have he (t : ℝ) : ((‖trig s c t‖^2:ℝ):ℂ) =
      ∑ n ∈ s, (trig s c t * conj (wave n t)) * conj (c n) := by
    rw [← normSq_eq_norm_sq,← mul_conj]
    rw [show conj (trig s c t) = ∑ n ∈ s, conj (c n * wave n t) from
      map_sum _ _ _,Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    rw [map_mul]
    ring
  have hi (n : ℤ) (_ : n ∈ s) : IntervalIntegrable
      (fun t => trig s c t * conj (wave n t) * conj (c n)) volume 0 1 :=
    (((trig_cont s c).mul (continuous_star.comp (wave_cont n))).mul
      continuous_const).intervalIntegrable _ _
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,energy,Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finset_sum hi]
  apply sum_congr rfl
  intro i hi'
  rw [intervalIntegral.integral_mul_const,coefficient_integral s c hi',mul_conj,normSq_eq_norm_sq]

end
end PrimeBounds
