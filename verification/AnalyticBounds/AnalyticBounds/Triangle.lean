import AnalyticBounds.Sigma
import Mathlib.MeasureTheory.Integral.Prod

/-! Exchange the shared prime and the sum of the first two exponents
over the exact triangle of integration for the third harmonic convolution. -/

namespace SmoothQuadrature
open MeasureTheory Set intervalIntegral

theorem closed_integral {a b : ℝ} (h : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Icc a b, f x := by
  rw [intervalIntegral.integral_of_le h]
  exact setIntegral_congr_set Ioc_ae_eq_Icc

theorem swap_triangle {a b : ℝ} (ha : 0 < a) (hb : 2*a ≤ b) :
    (∫ v in 2*a..b, ∫ p in a..v-a, 1/(p*(v-p))) =
      ∫ p in a..b-a, ∫ v in p+a..b, 1/(p*(v-p)) := by
  let A := Icc (2*a) b
  let B := Icc a (b-a)
  let T := {z : ℝ × ℝ | z.2 + a ≤ z.1}
  let f := fun z : ℝ × ℝ => 1/(z.2*(z.1-z.2))
  have hc : IsClosed T :=
    isClosed_le (continuous_snd.add continuous_const) continuous_fst
  have ht : IntegrableOn (T.indicator f) (A ×ˢ B) (volume.prod volume) := by
    rw [IntegrableOn, integrable_indicator_iff hc.measurableSet, IntegrableOn,
      Measure.restrict_restrict hc.measurableSet]
    apply ContinuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).inter_left hc)
    refine continuousOn_const.div (continuous_snd.mul (continuous_fst.sub continuous_snd)).continuousOn ?_
    intro z hz
    have hp : a ≤ z.2 := hz.2.2.1
    have hq : z.2 + a ≤ z.1 := hz.1
    exact (mul_pos (ha.trans_le hp) (by linarith : 0 < z.1-z.2)).ne'
  have hi : Integrable (Function.uncurry (fun v p => T.indicator f (v,p)))
      ((volume.restrict A).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact ht
  rw [closed_integral hb, closed_integral (show a ≤ b-a by linarith)]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro v h
    have h₁ : 2*a ≤ v := h.1
    have h₂ : v ≤ b := h.2
    change (∫ p in a..v-a, 1/(p*(v-p))) = ∫ p in B, T.indicator f (v,p)
    rw [closed_integral (show a ≤ v-a by linarith)]
    have e : (fun p => T.indicator f (v,p)) =
        (Iic (v-a)).indicator (fun p => 1/(p*(v-p))) := by
      ext p
      simp only [indicator, T, f, mem_setOf_eq, mem_Iic, le_sub_iff_add_le]
    rw [e, setIntegral_indicator measurableSet_Iic]
    have es : B ∩ Iic (v-a) = Icc a (v-a) := by
      ext p
      simp only [B, mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩⟩
    rw [es]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro p h
    have h₁ : a ≤ p := h.1
    have h₂ : p ≤ b-a := h.2
    change (∫ v in A, T.indicator f (v,p)) = ∫ v in p+a..b, 1/(p*(v-p))
    rw [closed_integral (show p+a ≤ b by linarith)]
    have e : (fun v => T.indicator f (v,p)) =
        (Ici (p+a)).indicator (fun v => 1/(p*(v-p))) := by
      ext v
      simp only [indicator, T, f, mem_setOf_eq, mem_Ici]
    rw [e, setIntegral_indicator measurableSet_Ici]
    have es : A ∩ Ici (p+a) = Icc (p+a) b := by
      ext v
      simp only [A, mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨by linarith [h.1],h.2⟩,h.1⟩⟩
    rw [es]

end SmoothQuadrature
