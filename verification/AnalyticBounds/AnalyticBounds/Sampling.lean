import Mathlib.Analysis.SpecialFunctions.Integrals

/-! The separated-frequency sampling step of §12. Use right-hand arcs
so that frequencies as small as zero are permitted. -/
namespace PrimeBounds
open MeasureTheory intervalIntegral Finset

theorem point_vs_mean {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    f a ≤ (∫ t in a..a+δ, f t) / δ + ∫ t in a..a+δ, |g t| := by
  have hle : a ≤ a+δ := by linarith
  let V := ∫ t in a..a+δ, |g t|
  have hp (x : ℝ) (hx : x ∈ Set.Icc a (a+δ)) : f a ≤ f x + V := by
    have hi := abs_integral_le_integral_abs (f:=g) (μ:=volume) hx.1
    rw [integral_eq_sub_of_hasDerivAt (fun v _ => hd v) (hg.intervalIntegrable _ _)] at hi
    have hj : (∫ t in a..x, |g t|) ≤ V :=
      integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun t => abs_nonneg (g t)) (hg.abs.intervalIntegrable _ _)
    linarith [(abs_le.mp hi).1]
  have hm := integral_mono_on hle (_root_.intervalIntegrable_const (c:=f a))
    ((hf.intervalIntegrable a (a+δ) (μ:=volume)).add (_root_.intervalIntegrable_const (c:=V))) hp
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hf.intervalIntegrable _ _) _root_.intervalIntegrable_const, intervalIntegral.integral_const,
    add_sub_cancel_left,smul_eq_mul,smul_eq_mul] at hm
  change f a ≤ _ / δ + V
  rw [← sub_le_iff_le_add, le_div_iff₀ hδ]
  linarith

theorem disjoint_arcs {ι : Type*} (s : Finset ι) (x : ι → ℝ) {δ : ℝ}
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i - x j|) :
    (s : Set ι).PairwiseDisjoint (fun i => Set.Ioc (x i) (x i+δ)) := by
  intro i hi j hj hne
  apply Set.Ioc_disjoint_Ioc.mpr
  rcases le_total (x i) (x j) with h|h
  · have he := hs i hi j hj hne
    rw [abs_of_nonpos (by linarith : x i - x j ≤ 0)] at he
    exact (min_le_left _ _).trans (le_trans (by linarith : x i+δ ≤ x j) (le_max_right _ _))
  · have he := hs i hi j hj hne
    rw [abs_of_nonneg (by linarith : 0 ≤ x i - x j)] at he
    exact (min_le_right _ _).trans (le_trans (by linarith : x j+δ ≤ x i) (le_max_left _ _))

theorem sum_arcs {ι : Type*} (s : Finset ι) (x : ι → ℝ) {δ a b : ℝ}
    (hδ : 0 < δ) (hab : a ≤ b)
    (hb : ∀ i ∈ s, a ≤ x i ∧ x i + δ ≤ b)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i - x j|)
    {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t) :
    ∑ i ∈ s, (∫ t in x i..x i+δ, f t) ≤ ∫ t in a..b, f t := by
  let A := fun i => Set.Ioc (x i) (x i+δ)
  have hi (i : ι) (_ : i ∈ s) : IntegrableOn f (A i) volume :=
    (hf.intervalIntegrable _ _).1
  have he := integral_finset_biUnion s (s:=A) (fun _ _ => measurableSet_Ioc)
    (disjoint_arcs s x hs) hi
  have sub : (⋃ i ∈ s, A i) ⊆ Set.Ioc a b := by
    refine Set.iUnion_subset (fun i => Set.iUnion_subset fun h => ?_)
    exact Set.Ioc_subset_Ioc (hb i h).1 (hb i h).2
  have hle := setIntegral_mono_set (s:=⋃ i ∈ s, A i) (hf.intervalIntegrable a b (μ:=volume)).1
    (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall (fun t => @sub t))
  rw [he] at hle
  rw [intervalIntegral.integral_of_le hab]
  refine le_trans (le_of_eq ?_) hle
  exact Finset.sum_congr rfl fun i _ =>
    intervalIntegral.integral_of_le (by linarith : x i ≤ x i + δ)

theorem separated_sampling {ι : Type*} (s : Finset ι) (x : ι → ℝ) {δ a b : ℝ}
    (hδ : 0 < δ) (hab : a ≤ b)
    (hb : ∀ i ∈ s, a ≤ x i ∧ x i + δ ≤ b)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i - x j|)
    {f g : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) :
    ∑ i ∈ s, f (x i) ≤ (∫ t in a..b, f t) / δ + ∫ t in a..b, |g t| := by
  have h := sum_le_sum (s:=s) (fun i _ => point_vs_mean hf hg hd (x i) hδ)
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at h
  exact h.trans (add_le_add
    (div_le_div_of_nonneg_right (sum_arcs s x hδ hab hb hs hf hn) hδ.le)
    (sum_arcs s x hδ hab hb hs hg.abs (fun t => abs_nonneg _)))

end PrimeBounds
