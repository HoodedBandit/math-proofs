import AnalyticBounds.Weights
import Mathlib.Analysis.SpecificLimits.Normed

/-! Uniform relative error for the two finite harmonic sieve sums of §14.
The truncation parameter depends only on the group mass bound and the
required relative error. -/
namespace SmoothSieve
open Finset Real Filter Topology

noncomputable def err (C : ℝ) (k : ℕ) : ℝ :=
  exp (2*C) * (C^(2*k+1) / (2*k+1).factorial)

theorem uniform_tail {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ B : ℕ, ∀ m : ℕ, ∑ j ∈ range m, err C (B+j) ≤ ε / 3 := by
  have h : Summable (err C) :=
    ((Real.summable_pow_div_factorial C).comp_injective
      (i:=fun j : ℕ => 2*j+1) (by intro i j hij; simp at hij; exact hij)).mul_left (exp (2*C))
  obtain ⟨B,hB⟩ := ((tendsto_sum_nat_add (err C)).eventually
    (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  refine ⟨B,fun m => ?_⟩
  simp only [Nat.add_comm B]
  exact ((summable_nat_add_iff B |>.mpr h).sum_le_tsum (range m)
    (fun _ _ => by unfold err; positivity)).trans hB.le

theorem normalized_error {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a ∧ p a ≤ 1/2) {C : ℝ}
    (hc : ∑ a ∈ s, p a ≤ C) (k : ℕ) :
    mass s p (2*k+1) ≤ err C k * ∏ a ∈ s, (1-p a) := by
  have hp' : ∀ a ∈ s, 0 ≤ p a := fun a h => (hp a h).1
  have hn := sum_nonneg hp'
  have hc' := hn.trans hc
  have h := (factorial_moment s p hp' (2*k+1)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hn hc _) (by positivity))
  have hF := (exp_le_exp.mpr (by linarith : -(2*C) ≤ -2*∑ a ∈ s, p a)).trans
    (euler_lower s p hp)
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)] at hF
  unfold err
  linarith only [h, mul_le_mul_of_nonneg_left hF
    (by positivity : (0:ℝ) ≤ C^(2*k+1)/(2*k+1).factorial)]

theorem compare_products {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (U F E δ : ι → ℝ) (hf : ∀ j, 0 ≤ F j)
    (hu : ∀ j, F j ≤ U j) (he : ∀ j, U j - F j ≤ E j)
    (hd : ∀ j, 0 ≤ δ j) (hb : ∀ j, E j ≤ δ j * F j)
    {ε : ℝ} (hp : 0 < ε) (hq : ε ≤ 1) (hs : ∑ j ∈ s, δ j ≤ ε/3) :
    (1-ε)*(∏ j ∈ s, F j) ≤
        (∏ j ∈ s, U j) - (∑ j ∈ s, E j * ∏ i ∈ s.erase j, U i) ∧
    (∏ j ∈ s, U j) ≤ (1+ε)*(∏ j ∈ s, F j) := by
  have hn (j : ι) := (hf j).trans (hu j)
  have h₁ := product_error s U F E hf hu he
  have h₂ := prod_le_prod (s:=s) (fun i _ => hf i) (fun i _ => hu i)
  have h₃ : ∑ j ∈ s, E j * ∏ i ∈ s.erase j, U i ≤ (ε/3) * ∏ j ∈ s, U j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (prod_nonneg (fun i _ => hn i)))
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    rw [← mul_prod_erase s U hj, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hb j).trans (mul_le_mul_of_nonneg_left (hu j) (hd j)))
      (prod_nonneg fun i _ => hn i)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hq)
  have h₅ := mul_nonneg hp.le (prod_nonneg (s:=s) (fun i _ => hn i))
  have h₆ := mul_le_mul_of_nonneg_left (h₁.trans h₃) hp.le
  constructor
  · linarith only [h₃,h₄,h₅]
  · linarith only [h₁,h₃,h₅,h₆,mul_le_mul_of_nonneg_right hq h₅]


/-- One B works for all finite families of groups with reciprocal mass
at most C per group. The lower and upper harmonic sums are evaluated
before passing to an asymptotic regime. -/
theorem harmonic_sieve {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ B : ℕ, ∀ (m : ℕ) (s : ℕ → Finset ℕ) (p : ℕ → ℝ),
      (∀ j, ∀ a ∈ s j, 0 ≤ p a ∧ p a ≤ 1/2) →
      (∀ j, ∑ a ∈ s j, p a ≤ C) →
      let U := fun j => altMass (s j) p (2*(B+j))
      let E := fun j => mass (s j) p (2*(B+j)+1)
      let F := ∏ j ∈ range m, ∏ a ∈ s j, (1-p a)
      (1-ε)*F ≤ (∏ j ∈ range m, U j) -
        (∑ j ∈ range m, E j * ∏ i ∈ (range m).erase j, U i) ∧
      (∏ j ∈ range m, U j) ≤ (1+ε)*F := by
  obtain ⟨B,hB⟩ := uniform_tail hc he
  refine ⟨B,?_⟩
  intro m s p hp hs U E F
  have hh (j : ℕ) := harmonic_group (s j) p (fun a h =>
    ⟨(hp j a h).1, (hp j a h).2.trans (by norm_num : (1:ℝ)/2 ≤ 1)⟩) (B+j)
  exact compare_products (range m) U (fun j => ∏ a ∈ s j, (1-p a)) E
    (fun j => err C (B+j)) (fun j => (exp_pos _).le.trans (euler_lower _ _ (hp j)))
    (fun j => sub_nonneg.mp (hh j).1) (fun j => (hh j).2)
    (fun j => by unfold err; positivity)
    (fun j => normalized_error _ _ (hp j) (hs j) (B+j)) he he' (hB m)

end SmoothSieve
