import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite inequalities in Lemma 6 of the smooth-number paper.
The dyadic groups may have arbitrary occupancies, including zero. -/
namespace SmoothSieve
open Finset

noncomputable section

def partialSum (t k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), (-1:ℝ)^i * (t.choose i : ℝ)

def emptyWeight (t : ℕ) : ℝ := if t = 0 then 1 else 0

theorem partial_sum_pos_count (t k : ℕ) :
    partialSum (t+1) k = (-1:ℝ)^k * (t.choose k : ℝ) := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    unfold partialSum at *
    rw [sum_range_succ,ih,Nat.choose_succ_succ,pow_succ]
    push_cast
    ring

theorem group_error (t k : ℕ) :
    0 ≤ partialSum t (2*k) - emptyWeight t ∧
    partialSum t (2*k) - emptyWeight t ≤ (t.choose (2*k+1) : ℝ) := by
  cases t with
  | zero =>
    have h : partialSum 0 (2*k) = 1 := by
      rw [partialSum,sum_eq_single_of_mem 0 (by simp)]
      · simp
      · intro i _ hi
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
    simp [h,emptyWeight]
  | succ t =>
    rw [partial_sum_pos_count, pow_mul,Nat.choose_succ_succ]
    simp only [emptyWeight,Nat.succ_ne_zero,if_false,sub_zero,Nat.cast_add]
    norm_num

theorem product_error {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (U I E : ι → ℝ) (hp : ∀ j, 0 ≤ I j)
    (hle : ∀ j, I j ≤ U j) (he : ∀ j, U j - I j ≤ E j) :
    (∏ j ∈ s, U j) - ∏ j ∈ s, I j ≤
      ∑ j ∈ s, E j * ∏ i ∈ s.erase j, U i := by
  have hu (j : ι) := (hp j).trans (hle j)
  have hn (j : ι) := (sub_nonneg.mpr (hle j)).trans (he j)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha,erase_insert ha]
    have hsum : (∑ j ∈ s, E j * ∏ i ∈ (insert a s).erase j, U i) =
        U a * ∑ j ∈ s, E j * ∏ i ∈ s.erase j, U i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hne : j ≠ a := by rintro rfl; contradiction
      rw [erase_insert_of_ne hne.symm,prod_insert (by simp [ha])]
      ring
    rw [hsum]
    have h₁ := mul_le_mul_of_nonneg_left ih (hu a)
    have h₂ := mul_le_mul (he a) (prod_le_prod (s:=s) (fun i _ => hp i)
      (fun i _ => hle i)) (prod_nonneg fun i _ => hp i) (hn a)
    linarith only [h₁,h₂]

theorem sieve_sandwich {ι : Type*} [DecidableEq ι] (s : Finset ι) (t k : ι → ℕ) :
    let U := fun j => partialSum (t j) (2*k j)
    let E := fun j => ((t j).choose (2*k j+1) : ℝ)
    (∏ j ∈ s, U j) - (∑ j ∈ s, E j * ∏ i ∈ s.erase j, U i) ≤
      (∏ j ∈ s, emptyWeight (t j)) ∧
    (∏ j ∈ s, emptyWeight (t j)) ≤ ∏ j ∈ s, U j := by
  intro U E
  have hp (j : ι) : 0 ≤ emptyWeight (t j) := by unfold emptyWeight; split <;> norm_num
  have hle (j : ι) : emptyWeight (t j) ≤ U j := sub_nonneg.mp (group_error _ _).1
  exact ⟨sub_le_comm.mp (product_error s U (fun j => emptyWeight (t j)) E hp hle
    (fun j => (group_error _ _).2)), prod_le_prod (fun j _ => hp j) (fun j _ => hle j)⟩

theorem dyadic_capacity (B m : ℕ) :
    (∑ j ∈ range m, (2*((B:ℝ)+j)+1) / 2^j) =
      (4*B+6) - (4*B+4*(m:ℝ)+6)/2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring

theorem support_bound (B m : ℕ) {η : ℝ} (hη : 0 ≤ η) (a : ℕ → ℝ)
    (ha : ∀ j ∈ range m, a j ≤ (2*((B:ℝ)+j)+1) / 2^j * η) :
    ∑ j ∈ range m, a j ≤ (4*B+6)*η := by
  refine (sum_le_sum ha).trans ?_
  rw [← sum_mul,dyadic_capacity]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hη

end
end SmoothSieve
