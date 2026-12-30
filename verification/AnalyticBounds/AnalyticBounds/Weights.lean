import AnalyticBounds.Sieve

/-! The factorial moment and Euler product estimates for one finite group
of primes. The proofs work for general probabilities at most one half. -/
namespace SmoothSieve
open Finset Real

noncomputable def mass {ι : Type*} (s : Finset ι) (p : ι → ℝ) (k : ℕ) :=
  ∑ t ∈ s.powersetCard k, ∏ a ∈ t, p a

theorem mass_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι}
    (ha : a ∉ s) (p : ι → ℝ) (k : ℕ) :
    mass (insert a s) p (k+1) = mass s p (k+1) + p a * mass s p k := by
  have hne (t : Finset ι) (ht : t ∈ s.powersetCard k) : a ∉ t :=
    fun h => ha ((mem_powersetCard.mp ht).1 h)
  have hd : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert a)) := by
    apply disjoint_left.mpr
    intro u hu hu'
    obtain ⟨t,_,rfl⟩ := mem_image.mp hu'
    exact ha ((mem_powersetCard.mp hu).1 (mem_insert_self _ _))
  have hi : ∀ t ∈ s.powersetCard k, ∀ u ∈ s.powersetCard k, insert a t = insert a u → t = u := by
    intro t ht u hu he
    have hh := congrArg (fun v : Finset ι => v.erase a) he
    simpa only [erase_insert (hne t ht),erase_insert (hne u hu)] using hh
  rw [mass,powersetCard_succ_insert ha,sum_union hd,sum_image hi,mass,mass,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun t ht => prod_insert (hne t ht))

theorem binomial_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x^(k+1) + ((k:ℝ)+1)*y*x^k ≤ (y+x)^(k+1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have he := mul_le_mul_of_nonneg_right ih (add_nonneg hy hx)
    have hp : 0 ≤ ((k:ℝ)+1)*y^2*x^k := by positivity
    push_cast
    rw [pow_succ _ (k+1)]
    rw [pow_succ (y+x) (k+1)]
    rw [pow_succ x] at he ⊢
    linarith only [he,hp]

theorem factorial_moment {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (k : ℕ) :
    mass s p k ≤ (∑ a ∈ s, p a)^k / k.factorial := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [mass]
    | succ k => simp [mass,powersetCard_eq_empty.mpr (by simp : (∅ : Finset ι).card < k+1)]
  | @insert a s ha ih =>
    cases k with
    | zero => simp [mass]
    | succ k =>
      have hp' : ∀ i ∈ s, 0 ≤ p i := fun i h => hp i (mem_insert_of_mem h)
      have ha' := hp a (mem_insert_self _ _)
      have hsum := sum_nonneg hp'
      rw [mass_insert ha,sum_insert ha]
      refine (add_le_add (ih hp' (k+1)) (mul_le_mul_of_nonneg_left (ih hp' k) ha')).trans ?_
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) (binomial_lower hsum ha' k)
      field_simp
      ring

theorem euler_lower {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a ∧ p a ≤ 1/2) :
    exp (-2 * ∑ a ∈ s, p a) ≤ ∏ a ∈ s, (1-p a) := by
  rw [mul_sum,exp_sum]
  apply prod_le_prod (fun _ _ => (exp_pos _).le)
  intro a ha
  obtain ⟨h₁,h₂⟩ := hp a ha
  rw [neg_mul, exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (2*p a))
    (by linarith : 0 ≤ 1-p a)
  nlinarith [mul_nonneg h₁ (show 0 ≤ 1 - 2*p a by linarith)]


theorem mass_nonneg {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (k : ℕ) : 0 ≤ mass s p k :=
  sum_nonneg fun _ ht => prod_nonneg fun i hi => hp i ((mem_powersetCard.mp ht).1 hi)

noncomputable def altMass {ι : Type*} (s : Finset ι) (p : ι → ℝ) (k : ℕ) :=
  ∑ j ∈ range (k+1), (-1:ℝ)^j * mass s p j

theorem alt_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι}
    (ha : a ∉ s) (p : ι → ℝ) (k : ℕ) :
    altMass (insert a s) p (2*k) =
      (1-p a) * altMass s p (2*k) + p a * mass s p (2*k) := by
  have he : ∀ u : Finset ι, mass u p 0 = 1 := by intro u; simp [mass]
  unfold altMass
  rw [sum_range_succ',sum_range_succ' (f:=fun j => (-1:ℝ)^j * mass s p j)]
  simp only [mass_insert ha,mul_add,sum_add_distrib,pow_zero,he,one_mul]
  have ht : ∑ i ∈ range (2*k), (-1:ℝ)^(i+1)*(p a*mass s p i) =
      -p a * ∑ i ∈ range (2*k), (-1:ℝ)^i*mass s p i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  have h := sum_range_succ' (fun j => (-1:ℝ)^j * mass s p j) (2*k)
  rw [sum_range_succ, pow_mul, he] at h
  norm_num at h
  rw [ht]
  linear_combination -p a * h

theorem harmonic_group {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a ∧ p a ≤ 1) (k : ℕ) :
    0 ≤ altMass s p (2*k) - ∏ a ∈ s, (1-p a) ∧
    altMass s p (2*k) - (∏ a ∈ s, (1-p a)) ≤ mass s p (2*k+1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : altMass (∅ : Finset ι) p (2*k) = 1 := by
      rw [altMass,sum_eq_single_of_mem 0 (by simp)]
      · simp [mass]
      · intro i _ hi
        have he : (∅ : Finset ι).powersetCard i = ∅ :=
          powersetCard_eq_empty.mpr (by simpa using Nat.pos_of_ne_zero hi)
        simp [mass,he]
    rw [h,prod_empty,sub_self]
    exact ⟨le_rfl,mass_nonneg _ _ (by simp) _⟩
  | @insert a s ha ih =>
    have hp' : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1 := fun i h => hp i (mem_insert_of_mem h)
    obtain ⟨ha₁,ha₂⟩ := hp a (mem_insert_self _ _)
    obtain ⟨h₁,h₂⟩ := ih hp'
    rw [alt_insert ha,prod_insert ha,mass_insert ha]
    have h₃ := mul_nonneg (sub_nonneg.mpr ha₂) h₁
    have h₄ := mul_nonneg ha₁ (mass_nonneg s p (fun i h => (hp' i h).1) (2*k))
    constructor
    · linarith only [h₃,h₄]
    · linarith only [mul_nonneg ha₁ h₁,h₂]

end SmoothSieve
