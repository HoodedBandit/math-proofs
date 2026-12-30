import PairSieve.Bound

namespace PairSieve
open Finset

structure Trial where
  row : Row
  site : Site
  Q : ℕ
  R : ℕ
  w : ℤ
  u : ℤ
  weight : ℤ

def value (t : Trial) := t.weight * (score t.row t.site t.w - 6 * t.row.c * t.u)

structure Sound (B n : ℕ) (t : Trial) : Prop where
  row : t.row ∈ rows
  positive : 0 < t.Q
  range : t.Q ≤ B
  valid : Valid B t.Q t.R n t.site
  sign : 0 ≤ t.weight
  cost : 0 ≤ t.u
  cap : t.w ≤ capacity t.site
  zero : (large B n).Nonempty → t.u = 0 → t.w ≤ 0

variable {α : Type*} {B : ℕ} {I : Finset ℕ} {M : ℤ}

theorem trial_nonpositive {t : Trial} {n : ℕ} (hs : Sound B n t)
    (hb : (large B n).Nonempty) : value t ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hs.sign (sub_nonpos.mpr
    (local_bound hs.row hs.valid hs.positive hs.range hb hs.cost hs.cap (hs.zero hb)))

def total (I : Finset ℕ) (T : ℕ → Finset α) (t : ℕ → α → Trial) (M : ℤ) :=
  ∑ n ∈ I, min M (∑ a ∈ T n, value (t n a))

theorem weighted (T : ℕ → Finset α) (t : ℕ → α → Trial)
    (hs : ∀ n ∈ I, ∀ a ∈ T n, Sound B n (t n a)) :
    total I T t M ≤ M * ((smooth I B).card : ℤ) := by
  have he : M * ((smooth I B).card : ℤ) =
      ∑ n ∈ I, if large B n = ∅ then M else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [he]
  apply sum_le_sum
  intro n hn
  split
  · exact min_le_left _ _
  · rename_i h
    exact le_trans (min_le_right _ _)
      (sum_nonpos fun a ha => trial_nonpositive (hs n hn a ha) (nonempty_iff_ne_empty.mpr h))

def pool (B : ℕ) := (Icc 1 B).filter Nat.Prime

theorem obstruction (T : ℕ → Finset α) (t : ℕ → α → Trial)
    (hp : ∀ n ∈ I, 0 < n)
    (hs : ∀ n ∈ I, ∀ a ∈ T n, Sound B n (t n a)) (hm : 0 ≤ M)
    (ht : M * ((pool B).card : ℤ) < total I T t M) :
    ¬ ∃ f : ℕ → ℕ, Set.InjOn f I ∧ ∀ n ∈ I, (f n).Prime ∧ f n ∣ n := by
  rintro ⟨f,hi,hf⟩
  have hsub : smooth I B ⊆ I := filter_subset _ _
  have h : (smooth I B).card ≤ (pool B).card := by
    apply card_le_card_of_injOn f
    · intro n hn
      have hmem := hsub hn
      obtain ⟨pr,dv⟩ := hf n hmem
      have hb := (smooth_iff (hp n hmem)).mp (mem_filter.mp hn).2 (f n) pr dv
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,hb⟩,pr⟩
    · exact hi.mono (fun _ hn => hsub hn)
  exact (not_le_of_gt ht) ((weighted T t hs).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast h) hm))

end PairSieve
