import PrimeIntervals.Incidence

/-! Count paths with the actual line widths. -/
namespace Grimm.Geometry
open Finset
set_option maxHeartbeats 1600000

def loadAt (P L : Finset Pair) (p : Pair) : ℕ :=
  ∑ l ∈ L.filter (hits p), (width P l-1)

theorem total_load (P L : Finset Pair) :
    ∑ p ∈ P, loadAt P L p = ∑ l ∈ L, width P l * (width P l-1) := by
  simp only [loadAt, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [← sum_filter, sum_const, smul_eq_mul]
  rfl

theorem load_bound {P L : Finset Pair} {R : ℕ} (h : ∀ l ∈ L, width P l ≤ R)
    (p : Pair) : loadAt P L p ≤ degree L p * R := by
  unfold loadAt degree
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun l hl => le_trans (Nat.sub_le _ _) (h l (mem_filter.mp hl).1)

theorem weighted_paths {P L : Finset Pair} {T : ℕ}
    (ht : ∀ p ∈ P, ∀ l ∈ L, (gap p l).natAbs.divisors.card ≤ T) :
    ∑ p ∈ P, loadAt P L p * (degree L p-1) ≤ P.card*L.card*(2*T) := by
  calc
    _ ≤ ∑ z ∈ P ×ˢ L, ((P ×ˢ L).filter (fun t => through t.1 t.2 z.1 z.2)).card := by
      rw [sum_product]
      apply sum_le_sum
      intro p hp
      rw [loadAt,sum_mul]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (filter_subset (hits p) L) (fun _ _ _ => Nat.zero_le _))
      apply sum_le_sum
      intro m hm
      obtain ⟨hm,he⟩ := mem_filter.mp hm
      exact le_of_eq (endpoints hp hm he).symm
    _ = ∑ z ∈ P ×ˢ L, ((P ×ˢ L).filter (fun t => through z.1 z.2 t.1 t.2)).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ _ := by
      rw [← card_product, ← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro z hz
      obtain ⟨hp,hl⟩ := mem_product.mp hz
      exact (path_count P L z.1 z.2).trans (Nat.mul_le_mul_left 2 (ht _ hp _ hl))

theorem load_square {P L : Finset Pair} {R T : ℕ} (h : ∀ l ∈ L, width P l ≤ R)
    (ht : ∀ p ∈ P, ∀ l ∈ L, (gap p l).natAbs.divisors.card ≤ T) :
    (∑ p ∈ P, loadAt P L p)^2 ≤
    P.card * (R*((∑ p ∈ P, loadAt P L p) + P.card*L.card*(2*T))) := by
  have cs := sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℕ)) (loadAt P L)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  refine cs.trans (Nat.mul_le_mul_left _ ?_)
  refine le_trans ?_ (Nat.mul_le_mul_left R (Nat.add_le_add_left (weighted_paths ht) _))
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro p _
  have hb := load_bound h p
  have hd : degree L p ≤ 1+(degree L p-1) := by omega
  calc
    _ = loadAt P L p * loadAt P L p := sq _
    _ ≤ (degree L p * R) * loadAt P L p := Nat.mul_le_mul_right _ hb
    _ ≤ ((1 + (degree L p-1)) * R) * loadAt P L p :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
    _ = _ := by ring

theorem solve_load {A V R U T K : ℕ} (h : A^2 ≤ V*(R*(A+V*U*(2*T))))
    (hk : 2*R*U*T ≤ K^2) : A ≤ V*(R+K) := by
  by_contra! hc
  have h₁ : V*K < A-V*R := by rw [mul_add] at hc; omega
  have ha : V*K < A := by omega
  have hin : V*R ≤ A := by rw [mul_add] at hc; omega
  have e : A - V*R + V*R = A := Nat.sub_add_cancel hin
  have es : A*(A-V*R)+A*(V*R)=A^2 := by rw [← mul_add,e,sq]
  have hlt := Nat.mul_lt_mul_of_lt_of_lt ha h₁
  have hb := Nat.mul_le_mul_left (V*V) hk
  nlinarith only [hlt,hb,es,h]

theorem line_energy {P L : Finset Pair} {R T K : ℕ} (h : ∀ l ∈ L, width P l ≤ R)
    (ht : ∀ p ∈ P, ∀ l ∈ L, (gap p l).natAbs.divisors.card ≤ T)
    (hk : 2*R*L.card*T ≤ K^2) :
    ∑ l ∈ L, (width P l)^2 ≤ L.card + 2*(P.card*(R+K)) := by
  have hb := solve_load (load_square h ht) hk
  rw [total_load] at hb
  have he : ∀ n : ℕ, n^2 ≤ 1 + n*(n-1) + n*(n-1) := by
    intro n
    cases n with
    | zero => decide
    | succ n =>
      rw [Nat.succ_sub_one]
      nlinarith
  calc
    _ ≤ ∑ l ∈ L, (1+width P l*(width P l-1)+width P l*(width P l-1)) :=
      sum_le_sum (fun l _ => he (width P l))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const, smul_eq_mul,mul_one]
      omega

end Grimm.Geometry
