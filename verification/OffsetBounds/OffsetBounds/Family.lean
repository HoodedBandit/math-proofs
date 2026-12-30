import OffsetBounds.Local

namespace OffsetBounds
open Finset
set_option maxHeartbeats 1600000

variable {ι : Type*}

/-- Independent collections of integer points and lines. -/
theorem family (H : Finset ι) (P L : ι → Finset Pair) (r : ι → Pair → ℕ)
    (hr : ∀ h ∈ H, ∀ p ∈ P h, ∀ l ∈ L h, hits p l → width (P h) l - 1 ≤ r h p) :
    (∑ h ∈ H, mass (P h) (L h))^2 ≤ (∑ h ∈ H, ∑ p ∈ P h, r h p) *
      ((∑ h ∈ H, mass (P h) (L h)) + 2 * ∑ h ∈ H, cost (P h) (L h)) := by
  rw [mul_sum,← sum_add_distrib]
  exact discrete_cs H _ _ _ fun h hh => local_energy (P h) (L h) (r h) (hr h hh)

def collisions (H : Finset ℕ) (W J : Finset ℤ) (L : ℕ → Finset Pair) :=
  ∑ h ∈ H, ∑ l ∈ L h, (common W J h l).card * ((common W J h l).card-1)

def incidences (H : Finset ℕ) (W J : Finset ℤ) (L : ℕ → Finset Pair) :=
  ∑ h ∈ H, ∑ l ∈ L h, (common W J h l).card

def divisorSum (W : Finset ℤ) :=
  ∑ z ∈ W ×ˢ W, (z.1-z.2).natAbs.divisors.card

theorem plane_sum {H : Finset ℕ} {W J : Finset ℤ} (hh : ∀ h ∈ H, 0 < h) :
    ∑ h ∈ H, (plane W J h).card ≤ divisorSum W := by
  let t := (W ×ˢ W).sigma fun p => (p.1-p.2).natAbs.divisors
  rw [← card_sigma]
  apply le_trans (b := t.card)
  · apply card_le_card_of_injOn encode
    · rintro ⟨h,k,x⟩ hz
      obtain ⟨hm,hp⟩ := mem_sigma.mp hz
      obtain ⟨hpx,hk,hy⟩ := mem_filter.mp hp
      have hx := (mem_product.mp hpx).2
      have hp' : (h:ℤ) ≠ 0 := by exact_mod_cast (hh h hm).ne'
      apply mem_sigma.mpr
      refine ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩
      change h ∈ (x-(x-k*h)).natAbs.divisors
      rw [show x-(x-k*h) = k*h by ring, Nat.mem_divisors]
      exact ⟨by rw [Int.natAbs_mul,Int.natAbs_natCast]; exact dvd_mul_left h _,
        Int.natAbs_ne_zero.mpr (mul_ne_zero hk hp')⟩
    · rintro ⟨h,k,x⟩ hz ⟨g,i,y⟩ _ he
      have hg : h = g := congrArg (fun z : Σ _ : Pair, ℕ => z.2) he
      subst g
      have he' : (x,x-k*(h:ℤ)) = (y,y-i*(h:ℤ)) := congrArg Sigma.fst he
      have hx := (Prod.mk.inj he').1
      subst y
      have hk := sub_right_inj.mp (Prod.mk.inj he').2
      have hm : h ∈ H := (mem_sigma.mp hz).1
      have hne : (h:ℤ) ≠ 0 := by exact_mod_cast (hh h hm).ne'
      have : k = i := mul_right_cancel₀ hne hk
      subst i
      rfl
  · unfold t divisorSum
    exact le_of_eq (card_sigma _ _)

theorem solve {A V C K : ℕ} (h : A^2 ≤ V*(A+2*C)) (hk : 2*V*C ≤ K^2) :
    A ≤ V+K := by
  by_contra! hh
  have h₁ : K < A-V := by omega
  have h₂ : K < A := by omega
  have h₃ : A-V+V = A := by omega
  have he : A*(A-V)+A*V = A^2 := by rw [← mul_add,h₃,sq]
  nlinarith only [h,hk,he,Nat.mul_lt_mul_of_lt_of_lt h₂ h₁]

variable {H : Finset ℕ} {W J : Finset ℤ} {L : ℕ → Finset Pair}

theorem local_offsets (r : ℕ → Pair → ℕ)
    (hr : ∀ h ∈ H, ∀ p ∈ plane W J h, ∀ l ∈ L h,
      hits p l → (common W J h l).card - 1 ≤ r h p) :
    (collisions H W J L)^2 ≤ (∑ h ∈ H, ∑ p ∈ plane W J h, r h p) *
      (collisions H W J L + 2 * ∑ h ∈ H, cost (plane W J h) (L h)) := by
  simp only [collisions,common_card] at hr ⊢
  exact family H (plane W J) L r hr

theorem uniform {R U T K : ℕ} (hh : ∀ h ∈ H, 0 < h)
    (hu : ∀ h ∈ H, (L h).card ≤ U)
    (hr : ∀ h ∈ H, ∀ l ∈ L h, (common W J h l).card - 1 ≤ R)
    (ht : ∀ h ∈ H, ∀ p ∈ plane W J h, ∀ l ∈ L h, (gap p l).natAbs.divisors.card ≤ T)
    (hk : 2*R*U*T ≤ K^2) :
    collisions H W J L ≤ divisorSum W * (R+K) := by
  let v := ∑ h ∈ H, (plane W J h).card
  let c := ∑ h ∈ H, cost (plane W J h) (L h)
  have hc : c ≤ v*(U*T) := by
    unfold c v cost
    rw [sum_mul]
    apply sum_le_sum
    intro h hh'
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    refine le_trans ?_ (Nat.mul_le_mul_right T (hu h hh'))
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun l hl => ht h hh' p hp l hl
  have ha := local_offsets (H := H) (W := W) (J := J) (L := L) (fun _ _ => R)
      (fun h hm _ _ l hl _ => hr h hm l hl)
  simp only [sum_const,smul_eq_mul,← sum_mul] at ha
  have hs : 2*(v*R)*c ≤ (v*K)^2 := by
    apply le_trans (Nat.mul_le_mul_left _ hc)
    nlinarith only [Nat.mul_le_mul_left (v*v) hk]
  have hsol := solve ha hs
  rw [← mul_add] at hsol
  exact hsol.trans (Nat.mul_le_mul_right _ (plane_sum hh))

end OffsetBounds
