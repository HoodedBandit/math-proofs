import OffsetBounds.Example

namespace OffsetBounds
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

/-- Only the projected coordinate sets are used in this count. -/
def allowed (P L : Finset Pair) (p l : Pair) :=
  ((L.image fun m => m.1 - l.1)).filter fun a =>
    a ≠ 0 ∧ ∃ k ∈ P.image Prod.fst, k ≠ p.1 ∧ a*(k-p.1) = gap p l

def restricted (P L : Finset Pair) := ∑ p ∈ P, ∑ l ∈ L, (allowed P L p l).card

theorem projected_divisors (P L : Finset Pair) (p l : Pair) :
    (allowed P L p l).card ≤ 2*(gap p l).natAbs.divisors.card := by
  apply le_trans _ (signed_bound _)
  apply card_le_card
  intro a ha
  obtain ⟨_,ha,k,_,hk,he⟩ := mem_filter.mp ha
  exact signed_mem ha (sub_ne_zero.mpr hk) he

theorem restricted_le (P L : Finset Pair) : restricted P L ≤ 2*cost P L := by
  unfold restricted cost
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  rw [mul_sum]
  exact sum_le_sum fun l _ => projected_divisors P L p l

theorem projected_count (P L : Finset Pair) (p l : Pair) :
    ((P ×ˢ L).filter (fun z => through p l z.1 z.2)).card ≤
      (allowed P L p l).card := by
  apply card_le_card_of_injOn (fun z => z.2.1-l.1)
  · intro z hz
    obtain ⟨hv,hk,he⟩ := factors (mem_filter.mp hz).2
    obtain ⟨hp,hl⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨mem_image.mpr ⟨z.2,hl,rfl⟩,sub_ne_zero.mpr hv,
      z.1.1,mem_image.mpr ⟨z.1,hp,rfl⟩,hk,he⟩
  · intro z hz z' hz' he
    have h := (mem_filter.mp hz).2
    have h' := (mem_filter.mp hz').2
    have hv := (factors h).1
    obtain ⟨hp,hq,hl,_,_⟩ := h
    obtain ⟨hp',hq',hl',_,_⟩ := h'
    unfold hits at *
    obtain ⟨hs,ht,hk⟩ := path_unique hp (hq.symm.trans hl) hp' (hq'.symm.trans hl') hv he
    apply Prod.ext _ (Prod.ext hs ht)
    apply Prod.ext hk
    rw [hl,hl',hk]

theorem restricted_paths (P L : Finset Pair) :
    ∑ p ∈ P, loadAt P L p * (degree L p-1) ≤ restricted P L := by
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
      rw [sum_product,restricted]
      apply sum_le_sum
      intro p _
      exact sum_le_sum fun l _ => projected_count P L p l

/-- r can vary from point to point. No condition at isolated points. -/
theorem restricted_energy (P L : Finset Pair) (r : Pair → ℕ)
    (hr : ∀ p ∈ P, ∀ l ∈ L, hits p l → width P l - 1 ≤ r p) :
    (mass P L)^2 ≤ (∑ p ∈ P, r p) * (mass P L + restricted P L) := by
  have h : ∀ p ∈ P, loadAt P L p ≤ degree L p * r p := by
    intro p hp
    unfold degree loadAt
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun l hl => hr p hp l (mem_filter.mp hl).1 (mem_filter.mp hl).2
  unfold mass
  rw [← total_load]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left (restricted_paths P L) _))
  rw [← sum_add_distrib]
  apply discrete_cs
  intro p hp
  have hd : degree L p ≤ 1 + (degree L p - 1) := by omega
  have hl := (h p hp).trans (Nat.mul_le_mul_right (r p) hd)
  nlinarith only [Nat.mul_le_mul_right (loadAt P L p) hl]

variable {ι : Type*}

/-- Independent collections of integer points and lines. -/
theorem restricted_family (H : Finset ι) (P L : ι → Finset Pair) (r : ι → Pair → ℕ)
    (hr : ∀ h ∈ H, ∀ p ∈ P h, ∀ l ∈ L h, hits p l → width (P h) l - 1 ≤ r h p) :
    (∑ h ∈ H, mass (P h) (L h))^2 ≤ (∑ h ∈ H, ∑ p ∈ P h, r h p) *
      ((∑ h ∈ H, mass (P h) (L h)) + ∑ h ∈ H, restricted (P h) (L h)) := by
  rw [← sum_add_distrib]
  exact discrete_cs H _ _ _ fun h hh => restricted_energy (P h) (L h) (r h) (hr h hh)

variable {H : Finset ℕ} {W J : Finset ℤ} {L : ℕ → Finset Pair}

theorem projected_offsets (r : ℕ → Pair → ℕ)
    (hr : ∀ h ∈ H, ∀ p ∈ plane W J h, ∀ l ∈ L h,
      hits p l → (common W J h l).card - 1 ≤ r h p) :
    (collisions H W J L)^2 ≤ (∑ h ∈ H, ∑ p ∈ plane W J h, r h p) *
      (collisions H W J L + ∑ h ∈ H, restricted (plane W J h) (L h)) := by
  simp only [collisions,common_card] at hr ⊢
  exact restricted_family H (plane W J) L r hr


def triW : Finset ℤ := {5,10,17,-5,-10,-13}
def triJ : Finset ℤ := {1,2,3}
def triL (_ : ℕ) : Finset Pair := {(5,0),(6,-1),(7,-4)}

theorem triangle :
    plane triW triJ 10 = {(1,5),(2,10),(3,17)} ∧
    (∀ l ∈ triL 10, (common triW triJ 10 l).card = 2) ∧
    collisions {10} triW triJ triL = 6 ∧
    restricted (plane triW triJ 10) (triL 10) = 6 ∧
    cost (plane triW triJ 10) (triL 10) = 5 ∧
    (plane triW triJ 10).card = 3 ∧
    (6:ℕ)^2 = 3*(6+6) ∧ (6:ℕ) < 2*5 := by
  decide +kernel

end OffsetBounds
