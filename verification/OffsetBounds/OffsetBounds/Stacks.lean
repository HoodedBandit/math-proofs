import OffsetBounds.Projected

namespace OffsetBounds
open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def pts : Finset Pair := {(1,5),(2,10),(3,17)}
def lns : Finset Pair := triL 10
def shift (t : ℤ) (p : Pair) : Pair := (p.1,p.2+100*t)
def stack (D : Finset ℤ) (U : Finset Pair) :=
  (D ×ˢ U).image fun z => shift z.1 z.2
def separated (U : Finset Pair) := ∀ p ∈ U, -20 ≤ p.2 ∧ p.2 ≤ 20

theorem small_points : separated pts := by unfold separated; decide +kernel
theorem small_lines : separated lns := by unfold separated; decide +kernel

variable {D : Finset ℤ} {U : Finset Pair} {t u : ℤ} {p l : Pair}

theorem stack_inj (hu : separated U) :
    Set.InjOn (fun z : ℤ × Pair => shift z.1 z.2) ↑(D ×ˢ U) := by
  rintro ⟨t,k,x⟩ ht ⟨u,i,y⟩ hv he
  have ha := hu _ (mem_product.mp ht).2
  have hb := hu _ (mem_product.mp hv).2
  simp only [shift,Prod.mk.injEq] at he
  simp only [Prod.mk.injEq]
  dsimp at ha hb
  omega

theorem stack_sum (D : Finset ℤ) (hu : separated U) (f : Pair → ℕ) :
    ∑ z ∈ stack D U, f z = ∑ t ∈ D, ∑ p ∈ U, f (shift t p) := by
  rw [stack,sum_image (stack_inj hu),sum_product]

theorem stack_card (D : Finset ℤ) (hu : separated U) :
    (stack D U).card = D.card * U.card := by
  rw [stack,card_image_of_injOn (stack_inj hu),card_product]

theorem shift_gap (t u : ℤ) (p l : Pair) :
    gap (shift t p) (shift u l) = gap p l + 100*(u-t) := by
  simp only [gap,shift]
  ring

theorem bounded_gap : ∀ p ∈ pts, ∀ l ∈ lns, -2 ≤ gap p l ∧ gap p l ≤ 2 := by
  decide +kernel

theorem bounded_product : ∀ p ∈ pts, ∀ l ∈ lns, ∀ a ∈ lns.image (fun m => m.1 - l.1),
    ∀ k ∈ pts.image Prod.fst, -4 ≤ a*(k-p.1) ∧ a*(k-p.1) ≤ 4 := by
  decide +kernel

theorem stack_image (hd : D.Nonempty) (U : Finset Pair) (f : ℤ → ℤ) :
    (stack D U).image (fun p => f p.1) = U.image (fun p => f p.1) := by
  ext a
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨⟨t,m⟩,htm,rfl⟩ := mem_image.mp hp
    obtain ⟨_,hm⟩ := mem_product.mp htm
    exact mem_image.mpr ⟨m,hm,rfl⟩
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨t,ht⟩ := hd
    exact mem_image.mpr ⟨shift t p,mem_image.mpr
      ⟨(t,p),mem_product.mpr ⟨ht,hp⟩,rfl⟩,rfl⟩

theorem allowed_stack (hd : D.Nonempty) (hp : p ∈ pts) (hl : l ∈ lns) (t u : ℤ) :
    allowed (stack D pts) (stack D lns) (shift t p) (shift u l) =
      if t = u then allowed pts lns p l else ∅ := by
  unfold allowed
  have hc : (stack D pts).image Prod.fst = pts.image Prod.fst := stack_image hd pts id
  rw [shift_gap,hc,stack_image hd lns (fun v => v-(shift u l).1)]
  split
  · rename_i he
    subst u
    rw [show (t-t : ℤ) = 0 by omega,mul_zero,add_zero]
    rfl
  · rename_i hne
    apply eq_empty_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨hm,_,k,hk,_,he⟩ := mem_filter.mp ha
    have hb := bounded_product p hp l hl a hm k hk
    have hg := bounded_gap p hp l hl
    change a*(k-p.1) = _ at he
    omega

theorem width_stack (hd : u ∈ D) (hl : l ∈ lns) :
    width (stack D pts) (shift u l) = 2 := by
  have hit : ∀ t : ℤ, ∀ p ∈ pts, hits (shift t p) (shift u l) ↔ t = u ∧ hits p l := by
    intro t p hp
    have h := bounded_gap p hp l hl
    unfold gap at h
    simp only [hits,shift]
    omega
  have hw : ∀ l ∈ lns, width pts l = 2 := by decide +kernel
  rw [← hw l hl,width,card_filter,stack_sum D small_points]
  calc
    _ = ∑ t ∈ D, if t = u then width pts l else 0 := by
      apply sum_congr rfl
      intro t _
      split
      · rename_i he
        rw [width,card_filter]
        apply sum_congr rfl
        intro p hp
        subst t
        simp only [hit u p hp,true_and]
      · rename_i he
        apply sum_eq_zero
        intro p hp
        simp [hit t p hp,he]
    _ = width pts l := by simp [hd]

theorem mass_stack (D : Finset ℤ) :
    mass (stack D pts) (stack D lns) = 6*D.card := by
  have hl : ∀ l ∈ stack D lns, width (stack D pts) l = 2 := by
    intro z hz
    obtain ⟨⟨u,l⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hl⟩ := mem_product.mp h
    exact width_stack hu hl
  unfold mass
  calc
    _ = ∑ _l ∈ stack D lns, (2:ℕ) := by
      apply sum_congr rfl
      intro l h
      rw [hl l h]
    _ = _ := by
      rw [sum_const,smul_eq_mul,stack_card D small_lines,
        show lns.card = 3 by decide +kernel]
      ring

theorem restricted_stack (D : Finset ℤ) :
    restricted (stack D pts) (stack D lns) = 6*D.card := by
  rw [restricted,stack_sum D small_points]
  calc
    _ = ∑ _t ∈ D, restricted pts lns := by
      apply sum_congr rfl
      intro t ht
      unfold restricted
      apply sum_congr rfl
      intro p hp
      rw [stack_sum D small_lines]
      rw [sum_eq_single_of_mem t ht]
      · apply sum_congr rfl
        intro l hl
        rw [allowed_stack ⟨t,ht⟩ hp hl,if_pos rfl]
      · intro u _ hu
        apply sum_eq_zero
        intro l hl
        rw [allowed_stack ⟨t,ht⟩ hp hl,if_neg (Ne.symm hu),card_empty]
    _ = _ := by
      rw [sum_const,smul_eq_mul,show restricted pts lns = 6 by decide +kernel,mul_comm]

theorem cost_floor (P L : Finset Pair) :
    P.card * L.card ≤ (∑ l ∈ L, width P l) + cost P L := by
  rw [← incidence_sum, cost, ← sum_add_distrib]
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p _
  rw [degree,card_filter,← sum_add_distrib]
  calc
    L.card = ∑ _l ∈ L, (1:ℕ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro l _
      by_cases hh : hits p l
      · simp [hh]
      · have hn : gap p l ≠ 0 := sub_ne_zero.mpr (Ne.symm hh)
        have hm : 1 ∈ (gap p l).natAbs.divisors :=
          Nat.mem_divisors.mpr ⟨one_dvd _,Int.natAbs_ne_zero.mpr hn⟩
        exact le_trans (show 1 ≤ (gap p l).natAbs.divisors.card from
          card_pos.mpr ⟨1,hm⟩) (Nat.le_add_left _ _)

theorem cost_stack (D : Finset ℤ) :
    9*D.card^2 ≤ 6*D.card + cost (stack D pts) (stack D lns) := by
  have h := cost_floor (stack D pts) (stack D lns)
  have he : ∑ l ∈ stack D lns, width (stack D pts) l = 6*D.card := by
    rw [stack_sum D small_lines]
    calc
      _ = ∑ _u ∈ D, (6:ℕ) := by
        apply sum_congr rfl
        intro u hu
        have hl : (6:ℕ) = ∑ _l ∈ lns, (2:ℕ) := by decide +kernel
        rw [hl]
        exact sum_congr rfl fun _ hm => width_stack hu hm
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  rw [he, stack_card D small_points,stack_card D small_lines,
    show pts.card = 3 by decide +kernel,show lns.card = 3 by decide +kernel] at h
  convert h using 1
  ring

def translated (D : Finset ℤ) := (D ×ˢ triW).image fun z => z.2+100*z.1

theorem stack_plane (D : Finset ℤ) :
    plane (translated D) triJ 10 = stack D pts := by
  have ho : plane triW triJ 10 = pts := triangle.1
  have ha : ∀ x ∈ triW, -13 ≤ x ∧ x ≤ 17 := by decide +kernel
  have hb : ∀ k ∈ triJ, 1 ≤ k ∧ k ≤ 3 := by decide +kernel
  ext ⟨k,x⟩
  constructor
  · intro hp
    obtain ⟨h,hne,hy⟩ := mem_filter.mp hp
    obtain ⟨hk,hx⟩ := mem_product.mp h
    obtain ⟨⟨t,a⟩,h₁,e₁⟩ := mem_image.mp hx
    obtain ⟨⟨u,b⟩,h₂,e₂⟩ := mem_image.mp hy
    obtain ⟨ht,ha'⟩ := mem_product.mp h₁
    obtain ⟨_,hb'⟩ := mem_product.mp h₂
    have h₃ := ha _ ha'
    have h₄ := ha _ hb'
    have h₅ := hb _ hk
    change a+100*t=x at e₁
    change b+100*u=x-k*(↑(10 : ℕ) : ℤ) at e₂
    dsimp at h₃ h₄ h₅
    have he : a-k*(↑(10 : ℕ) : ℤ)=b := by omega
    have hm : (k,a) ∈ pts := by
      rw [← ho]
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hk,ha'⟩,hne,?_⟩
      change a-k*(↑(10 : ℕ) : ℤ) ∈ triW
      rwa [he]
    exact mem_image.mpr ⟨(t,k,a),mem_product.mpr ⟨ht,hm⟩,Prod.ext rfl e₁⟩
  · intro hs
    obtain ⟨⟨t,i,a⟩,hm,he⟩ := mem_image.mp hs
    obtain ⟨ht,hp⟩ := mem_product.mp hm
    change (i,a) ∈ pts at hp
    rw [← ho] at hp
    obtain ⟨h,hne,hb'⟩ := mem_filter.mp hp
    obtain ⟨hi,ha'⟩ := mem_product.mp h
    rw [← he]
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hi,?_⟩,hne,?_⟩
    · exact mem_image.mpr ⟨(t,a),mem_product.mpr ⟨ht,ha'⟩,rfl⟩
    · refine mem_image.mpr ⟨(t,a-i*(↑(10 : ℕ) : ℤ)),mem_product.mpr ⟨ht,hb'⟩,?_⟩
      simp only [shift]
      ring

theorem translated_example (D : Finset ℤ) :
    let P := plane (translated D) triJ 10
    let L := stack D lns
    P.card = 3*D.card ∧ L.card = 3*D.card ∧
    (∀ l ∈ L, width P l = 2) ∧
    mass P L = 6*D.card ∧ restricted P L = 6*D.card ∧
    (mass P L)^2 = P.card*(mass P L + restricted P L) ∧
    9*D.card^2 ≤ 6*D.card + cost P L := by
  rw [stack_plane D]
  have hp : (stack D pts).card = 3*D.card := by
    rw [stack_card D small_points,show pts.card = 3 by decide +kernel,mul_comm]
  refine ⟨hp,?_,?_,mass_stack D,restricted_stack D,?_,cost_stack D⟩
  · rw [stack_card D small_lines,show lns.card = 3 by decide +kernel,mul_comm]
  · intro z hz
    obtain ⟨⟨u,l⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hl⟩ := mem_product.mp h
    exact width_stack hu hl
  · rw [mass_stack,restricted_stack,hp]
    ring

end OffsetBounds
