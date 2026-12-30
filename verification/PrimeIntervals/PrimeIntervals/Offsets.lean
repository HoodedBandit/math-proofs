import PrimeIntervals.Energy

namespace Grimm.Geometry
open Finset
set_option maxHeartbeats 1300000

def plane (W J : Finset ℤ) (h : ℕ) : Finset Pair :=
  (J ×ˢ W).filter fun p => p.1 ≠ 0 ∧ p.2 - p.1*h ∈ W

def common (W J : Finset ℤ) (h : ℕ) (l : Pair) : Finset ℤ :=
  J.filter fun k => k ≠ 0 ∧ l.2+l.1*k ∈ W ∧ l.2+(l.1-h)*k ∈ W

theorem common_card (W J : Finset ℤ) (h : ℕ) (l : Pair) :
    (common W J h l).card = width (plane W J h) l := by
  apply card_bij (fun k _ => (k,l.2+l.1*k))
  · intro k hk
    obtain ⟨hk,hz,hx,hy⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hk,hx⟩,hz,?_⟩,rfl⟩
    change l.2 + l.1*k - k*h ∈ W
    rwa [show l.2 + l.1*k-k*h = l.2+(l.1-h)*k by ring]
  · intro i _ j _ hij
    exact congrArg Prod.fst hij
  · rintro ⟨k,x⟩ hx
    obtain ⟨hp,he⟩ := mem_filter.mp hx
    change x = l.2+l.1*k at he
    subst x
    obtain ⟨hp,hn,hs⟩ := mem_filter.mp hp
    obtain ⟨hk,hw⟩ := mem_product.mp hp
    refine ⟨k,mem_filter.mpr ⟨hk,hn,hw,?_⟩,rfl⟩
    change l.2+l.1*k-k*h ∈ W at hs
    rwa [show l.2+(l.1-h)*k = l.2+l.1*k-k*h by ring]

def encode (z : Σ _ : ℕ, Pair) : Σ _ : Pair, ℕ :=
  ⟨(z.2.2,z.2.2-z.2.1*z.1),z.1⟩

theorem total_points {H : Finset ℕ} {W J : Finset ℤ} {D : ℕ}
    (hh : ∀ h ∈ H, 0 < h)
    (hd : ∀ x ∈ W, ∀ y ∈ W, (x-y).natAbs.divisors.card ≤ D) :
    ∑ h ∈ H, (plane W J h).card ≤ W.card*W.card*D := by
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
  · unfold t
    rw [card_sigma,← card_product,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => hd _ (mem_product.mp hp).1 _ (mem_product.mp hp).2

/-- The common-offset second moment over all positive differences. -/
theorem offset_energy {H : Finset ℕ} {W J : Finset ℤ} {L : ℕ → Finset Pair}
    {R T K D : ℕ} (hh : ∀ h ∈ H, 0 < h)
    (hd : ∀ x ∈ W, ∀ y ∈ W, (x-y).natAbs.divisors.card ≤ D)
    (hr : ∀ h ∈ H, ∀ l ∈ L h, (common W J h l).card ≤ R)
    (ht : ∀ h ∈ H, ∀ p ∈ plane W J h, ∀ l ∈ L h, (gap p l).natAbs.divisors.card ≤ T)
    (hk : ∀ h ∈ H, 2*R*(L h).card*T ≤ K^2) :
    ∑ h ∈ H, ∑ l ∈ L h, (common W J h l).card^2 ≤
      (∑ h ∈ H, (L h).card) + 2*(W.card*W.card*D*(R+K)) := by
  simp only [common_card] at hr ⊢
  calc
    _ ≤ ∑ h ∈ H, ((L h).card + 2*((plane W J h).card*(R+K))) :=
      sum_le_sum fun h hm => line_energy (hr h hm) (ht h hm) (hk h hm)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← sum_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (total_points hh hd))) _

end Grimm.Geometry
