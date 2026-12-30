import OffsetBounds.Transfer

namespace OffsetBounds
open Finset
set_option maxHeartbeats 2000000

def diffs (Y : Finset ℤ) (V : ℤ → Finset ℤ) :=
  (branches Y V).image fun z => (z.2.1-z.2.2).toNat

def lines (S Y : Finset ℤ) (V : ℤ → Finset ℤ) (h : ℕ) :=
  (S ×ˢ Y).filter fun l => l.1 ∈ V l.2 ∧ l.1 - (h : ℤ) ∈ V l.2

def UniqueMeeting (Y : Finset ℤ) (V : ℤ → Finset ℤ) :=
  ∀ y ∈ Y, ∀ z ∈ Y, ∀ v ∈ V y, ∀ u ∈ V y, u < v → v ∈ V z → u ∈ V z → y = z

variable {S Y W J : Finset ℤ} {V : ℤ → Finset ℤ} {A : ℤ → ℤ → Finset ℤ}

theorem positive_diffs : ∀ h ∈ diffs Y V, 0 < h := by
  intro h hh
  obtain ⟨⟨y,v,u⟩,ht,rfl⟩ := mem_image.mp hh
  have hlt : u < v := (mem_filter.mp (mem_sigma.mp ht).2).2
  change 0 < (v-u).toNat
  omega

theorem canonical_cover (hs : ∀ y ∈ Y, V y ⊆ S) :
    Cover Y V (diffs Y V) (lines S Y V) := by
  intro y hy v hv u hu hlt
  constructor
  · exact mem_image.mpr ⟨⟨y,v,u⟩,mem_sigma.mpr ⟨hy,mem_filter.mpr
      ⟨mem_product.mpr ⟨hv,hu⟩,hlt⟩⟩,rfl⟩
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨hs y hy hv,hy⟩,hv,?_⟩
    change v-((v-u).toNat : ℤ) ∈ V y
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ v-u),show v-(v-u) = u by ring]

theorem line_count (hu : UniqueMeeting Y V) (S : Finset ℤ) {h : ℕ} (hh : 0 < h) :
    (lines S Y V h).card ≤ S.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro l hl
    exact (mem_product.mp (mem_filter.mp hl).1).1
  · rintro ⟨v,y⟩ hy ⟨w,z⟩ hz he
    change v = w at he
    subst w
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hy
    obtain ⟨k₁,k₂,k₃⟩ := mem_filter.mp hz
    have hlt : v-(h : ℤ) < v := by omega
    exact Prod.ext rfl (hu y (mem_product.mp h₁).2 z (mem_product.mp k₁).2
      v h₂ (v-(h : ℤ)) h₃ hlt k₂ k₃)

theorem coprime_meeting (a : ℤ → ℤ)
    (hc : ∀ y ∈ Y, ∀ v ∈ V y, v ∣ y - a v)
    (hp : ∀ y ∈ Y, ∀ z ∈ Y, ∀ v ∈ V y, ∀ u ∈ V y, u < v →
      v.natAbs.Coprime u.natAbs ∧ (y-z).natAbs < v.natAbs*u.natAbs) :
    UniqueMeeting Y V := by
  intro y hy z hz v hv u hu hlt hv' hu'
  obtain ⟨hcop,hs⟩ := hp y hy z hz v hv u hu hlt
  have hdiv : ∀ t ∈ V y, t ∈ V z → t.natAbs ∣ (y-z).natAbs := by
    intro t ht ht'
    apply Int.natAbs_dvd_natAbs.mpr
    have h := dvd_sub (hc y hy t ht) (hc z hz t ht')
    rwa [show y-a t-(z-a t)=y-z by ring] at h
  have h := hcop.mul_dvd_of_dvd_of_dvd (hdiv v hv hv') (hdiv u hu hu')
  by_contra hne
  exact (not_le_of_gt hs) (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) h)

/-- Bilinear bound for an arbitrary marked family with pairwise unique meetings. -/
theorem class_bound (hm : Marked Y W J V A) (hs : ∀ y ∈ Y, V y ⊆ S)
    (hu : UniqueMeeting Y V) (w : ℤ → Pair → ℝ) {R T K : ℕ}
    (hr : ∀ h ∈ diffs Y V, ∀ l ∈ lines S Y V h, (common W J h l).card - 1 ≤ R)
    (ht : ∀ h ∈ diffs Y V, ∀ p ∈ plane W J h, ∀ l ∈ lines S Y V h,
      (gap p l).natAbs.divisors.card ≤ T)
    (hk : 2*R*S.card*T ≤ K^2) :
    (∑ y ∈ Y, ∑ z ∈ J ×ˢ J, (kernel (V y) (A y) z : ℝ) * w y z)^2 ≤
      ((diagonal Y V A + 2*(incidences (diffs Y V) W J (lines S Y V) +
         divisorSum W * (R+K)) : ℕ) : ℝ) *
      (∑ y ∈ Y, ∑ z ∈ J ×ˢ J, (w y z)^2) := by
  have hb := uniform positive_diffs
    (fun h hh => line_count hu S (positive_diffs h hh)) hr ht hk
  refine (transfer hm (canonical_cover hs) w).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hb _)) _))
      (sum_nonneg fun y _ => sum_nonneg fun z _ => sq_nonneg (w y z))

end OffsetBounds
