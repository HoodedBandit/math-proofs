import OffsetBounds.Gram

namespace OffsetBounds
open Finset
set_option maxHeartbeats 2000000
variable {H : Finset ℕ} {W J Y : Finset ℤ} {L : ℕ → Finset Pair}
  {V : ℤ → Finset ℤ} {A : ℤ → ℤ → Finset ℤ}

/-- The marked sets A may be arbitrary subsets of the actual offsets. -/
def Marked (Y W J : Finset ℤ) (V : ℤ → Finset ℤ) (A : ℤ → ℤ → Finset ℤ) :=
  ∀ y ∈ Y, ∀ v ∈ V y, ∀ k ∈ A y v, k ∈ J ∧ k ≠ 0 ∧ y+v*k ∈ W

def Cover (Y : Finset ℤ) (V : ℤ → Finset ℤ) (H : Finset ℕ) (L : ℕ → Finset Pair) :=
  ∀ y ∈ Y, ∀ v ∈ V y, ∀ u ∈ V y, u < v →
    (v-u).toNat ∈ H ∧ (v,y) ∈ L (v-u).toNat

theorem smaller (hm : Marked Y W J V A) {y v u : ℤ}
    (hy : y ∈ Y) (hv : v ∈ V y) (hu : u ∈ V y) (hlt : u < v) :
    (A y v ∩ A y u) ⊆ common W J (v-u).toNat (v,y) := by
  intro k hk
  obtain ⟨hk₁,hk₂⟩ := mem_inter.mp hk
  obtain ⟨hj,hne,hw⟩ := hm y hy v hv k hk₁
  refine mem_filter.mpr ⟨hj,hne,hw,?_⟩
  change y+(v-((v-u).toNat : ℤ))*k ∈ W
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ v-u), show v-(v-u) = u by ring]
  exact (hm y hy u hu k hk₂).2.2

theorem packed (hm : Marked Y W J V A) (hc : Cover Y V H L) :
    ∑ y ∈ Y, ∑ z ∈ lower (V y), (A y z.1 ∩ A y z.2).card^2 ≤
      incidences H W J L + collisions H W J L := by
  let f := fun t : Σ _ : ℕ, Pair => (common W J t.1 t.2).card^2
  have he : ∑ t ∈ H.sigma L, f t = incidences H W J L + collisions H W J L := by
    rw [sum_sigma,incidences,collisions,← sum_add_distrib]
    apply sum_congr rfl
    intro h _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    change (common W J h l).card ^ 2 = _
    generalize (common W J h l).card = n
    cases n with
    | zero => decide
    | succ n => rw [Nat.succ_sub_one]; ring
  have sub : (branches Y V).image pack ⊆ H.sigma L := by
    intro t ht
    obtain ⟨⟨y,v,u⟩,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨hy,hz⟩ := mem_sigma.mp hz
    obtain ⟨hz,hlt⟩ := mem_filter.mp hz
    obtain ⟨hv,hu⟩ := mem_product.mp hz
    exact mem_sigma.mpr (hc y hy v hv u hu hlt)
  rw [← he,sum_sigma']
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := f) sub (by intros; omega))
  rw [sum_image (pack_inj Y V)]
  apply sum_le_sum
  rintro ⟨y,v,u⟩ hz
  obtain ⟨hy,hz⟩ := mem_sigma.mp hz
  obtain ⟨hz,hlt⟩ := mem_filter.mp hz
  obtain ⟨hv,hu⟩ := mem_product.mp hz
  exact Nat.pow_le_pow_left (card_le_card (smaller hm hy hv hu hlt)) 2

def diagonal (Y : Finset ℤ) (V : ℤ → Finset ℤ) (A : ℤ → ℤ → Finset ℤ) :=
  ∑ y ∈ Y, ∑ v ∈ V y, (A y v).card^2

theorem kernel_bound (hm : Marked Y W J V A) (hc : Cover Y V H L) :
    ∑ y ∈ Y, ∑ z ∈ J ×ˢ J, (kernel (V y) (A y) z)^2 ≤
      diagonal Y V A + 2*(incidences H W J L + collisions H W J L) := by
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (packed hm hc)) _)
  rw [diagonal,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  have hs : ∀ v ∈ V y, A y v ⊆ J := fun v hv k hk => (hm y hy v hv k hk).1
  exact le_of_eq ((gram hs).trans (split_gram _ _))

theorem transfer (hm : Marked Y W J V A) (hc : Cover Y V H L) (w : ℤ → Pair → ℝ) :
    (∑ y ∈ Y, ∑ z ∈ J ×ˢ J, (kernel (V y) (A y) z : ℝ) * w y z)^2 ≤
      ((diagonal Y V A + 2*(incidences H W J L + collisions H W J L) : ℕ) : ℝ) *
      (∑ y ∈ Y, ∑ z ∈ J ×ˢ J, (w y z)^2) := by
  have ht := kernel_bound hm hc
  have hcs := sum_mul_sq_le_sq_mul_sq (Y ×ˢ (J ×ˢ J))
    (fun t => (kernel (V t.1) (A t.1) t.2 : ℝ)) (fun t => w t.1 t.2)
  simp only [sum_product] at hcs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht)
    (sum_nonneg fun y _ => sum_nonneg fun z _ => sq_nonneg (w y z)))
  simpa only [Nat.cast_sum,Nat.cast_pow,sum_product] using hcs

end OffsetBounds
