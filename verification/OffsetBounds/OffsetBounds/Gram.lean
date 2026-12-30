import OffsetBounds.Family

namespace OffsetBounds
open Finset
set_option maxHeartbeats 1800000

def kernel (V : Finset ℤ) (A : ℤ → Finset ℤ) (z : Pair) :=
  (V.filter fun v => z.1 ∈ A v ∧ z.2 ∈ A v).card

def lower (V : Finset ℤ) := (V ×ˢ V).filter fun z => z.2 < z.1

theorem square_count (V : Finset ℤ) (A : ℤ → Finset ℤ) (z : Pair) :
    (kernel V A z)^2 =
      ∑ b ∈ V ×ˢ V, if z ∈ (A b.1 ∩ A b.2) ×ˢ (A b.1 ∩ A b.2) then 1 else 0 := by
  let F := V.filter fun v => z.1 ∈ A v ∧ z.2 ∈ A v
  have he : F ×ˢ F = (V ×ˢ V).filter fun b => z ∈ (A b.1 ∩ A b.2) ×ˢ (A b.1 ∩ A b.2) := by
    ext b
    simp only [F,mem_product,mem_filter,mem_inter]
    tauto
  change F.card ^ 2 = _
  rw [sq,← card_product,he,card_filter]

theorem gram {J V : Finset ℤ} {A : ℤ → Finset ℤ}
    (ha : ∀ v ∈ V, A v ⊆ J) :
    ∑ z ∈ J ×ˢ J, (kernel V A z)^2 =
      ∑ b ∈ V ×ˢ V, (A b.1 ∩ A b.2).card^2 := by
  simp only [square_count]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  have sub : (A b.1 ∩ A b.2) ⊆ J :=
    fun _ hm => ha b.1 (mem_product.mp hb).1 (mem_inter.mp hm).1
  have he : ((J ×ˢ J).filter fun z => z ∈ (A b.1 ∩ A b.2) ×ˢ (A b.1 ∩ A b.2)) =
      (A b.1 ∩ A b.2) ×ˢ (A b.1 ∩ A b.2) := by
    ext z
    exact mem_filter.trans (and_iff_right_of_imp fun hz => product_subset_product sub sub hz)
  rw [← card_filter,he,card_product,sq]

theorem split_gram (V : Finset ℤ) (A : ℤ → Finset ℤ) :
    ∑ b ∈ V ×ˢ V, (A b.1 ∩ A b.2).card^2 =
      (∑ v ∈ V, (A v).card^2) + 2* ∑ b ∈ lower V, (A b.1 ∩ A b.2).card^2 := by
  let f := fun v u : ℤ => if u < v then (A v ∩ A u).card^2 else 0
  have hp : ∀ v u, (A v ∩ A u).card^2 =
      (if v = u then (A v).card^2 else 0) + f v u + f u v := by
    intro v u
    rcases lt_trichotomy v u with h|h|h
    · simp [f,h,h.ne,not_lt.mpr h.le,inter_comm]
    · subst u; simp [f]
    · simp [f,h,h.ne',not_lt.mpr h.le]
  have he : ∑ v ∈ V, ∑ u ∈ V, f u v = ∑ v ∈ V, ∑ u ∈ V, f v u := sum_comm
  have hd : ∀ v ∈ V, (∑ u ∈ V, if v = u then (A v).card^2 else 0) = (A v).card^2 := by
    intro v hv
    simp [hv]
  rw [sum_product,lower,sum_filter,sum_product]
  conv_lhs => simp only [hp,sum_add_distrib]
  rw [he,sum_congr rfl hd,two_mul,add_assoc]

def branches (Y : Finset ℤ) (V : ℤ → Finset ℤ) := Y.sigma fun y => lower (V y)
def pack (z : Σ _ : ℤ, Pair) : Σ _ : ℕ, Pair :=
  ⟨(z.2.1-z.2.2).toNat, z.2.1, z.1⟩

theorem pack_inj (Y : Finset ℤ) (V : ℤ → Finset ℤ) :
    Set.InjOn pack (↑(branches Y V)) := by
  rintro ⟨y,v,u⟩ h ⟨w,i,j⟩ h' he
  have hu : u < v := (mem_filter.mp (mem_sigma.mp h).2).2
  have hj : j < i := (mem_filter.mp (mem_sigma.mp h').2).2
  have hh : (v-u).toNat = (i-j).toNat := congrArg Sigma.fst he
  have hv : (v,y) = (i,w) := congrArg (fun s : Σ _ : ℕ, Pair => s.2) he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv
  have : u = j := by omega
  subst j
  rfl

end OffsetBounds
