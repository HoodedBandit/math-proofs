import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Hall reduction for positive integers. -/
namespace Grimm
open Finset

def Matches (s : Finset ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Set.InjOn f (↑s) ∧ ∀ n ∈ s, (f n).Prime ∧ f n ∣ n

def support (s : Finset ℕ) : Finset ℕ := s.biUnion Nat.primeFactors

def MinimalDefect (s : Finset ℕ) : Prop :=
  (support s).card < s.card ∧ ∀ t : Finset ℕ, t ⊂ s → t.card ≤ (support t).card

theorem matches_of_Hall {s : Finset ℕ} (h : ∀ t ⊆ s, t.card ≤ (support t).card) :
    Matches s := by
  classical
  have hall : ∀ t : Finset ↥s, t.card ≤ (t.biUnion fun x => x.val.primeFactors).card := by
    intro t
    have ht : t.image (fun x : ↥s => x.val) ⊆ s := by
      intro n hn
      obtain ⟨x, _, rfl⟩ := mem_image.mp hn
      exact x.property
    have he := h _ ht
    rw [card_image_of_injective _ Subtype.coe_injective, support] at he
    apply le_trans he (card_le_card ?_)
    intro p hp
    obtain ⟨n, hn, hd⟩ := mem_biUnion.mp hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    exact mem_biUnion.mpr ⟨x,hx,hd⟩
  obtain ⟨f, inj, val⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hall
  refine ⟨fun n => if hn : n ∈ s then f ⟨n,hn⟩ else 0, ?_, ?_⟩
  · intro x hx y hy hxy
    change x ∈ s at hx
    change y ∈ s at hy
    simp only [dif_pos hx, dif_pos hy] at hxy
    exact congrArg Subtype.val (inj hxy)
  · intro x hx
    simp only [dif_pos hx]
    exact ⟨(Nat.mem_primeFactors.mp (val ⟨x,hx⟩)).1,
      (Nat.mem_primeFactors.mp (val ⟨x,hx⟩)).2.1⟩

theorem defect_of_failure {s : Finset ℕ} (h : ¬ Matches s) :
    ∃ t ⊆ s, MinimalDefect t := by
  classical
  have bad : ¬ ∀ t ⊆ s, t.card ≤ (support t).card := fun hh => h (matches_of_Hall hh)
  push_neg at bad
  obtain ⟨t, ht, hbad⟩ := bad
  let family := s.powerset.filter (fun a => (support a).card < a.card)
  obtain ⟨u, hu, hmin⟩ := family.exists_minimal
    ⟨t, mem_filter.mpr ⟨mem_powerset.mpr ht,hbad⟩⟩
  obtain ⟨hsub, hd⟩ := mem_filter.mp hu
  have hus := mem_powerset.mp hsub
  refine ⟨u, hus, hd, ?_⟩
  intro v hv
  by_contra! hb
  exact hmin v (mem_filter.mpr ⟨mem_powerset.mpr (hv.1.trans hus), hb⟩) hv

theorem deletion {s : Finset ℕ} (h : MinimalDefect s) {n : ℕ} (hn : n ∈ s) :
    support (s.erase n) = support s ∧ (support s).card + 1 = s.card := by
  have sub : support (s.erase n) ⊆ support s := by
    intro p hp
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨x,(mem_erase.mp hx).2,hp⟩
  have h1 := h.1
  have h2 := h.2 _ (erase_ssubset hn)
  rw [card_erase_of_mem hn] at h2
  have h3 := card_le_card sub
  exact ⟨eq_of_subset_of_card_le sub (by omega), by omega⟩

theorem shared_prime {s : Finset ℕ} (h : MinimalDefect s) {n p : ℕ} (hn : n ∈ s)
    (hp : p ∈ n.primeFactors) : ∃ m ∈ s, m ≠ n ∧ p ∣ m := by
  have ha : p ∈ support (s.erase n) := by
    rw [(deletion h hn).1]
    exact mem_biUnion.mpr ⟨n,hn,hp⟩
  obtain ⟨m,hm,hp'⟩ := mem_biUnion.mp ha
  exact ⟨m,(mem_erase.mp hm).2,(mem_erase.mp hm).1,(Nat.mem_primeFactors.mp hp').2.1⟩

theorem support_bound {s : Finset ℕ} (h : MinimalDefect s) {a d : ℕ}
    (span : ∀ m ∈ s, a ≤ m ∧ m ≤ a+d) {p : ℕ} (hp : p ∈ support s) : p ≤ d := by
  obtain ⟨n, hn, hpn⟩ := mem_biUnion.mp hp
  obtain ⟨m, hm, hne, hpm⟩ := shared_prime h hn hpn
  have hd := (Nat.mem_primeFactors.mp hpn).2.1
  have h1 := span n hn
  have h2 := span m hm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_sub hd hpm)) (by omega)
  · exact le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_sub hpm hd)) (by omega)

end Grimm
