import SmoothIntervals.Stars

namespace Grimm.Stars
open Finset

/-- The surviving competitors avoid all eligible additional partner primes. -/
def competitors (F s forbidden : Finset ℕ) (factors : ℕ → Finset ℕ) :=
  (F \ s).filter fun d => Disjoint (factors d) forbidden

theorem competitors_empty {F s : Finset ℕ} (hs : s ⊆ F) (hc : s.card = 2)
    (factors : ℕ → Finset ℕ) :
    (F.card : ℤ) = 2 + ((competitors F s ∅ factors).card : ℤ) := by
  have ht := card_le_card hs
  have h : competitors F s ∅ factors = F \ s := by
    ext d
    simp [competitors]
  rw [h, card_sdiff hs]
  omega

/-- Integer exponent budgets are in millionths. Extra tolerance costs one tick. -/
theorem star_bound (F : Finset ℕ) (stars : Finset (Finset ℕ)) (factors : ℕ → Finset ℕ)
    (bad : Finset ℕ → Finset ℕ)
    (hs : ∀ s ∈ stars, s ⊆ F ∧ s.card = 2)
    {r : Row} (hr : r ∈ rows) {e i : ℤ} (he : e = 0 ∨ e = 1)
    (hi : 0 ≤ i) (ha : 125700*i + 399479 < 1000001)
    (hb : F.Nonempty → 125700*i + 399479 + 136932 < 1000001) :
    ∑ s ∈ stars, phi r i (bad s).card
      (((F \ s).filter fun d => Disjoint (factors d) (bad s)).card) ≤
      slack r e i F.card := by
  have hi' : i ≤ 4 := by omega
  have h4 : i = 4 → (F.card : ℤ) = 0 := by
    intro h
    by_contra hne
    have ht := hb (card_pos.mp (by omega))
    omega
  apply subtract_stars stars (fun s => ↑(bad s).card)
    (fun s => ↑((F \ s).filter fun d => Disjoint (factors d) (bad s)).card)
    hr he hi hi' (by omega) h4
  · intro s h
    refine ⟨by omega, by omega, ?_⟩
    intro hk
    have hk' : bad s = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨hsub,hcard⟩ := hs s h
    rw [hk']
    exact competitors_empty hsub hcard factors
  · intro hj
    apply card_le_one.mpr
    intro s h t ht
    obtain ⟨ss,cs⟩ := hs s h
    obtain ⟨st,ct⟩ := hs t ht
    exact (eq_of_subset_of_card_le ss (by omega)).trans
      (eq_of_subset_of_card_le st (by omega)).symm

end Grimm.Stars
