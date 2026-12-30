import PairSieve.Polynomial

namespace PairSieve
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

end PairSieve
