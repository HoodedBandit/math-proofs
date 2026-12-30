import SmoothIntervals.Smooth
import SmoothIntervals.Choices

namespace Grimm.Smooth
open Finset Filter

/-- Matching all finite blocks of consecutive composite integers. -/
def GrimmConjecture : Prop :=
  ∀ n k : ℕ, 1 ≤ n → (∀ m ∈ Ioc n (n+k), ¬m.Prime) → Matches (Ioc n (n+k))

/-- It suffices to assume that every shorter prefix is matchable. -/
theorem prefix_diameter (hd : Density) :
    ∀ᶠ n : ℕ in atTop, ∀ length : ℕ,
       (∀ k < length, Matches (Ioc n (n+k))) → length ≤ ⌊H n⌋₊ := by
  filter_upwards [no_matching hd] with n hn
  intro length h
  exact le_of_not_gt fun ht => hn (h _ ht)

theorem prime_gap (hd : Density) (hg : GrimmConjecture) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ q : ℕ, q.Prime → p < q →
       (∀ m : ℕ, p < m → m < q → ¬m.Prime) → q-p ≤ ⌊H p⌋₊ := by
  filter_upwards [no_matching hd] with p hn
  intro hp q _ _ hnext
  by_contra! hgap
  apply hn
  apply hg p _ hp.pos
  intro m hm
  obtain ⟨hpm,hmq⟩ := mem_Ioc.mp hm
  exact hnext m hpm (by omega)

theorem conditional_gap {q : Costs} {C : ℝ} (hq : Enclosed q)
    (hc : 0 < C) (h : Distribution q C) (hg : GrimmConjecture) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ r : ℕ, r.Prime → p < r →
       (∀ m : ℕ, p < m → m < r → ¬m.Prime) → r-p ≤ ⌊H p⌋₊ :=
  prime_gap (conditional_density hq hc h) hg

end Grimm.Smooth
