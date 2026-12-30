import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace OffsetBounds
open Finset

/-- The offset-plane map, for arbitrary integer sets. -/
theorem incidence (s : Set ℤ) (y v v' k : ℤ) :
    (y + v*k ∈ s ∧ y + v'*k ∈ s) ↔
      (y + v*k ∈ s ∧ y + v*k - k*(v-v') ∈ s) := by
  rw [show y + v*k - k*(v-v') = y + v'*k by ring]

/-- A nonreturning path determines a signed factorization. -/
theorem path_factorization {k₀ x₀ y₀ v₀ y v k : ℤ}
    (h₀ : x₀ = y + v*k₀) (h : y + v*k = y₀ + v₀*k) :
    (v-v₀)*(k-k₀) = y₀ + v₀*k₀ - x₀ := by
  linarith only [h₀,h]

/-- Fixing the first signed factor and both endpoints fixes the entire path. -/
theorem path_unique {k₀ x₀ y₀ v₀ y v k y' v' k' : ℤ}
    (h₀ : x₀ = y + v*k₀) (h : y + v*k = y₀ + v₀*k)
    (h₀' : x₀ = y' + v'*k₀) (h' : y' + v'*k' = y₀ + v₀*k')
    (hne : v ≠ v₀) (he : v-v₀ = v'-v₀) : v = v' ∧ y = y' ∧ k = k' := by
  have hv : v = v' := by omega
  subst v'
  have eq := (path_factorization h₀ h).trans (path_factorization h₀' h').symm
  have hk := mul_left_cancel₀ (sub_ne_zero.mpr hne) eq
  exact ⟨rfl, by linarith only [h₀,h₀'], by omega⟩

end OffsetBounds
