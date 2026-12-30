import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Grimm.Geometry
open Finset

/-- The offset-plane map, for arbitrary integer sets. -/
theorem incidence (s : Set ℤ) (y v v' k : ℤ) :
    (y + v*k ∈ s ∧ y + v'*k ∈ s) ↔
      (y + v*k ∈ s ∧ y + v*k - k*(v-v') ∈ s) := by
  rw [show y + v*k - k*(v-v') = y + v'*k by ring]

/-- Equation (4) of offset-planes. -/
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

/-- The numerical contradiction of positive-gram §4, conditional on the
incidence and overlap bounds in that section. -/
theorem plane_contradiction {z ell μ n a c ρ : ℝ}
    (ha : a ≤ 2.1581) (hc : c ≤ 2.1582) (hr : ρ ≤ 1.0001)
    (h1 : z+ell+2*μ ≥ c+3.791) (h2 : z+2*n ≥ c+3.791+μ)
    (h3 : z+n ≤ 2*c) (h4 : ell ≤ a) (h5 : μ ≤ ρ) : False := by
  linarith

/-- Adjacent-short (2), for arbitrary real amplitudes (in particular,
absolute values of the three character sums). -/
theorem adjacent_cauchy {ι : Type*} {edges all : Finset ι} (h : edges ⊆ all)
    (A B T : ι → ℝ) :
    (∑ i ∈ edges, (A i * B i * T i)^2)^2 ≤
    (∑ i ∈ all, (A i * (B i)^2 * (T i)^2)^2) * ∑ i ∈ edges, (A i)^2 := by
  let f : ι → ℝ := fun i => A i * (B i)^2 * (T i)^2
  have he : (∑ i ∈ edges, (A i * B i * T i)^2) = ∑ i ∈ edges, f i * A i := by
    apply sum_congr rfl
    intro i _
    dsimp [f]
    ring
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq edges f A).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i _ => sq_nonneg (A i))
  exact sum_le_sum_of_subset_of_nonneg h fun i _ _ => sq_nonneg (f i)

/-- Combining (3) and (4) with nine copies. The exponents s, t, z
correspond to the three gcd-divided lengths. -/
theorem adjacent_loss {m d a u y s t z L β R first second : ℝ}
    (hy : 0 ≤ y) (hs : s ≤ L) (hβ : s+t+z = β-y)
    (h1 : first ≤ 2*m+s+2*t+2*z+y+R)
    (h2 : second ≤ 2*m-d+s+
      max 0 (max (2*a) (18*s-u+y)-9*(u-y)-m+d)/18) :
    (first+second)/2 ≤ 2*m+β-d/2+R/2+
       max 0 (max ((2*a-9*u-m+d)/36) ((18*L-10*u-m+d)/36)) := by
  have h0 := le_max_left (0 : ℝ) (max ((2*a-9*u-m+d)/36) ((18*L-10*u-m+d)/36))
  have hp := (le_max_left ((2*a-9*u-m+d)/36) ((18*L-10*u-m+d)/36)).trans
    (le_max_right (0 : ℝ) _)
  have hl := (le_max_right ((2*a-9*u-m+d)/36) ((18*L-10*u-m+d)/36)).trans
    (le_max_right (0 : ℝ) _)
  rcases max_choice (0 : ℝ) (max (2*a) (18*s-u+y)-9*(u-y)-m+d) with hx | hx
  · rw [hx] at h2
    linarith
  · rw [hx] at h2
    rcases max_choice (2*a) (18*s-u+y) with ht | ht <;> rw [ht] at h2 <;> linarith

end Grimm.Geometry
