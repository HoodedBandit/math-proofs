import OffsetBounds.Incidence

/-! Count paths with the actual line widths. -/
namespace OffsetBounds
open Finset
set_option maxHeartbeats 1600000

def loadAt (P L : Finset Pair) (p : Pair) : ℕ :=
  ∑ l ∈ L.filter (hits p), (width P l-1)

theorem total_load (P L : Finset Pair) :
    ∑ p ∈ P, loadAt P L p = ∑ l ∈ L, width P l * (width P l-1) := by
  simp only [loadAt, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [← sum_filter, sum_const, smul_eq_mul]
  rfl

end OffsetBounds
