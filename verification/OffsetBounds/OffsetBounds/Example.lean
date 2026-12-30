import OffsetBounds.Classes
namespace OffsetBounds
open Finset
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def smallW : Finset ℤ := {0,2,3}
def smallJ : Finset ℤ := {2,3}
def smallL (_ : ℕ) : Finset Pair := {(1,0)}

theorem equality_case :
    plane smallW smallJ 1 = {(2,2),(3,3)} ∧
    common smallW smallJ 1 (1,0) = smallJ ∧
    collisions {1} smallW smallJ smallL = 2 ∧
    cost (plane smallW smallJ 1) (smallL 1) = 0 ∧
    (plane smallW smallJ 1).card = 2 := by
  decide +kernel

end OffsetBounds
