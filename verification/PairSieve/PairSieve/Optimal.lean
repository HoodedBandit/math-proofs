import PairSieve.Worked

namespace PairSieve
open Finset
set_option maxHeartbeats 1200000

def bonus (r : Row) (s : Site) : ℤ :=
  if s.other.card = 2 then max 0 (6*(r.t - r.penalty*s.single.card)) else 0

def chooseMarks (r : Row) (s : Site) : Site :=
  { s with pairs := if s.other.card = 2 ∧ 0 < r.t-r.penalty*s.single.card
                   then {s.other} else ∅, avoid := fun _ => ∅ }

variable {B Q R n : ℕ} {s : Site} {r : Row}

theorem valid_choice (r : Row) (hs : Valid B Q R n s) :
    Valid B Q R n (chooseMarks r s) := by
  refine ⟨hs.pos,hs.size,hs.joint,hs.prime,hs.extra,?_⟩
  intro a ha
  simp only [chooseMarks] at ha ⊢
  split at ha
  · rename_i h
    rw [mem_singleton.mp ha]
    exact ⟨Subset.rfl,h.1⟩
  · exact False.elim (not_mem_empty _ ha)

theorem attain (r : Row) (s : Site) :
    reward r (chooseMarks r s) = bonus r s := by
  simp only [reward,chooseMarks,bonus]
  split
  · rename_i h
    rw [if_pos h.1,sum_singleton]
    simp [competitors,phi]
    omega
  · rename_i h
    rw [sum_empty]
    split <;> omega

theorem optimal (hr : r ∈ rows) (hs : Valid B Q R n s) : reward r s ≤ bonus r s := by
  have hsign := envelope hr (e := 0) (i := 0) (j := 0) (Or.inl rfl)
    le_rfl (by decide) le_rfl (fun _ => rfl)
  have hzero : 0 ≤ bonus r s := by unfold bonus; split <;> omega
  by_cases hex : ∃ t ∈ s.pairs, s.avoid t = ∅ ∧
      competitors s.other t (s.avoid t) Nat.primeFactors = ∅
  · obtain ⟨t,ht,hz,hc⟩ := hex
    rw [hz] at hc
    obtain ⟨hsub,htwo⟩ := hs.marked t ht
    have he := competitors_empty hsub htwo Nat.primeFactors
    rw [hc,card_empty] at he
    have htwo' : s.other.card = 2 := by omega
    have hu : s.pairs = {t} := by
      ext a
      rw [mem_singleton]
      refine ⟨fun ha => ?_,fun h => h.symm ▸ ht⟩
      obtain ⟨hsa,hca⟩ := hs.marked a ha
      exact (eq_of_subset_of_card_le hsa (by omega)).trans
        (eq_of_subset_of_card_le hsub (by omega)).symm
    rw [reward,hu,sum_singleton,hz,hc,card_empty,bonus,if_pos htwo']
    apply le_trans _ (le_max_right _ _)
    unfold phi
    simp
    linarith
  · apply le_trans _ hzero
    apply sum_nonpos
    intro t ht
    apply nonpositive hsign.2.1 hsign.2.2.1 (by omega) (by omega) (by omega)
    by_cases hk : s.avoid t = ∅
    · have hc : competitors s.other t (s.avoid t) Nat.primeFactors ≠ ∅ :=
        fun h => hex ⟨t,ht,hk,h⟩
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hc)
      omega
    · have := card_pos.mpr (nonempty_iff_ne_empty.mpr hk)
      omega

end PairSieve
