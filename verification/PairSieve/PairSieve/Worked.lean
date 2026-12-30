import PairSieve.Dominance
namespace PairSieve
open Finset
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

def firstRow : Row := ⟨0,396,792,792,396,132,594,275,43,43⟩
def sample : Finset ℕ := {30,60,90,120,150,180,210,240,270,300,330}
def testSite (mark : Bool) : Site :=
  ⟨∅, {6,10}, if mark then {{6,10}} else ∅, fun _ => ∅⟩

theorem example_scores :
    firstRow ∈ rows ∧ score firstRow (testSite true) (capacity (testSite true)) = 4752 ∧
      score firstRow (testSite false) (capacity (testSite false)) = 3960 := by
  refine ⟨List.mem_cons_self,?_⟩
  decide +kernel

theorem sample_divisors : ∀ n ∈ sample, 0 < n ∧ n ≤ 330 ∧ 6 ∣ n ∧ 10 ∣ n := by
  decide +kernel

theorem compute_factors (n : ℕ) (hn : 0 < n) :
    n.primeFactors = (Icc 1 n).filter (fun p => p.Prime ∧ p ∣ n) := by
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, mem_Icc]
  exact ⟨fun ⟨pr,dv,_⟩ => ⟨⟨pr.pos,Nat.le_of_dvd hn dv⟩,pr,dv⟩,
         fun ⟨_,pr,dv⟩ => ⟨pr,dv,hn.ne'⟩⟩

theorem sample_valid (mark : Bool) : ∀ n ∈ sample, Valid 7 6 6 n (testSite mark) := by
  intro n hn
  obtain ⟨hp,hl,h6,h10⟩ := sample_divisors n hn
  refine ⟨hp, by omega, by omega, ?_, ?_, ?_⟩
  · simp [testSite]
  · intro d hd
    have hd' : d = 6 ∨ d = 10 := by simpa [testSite] using hd
    refine ⟨by rcases hd' with rfl | rfl <;> assumption, by omega, ?_⟩
    intro p pr dv
    have hsmall : ∀ q ∈ (6 : ℕ).primeFactors ∪ (10 : ℕ).primeFactors, q < 6 := by
      rw [compute_factors 6 (by decide), compute_factors 10 (by decide)]
      decide +kernel
    apply hsmall
    rcases hd' with rfl | rfl
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by decide⟩)
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by decide⟩)
  · cases mark <;> decide +kernel

theorem sample_cost : (∑ n ∈ sample, ((large 7 n).card : ℤ)) = 1 ∧ sample.card = 11 := by
  have eq : ∀ n ∈ sample, large 7 n = ((Icc 1 n).filter fun p => p.Prime ∧ p ∣ n).filter (7 < ·) := by
    intro n hn
    rw [large,compute_factors n (sample_divisors n hn).1]
  rw [sum_congr rfl (fun n hn => congrArg (fun s : Finset ℕ => (s.card : ℤ)) (eq n hn))]
  decide +kernel

theorem sample_comparison :
    10 ≤ (smooth sample 7).card ∧
    8*4752 < (38808 : ℤ) ∧ (38808 : ℤ) ≤ 9*4752 ∧
    11*(3960 : ℤ)-4752 = 38808 ∧ 11*(4752 : ℤ)-4752 = 10*4752 := by
  have h := divisor_sieve (fun _ => testSite true) 4752 example_scores.1
    (by decide) (by decide) (sample_valid true)
  rw [sample_cost.1, sum_const, sample_cost.2, example_scores.2.1] at h
  norm_num [firstRow] at h
  omega

theorem alternative_cap :
    9*(3960 : ℤ) < 11*3960-4752 ∧ 11*(3960 : ℤ)-4752 ≤ 10*3960 ∧
      (sample.card : ℤ) - charges sample 7 = 10 := by
  rw [charges,sample_cost.1,sample_cost.2]
  decide +kernel

end PairSieve
