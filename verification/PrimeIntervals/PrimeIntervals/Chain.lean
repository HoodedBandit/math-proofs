import PrimeIntervals.Two
import PrimeIntervals.Offsets
import PrimeIntervals.Weights
import PrimeIntervals.Hall
import PrimeIntervals.Incidence
import PrimeIntervals.Endpoint

/-! Final contradiction in one chain. This file makes the missing
asymptotic passage from actual integers to limiting exponents explicit. -/
namespace Grimm.Endpoint
open Finset
set_option maxHeartbeats 2000000

variable (p : Parameters)
local notation "W" => (3.68812 : ℝ)
local notation "bst" => (4 - W / 2)
local notation "K" => (3 * W / 2 - 5)
local notation "U" => (5 * W / 2 - 9)
local notation "E" => (4 - W)
local notation "Yst" => (2 * bst + U)
local notation "Dst" => (13 / 6 + W / 12)
local notation "w" => (W - p.d)
local notation "b" => (bst + p.d / 2 + p.lam)
local notation "a" => (b + p.a₀)
local notation "c" => (b + p.z)
local notation "r" => (1 + p.z)
local notation "β₀" => (w - a)
local notation "k" => (β₀ - r)
local notation "u" => (2 * k + b - 3)
local notation "v" => (u - p.q)
local notation "g" => (2*p.lam - p.a₀ - 4*p.z)
local notation "Y" => (2*a + u)
local notation "τ" => (p.t + v/2)
local notation "F" => (4-w+p.a₀+2*p.z-v+p.e+τ)
local notation "Q" => (p.m-b+2*p.e)
local notation "mass" => (b + Q)
local notation "Δ" => (2*b-c-2)
local notation "T₀" => (u+a+4+2*p.z-2*p.e)
local notation "G" => (2*T₀-u-2*c-(b+r)/2)
local notation "lo" => (0.22 : ℝ)
local notation "hi" => (0.43 : ℝ)
local notation "S" => (2.8095 : ℝ)
local notation "L" => (0.255 : ℝ)

local notation "ampX" => (Yst*p.x+lo*(p.lam-2*p.z)-3*hi*p.d/2)
local notation "dp" => ((2*a-9*u-mass+Δ)/36)
local notation "dl" => ((18*L-10*u-mass+Δ)/36)
local notation "loss" => (max 0 (max dp dl))
variable (ν : ℝ)
local notation "base" => (β₀+2*mass-Δ/2-G)
local notation "U₀" => ((ν-u)/2)
local notation "U₁" => ((S-u-mass)/2)
local notation "U₂" => ((2*a-ν-mass)/2)
local notation "L₁" => (lo*(Y/2-ν)-(p.q+τ))
local notation "L₃" => (lo*(Y/2-ν)-3*(p.q+τ))
local notation "A₁" => ((2*a-ampX+(2*hi-1)*ν+(p.q+2*p.t)-mass)/2)
local notation "A₃" => ((2*a-ampX+(2*hi-1)*ν+3*(p.q+2*p.t)-mass)/2)


def PrimitiveLoss (R : ℝ) : Prop :=
  R ≤ 0 ∨ (R ≤ ν-u ∧ R ≤ max (S-u-mass) (2*a-ν-mass) ∧
    (0 < L₁ → R ≤ 2*a-ampX+(2*hi-1)*ν+(p.q+2*p.t)-mass) ∧
    (0 < L₃ → R ≤ 2*a-ampX+(2*hi-1)*ν+3*(p.q+2*p.t)-mass))

theorem primitive_cost {R : ℝ} (h : PrimitiveLoss p ν R) :
    Band p ν (base+loss+R/2) := by
  rcases h with hd|⟨ht,hy,ha,hb⟩
  · exact Or.inl (add_le_of_nonpos_right (by linarith only [hd]))
  right
  refine ⟨add_le_add_left (div_le_div_of_nonneg_right (ht) (by norm_num)) _,?_,?_,?_⟩
  · rcases le_max_iff.mp hy with h1|h2
    · exact le_max_of_le_left (add_le_add_left (div_le_div_of_nonneg_right (h1) (by norm_num)) _)
    · exact le_max_of_le_right (add_le_add_left (div_le_div_of_nonneg_right (h2) (by norm_num)) _)
  · intro h1
    exact add_le_add_left (div_le_div_of_nonneg_right (ha h1) (by norm_num)) _
  · intro h3
    exact add_le_add_left (div_le_div_of_nonneg_right (hb h3) (by norm_num)) _

/-- Limiting exponents, with distinct-prime and equal-prime terms separated. -/
structure Moment where
  overlap : ℝ
  gram : ℝ
  first : ℝ
  second : ℝ
  R : ℝ
  y : ℝ
  s : ℝ
  t : ℝ
  z : ℝ

/-- Required consequences of the analytic steps of §§1–3.
These are hypotheses in the reduction, never global postulates. -/
structure MomentBounds (m : Moment) : Prop where
  geometric : m.overlap ≤ 2*c+(b+r)/2
  transfer : 2*T₀ ≤ m.overlap+u+m.gram
  pieces : m.gram ≤ max (b+r+Q+2*β₀-u)
    (max (b+r+2*Q+β₀+3*a/8) ((m.first+m.second)/2))
  divisors : 0 ≤ m.y
  short : m.s ≤ L
  lengths : m.s+m.t+m.z = β₀-m.y
  full : m.first ≤ 2*mass+m.s+2*m.t+2*m.z+m.y+m.R
  offdiag : m.second ≤ 2*mass-Δ+m.s+
    max 0 (max (2*a) (18*m.s-u+m.y)-9*(u-m.y)-mass+Δ)/18
  primitive : PrimitiveLoss p ν m.R

theorem contradictory_moments (h : Estimates p) (m : Moment)
    (hm : MomentBounds p ν m) : False := by
  obtain ⟨_,_,_,_,_,_,_,same,both,_,_,_,_⟩ := transfer p h
  have required : G ≤ m.gram := by linarith only [hm.geometric,hm.transfer]
  have hneq := Geometry.adjacent_loss hm.divisors hm.short hm.lengths hm.full hm.offdiag
  have hneg := band_negative p ν h _ (primitive_cost p ν hm.primitive)
  have hlt : (m.first+m.second)/2 < G := by linarith only [hneq,hneg]
  exact (not_lt_of_ge required) (hm.pieces.trans_lt (max_lt same (max_lt both hlt)))

/-- A real starting point covers the integer-starting-point version too. -/
def InBlock (X : ℝ) (s : Finset ℕ) : Prop :=
  ∀ n ∈ s, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + (Real.log X) ^ W

def Target : Prop :=
  ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ s, InBlock X s → Matches s

def GoodPair (X : ℝ) (s : Finset ℕ) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
    (Powers.heavy ⌊(Real.log X)^W⌋₊ x).card + (Powers.heavy ⌊(Real.log X)^W⌋₊ y).card ≤ 2 ∧
    s.card * (x.primeFactors.card + y.primeFactors.card) <
      6 * ∑ i ∈ s, i.primeFactors.card

theorem pair_of_defect {X : ℝ} (hX : 2 ≤ X) {s : Finset ℕ}
    (hb : InBlock X s) (h : MinimalDefect s) : GoodPair X s := by
  have hpos : 0 < s.card := lt_of_le_of_lt (Nat.zero_le _) h.1
  obtain ⟨n,hn⟩ := card_pos.mp hpos
  have ht : 1 < n := by
    have hh : (1 : ℝ) < n := by linarith [(hb n hn).1]
    exact_mod_cast hh
  have hp := Nat.nonempty_primeFactors.mpr ht
  have hs : 0 < (support s).card := by
    obtain ⟨p,hp⟩ := hp
    exact card_pos.mpr ⟨p,mem_biUnion.mpr ⟨n,hn,hp⟩⟩
  apply Powers.two_members h _ (lt_of_le_of_lt hs h.1)
  · exact lt_of_lt_of_le (card_pos.mpr hp)
      (single_le_sum (f := fun i : ℕ => i.primeFactors.card) (fun _ _ => Nat.zero_le _) hn)
  · intro x hx y hy
    by_cases hyx : y ≤ x
    · omega
    have hle : y-x ≤ ⌊(Real.log X)^W⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub (by omega : x ≤ y)]
      linarith [(hb x hx).1,(hb y hy).2]
    omega

/-- Open proof obligation. A sequence of arbitrarily large obstructions
must yield both lists of limiting exponents. The second list depends on
the clipping and deletion constraints proved for the first. -/
def Extraction : Prop :=
  (∀ X₀ : ℝ, ∃ X ≥ X₀, ∃ s, InBlock X s ∧ MinimalDefect s ∧
      (support s).card+1 = s.card ∧ GoodPair X s ∧ ∀ q ∈ support s, q ≤ ⌊(Real.log X)^W⌋₊) →
  ∃ p : Parameters, Estimates p ∧
    (2*p.lam-p.a₀-4*p.z+0.22 < 3*0.095 →
      2*0.095 < 2*((3.68812-p.d)-(4-3.68812/2+p.d/2+p.lam+p.a₀)-(1+p.z))
        +(4-3.68812/2+p.d/2+p.lam)-3-p.z →
      ∃ q : Parameters, Estimates q ∧ ∃ t m, MomentBounds q t m)

theorem conditional_matching (h : Extraction) : Target := by
  unfold Target
  by_contra! bad
  have hin : ∀ X₀ : ℝ, ∃ X ≥ X₀, ∃ s, InBlock X s ∧ MinimalDefect s ∧
      (support s).card+1 = s.card ∧ GoodPair X s ∧ ∀ q ∈ support s, q ≤ ⌊(Real.log X)^W⌋₊ := by
    intro X₀
    obtain ⟨X,hX,s,hb,hs⟩ := bad (max X₀ 2)
    obtain ⟨t,ht,hd⟩ := defect_of_failure hs
    have hw : InBlock X t := fun n hn => hb n (ht hn)
    have hpos : 0 < t.card := lt_of_le_of_lt (Nat.zero_le _) hd.1
    obtain ⟨n,hn⟩ := card_pos.mp hpos
    refine ⟨X,(le_max_left _ _).trans hX,t,hw,hd,(deletion hd hn).2,
      pair_of_defect ((le_max_right _ _).trans hX) hw hd,?_⟩
    intro q hq
    obtain ⟨i,hmemi,hq⟩ := mem_biUnion.mp hq
    obtain ⟨j,hj,hne,hqj⟩ := shared_prime hd hmemi hq
    have hqi := (Nat.mem_primeFactors.mp hq).2.1
    have hmemi' := hw i hmemi
    have hj' := hw j hj
    apply Nat.le_floor
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hu : q ≤ i-j := Nat.le_of_dvd (by omega) (Nat.dvd_sub hqi hqj)
      apply (Nat.cast_le.mpr hu).trans
      rw [Nat.cast_sub hlt.le]
      linarith
    · have hu : q ≤ j-i := Nat.le_of_dvd (by omega) (Nat.dvd_sub hqj hqi)
      apply (Nat.cast_le.mpr hu).trans
      rw [Nat.cast_sub hgt.le]
      linarith
  obtain ⟨p,hp,hp'⟩ := h hin
  obtain ⟨_,_,hc,hd,_⟩ := transfer p hp
  obtain ⟨q,hq,t,m,hm⟩ := hp' hc hd
  exact contradictory_moments q t hq m hm

end Grimm.Endpoint

