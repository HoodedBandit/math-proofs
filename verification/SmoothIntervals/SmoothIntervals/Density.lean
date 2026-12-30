import SmoothIntervals.Hall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Independent density argument. No lower matching assumptions. -/
namespace Grimm.Smooth
open Finset Filter Topology

noncomputable def H (x : ℝ) := x ^ (0.399480 : ℝ)
noncomputable def cutoff (x : ℝ) := x ^ (0.399479 : ℝ)

def Witness (x : ℝ) (s : Finset ℕ) : Prop :=
  ∀ n ∈ s, x < (n : ℝ) ∧ (n : ℝ) ≤ x + H x ∧ Even n ∧
    ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ cutoff x

/-- The exact proposed density statement, as a proposition. -/
def Density : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atTop, ∃ s, Witness x s ∧ c * H x ≤ (s.card : ℝ)

/-- The strict exponent gap alone suffices. No prime number theorem needed. -/
theorem small_cutoff {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, cutoff x < c * H x := by
  have ht := tendsto_rpow_neg_atTop (show (0:ℝ) < 0.000001 by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually (gt_mem_nhds hc)] with x hx h
  change x ^ (-(0.000001 : ℝ)) < c at h
  rw [show -(0.000001 : ℝ) = 0.399479-0.399480 by norm_num, Real.rpow_sub hx] at h
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos hx _)).mp h

theorem shortage {x : ℝ} (hx : 0 ≤ x) {s I : Finset ℕ} (hw : Witness x s)
    (hc : cutoff x < (s.card : ℝ)) (hs : s ⊆ I) : ¬Matches I := by
  rintro ⟨f,hf,hval⟩
  have hinj : Set.InjOn f (↑s) := hf.mono (show (↑s : Set ℕ) ⊆ (↑I : Set ℕ) from hs)
  have hsub : s.image f ⊆ Icc 1 ⌊cutoff x⌋₊ := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    have hfn := hval n (hs hn)
    exact mem_Icc.mpr ⟨hfn.1.pos, Nat.le_floor ((hw n hn).2.2.2 _ hfn.1 hfn.2)⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Icc] at hcard
  have hn : 0 ≤ cutoff x := Real.rpow_nonneg hx _
  have : s.card ≤ ⌊cutoff x⌋₊ := by omega
  exact (not_lt_of_ge ((Nat.cast_le.mpr this).trans (Nat.floor_le hn))) hc

theorem no_matching (hd : Density) :
    ∀ᶠ n : ℕ in atTop, ¬Matches (Ioc n (n + ⌊H n⌋₊)) := by
  obtain ⟨c,hc,h⟩ := hd
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    tendsto_natCast_atTop_atTop.eventually (small_cutoff hc)] with n he hl
  obtain ⟨s,hw,hs⟩ := he
  apply shortage (Nat.cast_nonneg n) hw (lt_of_lt_of_le hl hs)
  intro m hm
  obtain ⟨hm1,hm2,_⟩ := hw m hm
  have hlt : n < m := Nat.cast_lt.mp hm1
  have hle : ((m-n : ℕ) : ℝ) ≤ H n := by
    rw [Nat.cast_sub hlt.le]
    linarith
  have hh := Nat.le_floor hle
  exact mem_Ioc.mpr ⟨hlt,by omega⟩

/-- A shortest failure cannot contain the entire strictly shorter tail. -/
theorem diameter_bound (hd : Density) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
      (∀ t : Finset ℕ, t ⊂ Icc n (n+d) → Matches t) → d < ⌊H n⌋₊ := by
  filter_upwards [no_matching hd] with n hm
  intro d h
  by_contra! hge
  apply hm
  apply h
  constructor
  · intro a ha
    obtain ⟨h1,h2⟩ := mem_Ioc.mp ha
    exact mem_Icc.mpr ⟨h1.le,by omega⟩
  · intro hsub
    have := (mem_Ioc.mp (hsub (mem_Icc.mpr ⟨le_rfl,Nat.le_add_right n d⟩))).1
    exact (lt_irrefl n) this

/-- Normalized terms of isolated-stars §6 in units of 10⁻⁹. -/
structure Costs where
  gain : ℝ
  first : ℝ
  pairs : ℝ
  aaa : ℝ
  aab : ℝ
  abb : ℝ
  cross : ℝ
  stars : ℝ

def Enclosed (q : Costs) : Prop :=
  21158410 ≤ q.gain ∧ q.first ≤ 13651450 ∧ q.pairs ≤ 7889298 ∧
  73651 ≤ q.aaa ∧ 116370 ≤ q.aab ∧ 20396 ≤ q.abb ∧ 82968 ≤ q.cross ∧ 93001 ≤ q.stars

noncomputable def net (q : Costs) : ℝ :=
  q.gain - q.first - q.pairs + q.aaa + q.aab + q.abb + q.cross + q.stars

theorem surplus {q : Costs} (h : Enclosed q) : 4048 ≤ net q := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  unfold net
  linarith

/-- The comparison is an explicit input. It packages the analytic count,
including normalization and an error allowance of 4000 billionths. -/
def CountComparison (q : Costs) (C : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ s, Witness x s ∧ (net q-4000)*H x ≤ C*(s.card : ℝ)

theorem density_of_comparison {q : Costs} (hq : Enclosed q) {C : ℝ} (hC : 0 < C)
    (hh : CountComparison q C) : Density := by
  refine ⟨48/C,by positivity,?_⟩
  filter_upwards [hh, eventually_gt_atTop (0:ℝ)] with x hx hp
  obtain ⟨s,hw,hs⟩ := hx
  refine ⟨s,hw,?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [surplus hq])
    (Real.rpow_pos_of_pos hp _).le) hs

end Grimm.Smooth
