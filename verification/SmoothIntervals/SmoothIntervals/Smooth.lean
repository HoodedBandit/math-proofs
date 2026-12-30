import SmoothIntervals.Stars
import SmoothIntervals.Density
import SmoothIntervals.Margins

/-! Assembly of the smooth-number comparison. Each record represents an
orientation, n and z. All global estimates are explicit hypotheses. -/
namespace Grimm.Smooth
open Finset Filter Stars

structure Record where
  row : Row
  e : ℤ
  i : ℤ
  j : ℤ
  stars : Finset ℕ
  k : ℕ → ℤ
  extra : ℕ → ℤ

def Admissible (r : Record) : Prop :=
  r.row ∈ rows ∧ (r.e = 0 ∨ r.e = 1) ∧
  0 ≤ r.i ∧ r.i ≤ 4 ∧ 0 ≤ r.j ∧ (r.i = 4 → r.j = 0) ∧
  (∀ x ∈ r.stars, 0 ≤ r.k x ∧ 0 ≤ r.extra x ∧ (r.k x = 0 → r.j = 2+r.extra x)) ∧
  (r.j = 2 → r.stars.card ≤ 1)

/-- Integer form of the correction before normalization. -/
def savings (r : Record) : ℤ := ∑ x ∈ r.stars, phi r.row r.i (r.k x) (r.extra x)
def charge (r : Record) : ℤ := r.e*(2*r.i+r.j)
noncomputable def upper (r : Record) : ℝ :=
  (charge r : ℝ) + ((slack r.row r.e r.i r.j - savings r : ℤ) : ℝ) / (6*(r.row.den : ℝ))

theorem pointwise {r : Record} (h : Admissible r) : (charge r : ℝ) ≤ upper r := by
  obtain ⟨hr,he,hi,hi',hj,h4,hc,hu⟩ := h
  have hn : 0 ≤ slack r.row r.e r.i r.j - savings r :=
    sub_nonneg.mpr (subtract_stars _ _ _ hr he hi hi' hj h4 hc hu)
  have hd := (envelope hr he hi hi' hj h4).1
  unfold upper
  exact le_add_of_nonneg_right (div_nonneg (Int.cast_nonneg.mpr hn)
    (mul_nonneg (by norm_num) (Int.cast_nonneg.mpr hd.le)))

structure CountingData where
  nonsmooth : Finset ℕ
  recAt : ℕ → Record
  weight : ℝ
  full : ℝ
  first : ℝ
  pairs : ℝ
  triples : ℝ
  isolated : ℝ

/-- Values use the normalization in billionths. Finite averaging is done
below. The distribution, error and harmonic estimates are open. -/
structure CountBounds (x : ℝ) (q : Costs) (C : ℝ) (s : Finset ℕ) (D : CountingData) : Prop where
  witness : Witness x s
  weight : 0 ≤ D.weight
  good : ∀ j ∈ D.nonsmooth, Admissible (D.recAt j)
  main : (q.gain-800)*H x ≤ D.full
  classify : D.full ≤ D.weight*(∑ j ∈ D.nonsmooth, (charge (D.recAt j) : ℝ)) +
    C*(s.card : ℝ)/2
  extend : D.weight*(∑ j ∈ D.nonsmooth, upper (D.recAt j)) ≤
    D.first+D.pairs-D.triples-D.isolated+C*(s.card : ℝ)/2
  first : D.first ≤ (q.first+800)*H x
  pairs : D.pairs ≤ (q.pairs+800)*H x
  triples : (q.aaa+q.aab+q.abb+q.cross-800)*H x ≤ D.triples
  isolated : (q.stars-800)*H x ≤ D.isolated

theorem compare_counts {x C : ℝ} {q : Costs} {s : Finset ℕ} {D : CountingData}
    (h : CountBounds x q C s D) : (net q-4000)*H x ≤ C*(s.card : ℝ) := by
  have hlocal := sum_le_sum (s := D.nonsmooth) (fun j hj => pointwise (h.good j hj))
  have ht := mul_le_mul_of_nonneg_left hlocal h.weight
  unfold net
  linarith only [h.main,h.classify,ht,h.extend,h.first,h.pairs,h.triples,h.isolated]

def Distribution (q : Costs) (C : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ s D, CountBounds x q C s D

theorem conditional_density {q : Costs} {C : ℝ} (hq : Enclosed q)
    (hc : 0 < C) (h : Distribution q C) : Density := by
  apply density_of_comparison hq hc
  filter_upwards [h] with x hx
  obtain ⟨s,D,hD⟩ := hx
  exact ⟨s,hD.witness,compare_counts hD⟩

theorem conditional_upper_bound {q : Costs} {C : ℝ} (hq : Enclosed q)
    (hc : 0 < C) (h : Distribution q C) :
    ∀ᶠ n : ℕ in atTop, ¬Matches (Ioc n (n+⌊H n⌋₊)) :=
  no_matching (conditional_density hq hc h)

end Grimm.Smooth
