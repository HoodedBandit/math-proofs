import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Pointwise inequality in isolated-stars §§2–3. Rows are exact integers.
Each coefficient, including the penalty, has the listed common denominator. -/
namespace Grimm.Stars
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

structure Row where
  start : ℕ
  den : ℤ
  c : ℤ
  u : ℤ
  v : ℤ
  t : ℤ
  ell : ℤ
  m : ℤ
  n : ℤ
  penalty : ℤ

def rows : List Row := [
  ⟨0, 396, 792, 792, 396, 132, 594, 275, 43, 43⟩,
  ⟨18000, 156, 312, 312, 156, 52, 234, 108, 17, 17⟩,
  ⟨24500, 7947, 17496, 14292, 6345, 2382, 9918, 3850, 780, 2382⟩,
  ⟨28100, 1227, 2712, 2196, 969, 366, 1518, 616, 108, 366⟩,
  ⟨30000, 7, 16, 12, 5, 2, 8, 3, 0, 2⟩,
  ⟨32000, 8, 20, 12, 5, 2, 7, 2, 0, 2⟩,
  ⟨34500, 13, 35, 17, 7, 3, 8, 1, 0, 3⟩,
  ⟨37500, 14, 40, 16, 7, 3, 4, 0, 0, 2⟩,
  ⟨40800, 30, 90, 30, 15, 6, 0, 0, 1, 1⟩,
  ⟨41500, 22, 72, 20, 9, 4, 0, 0, 0, 2⟩,
  ⟨43500, 24, 84, 20, 9, 4, 0, 0, 0, 2⟩,
  ⟨44500, 33, 126, 24, 11, 5, 0, 0, 0, 2⟩,
  ⟨45200, 35, 140, 24, 11, 5, 0, 0, 0, 1⟩,
  ⟨45700, 87, 360, 57, 26, 12, 0, 0, 0, 3⟩,
  ⟨46200, 45, 192, 28, 13, 6, 0, 0, 0, 2⟩,
  ⟨46700, 174, 810, 97, 45, 21, 0, 0, 0, 7⟩,
  ⟨47100, 54, 270, 27, 13, 6, 0, 0, 0, 1⟩,
  ⟨47500, 240, 1320, 100, 53, 24, 0, 0, 0, 0⟩,
  ⟨47800, 36, 234, 9, 7, 3, 0, 0, 0, 0⟩,
  ⟨48200, 180, 1440, 0, 31, 12, 0, 0, 0, 0⟩,
  ⟨49000, 255, 2295, 0, 37, 15, 0, 0, 0, 0⟩,
  ⟨49200, 63, 693, 0, 7, 3, 0, 0, 0, 0⟩,
  ⟨49400, 24, 444, 0, 0, 1, 0, 0, 0, 0⟩]

/-- Six times den times the right side minus left side of inequality (1). -/
def slack (r : Row) (e i j : ℤ) : ℤ :=
  6*r.c*e + 3*r.u*i*(i-1) + 6*r.v*i*j + 3*r.t*j*(j-1)
  - r.ell*i*(i-1)*(i-2) - 3*r.m*i*(i-1)*j - 3*r.n*i*j*(j-1)
  - 6*r.den*e*(2*i+j)

def poly (a b c j : ℤ) : ℤ := a + b*j + c*j*(j-1)

theorem falling_two (i : ℤ) : 0 ≤ i*(i-1) := by
  rcases le_or_gt i 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem minimum {a b c m j : ℤ} (hj : 0 ≤ j) (hc : 0 ≤ c)
    (hd : 0 ≤ b+2*c*m) (hl : m = 0 ∨ b+2*c*m ≤ 2*c) (hm : 0 ≤ poly a b c m) :
    0 ≤ poly a b c j := by
  unfold poly at *
  rcases le_total m j with he | he
  · have f := mul_nonneg hc (falling_two (j-m))
    have g := mul_nonneg hd (sub_nonneg.mpr he)
    linarith only [f,g,hm]
  · rcases hl with hm0 | hl
    · have : j = m := by omega
      rwa [this]
    · have f := mul_nonneg hc (falling_two (m-j))
      have g := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr he)
      linarith only [f,g,hm]

def B (r : Row) (e i : ℤ) := 6*r.v*i - 3*r.m*i*(i-1) - 6*r.den*e
def C (r : Row) (i : ℤ) := 3*(r.t-r.n*i)
def pivot (r : Row) (e i : ℤ) := max 0 (-(B r e i / (2*C r i)))

def ok (r : Row) (e i : ℤ) : Bool :=
  let m := pivot r e i
  let b := B r e i
  let c := C r i
  let a := slack r e i 0
  decide (0 < r.den ∧ 0 ≤ r.penalty ∧ r.penalty ≤ r.t ∧
    ((i = 4 ∧ 0 ≤ a) ∨
    (0 ≤ c ∧ 0 ≤ b+2*c*m ∧ (m = 0 ∨ b+2*c*m ≤ 2*c) ∧
      0 ≤ poly a b c m ∧ 6*(r.t-r.penalty*i) ≤ slack r e i 2)))

/-- All 230 minima, checked by kernel reduction. -/
theorem table : rows.all (fun r => [0,1].all (fun e =>
    [0,1,2,3,4].all (fun i => ok r e i))) = true := by
  decide +kernel

theorem envelope {r : Row} (hr : r ∈ rows) {e i j : ℤ} (he : e = 0 ∨ e = 1)
    (hi : 0 ≤ i) (hi' : i ≤ 4) (hj : 0 ≤ j) (h4 : i = 4 → j = 0) :
    0 < r.den ∧ 0 ≤ r.penalty ∧ r.penalty ≤ r.t ∧
    0 ≤ slack r e i j ∧ (j = 2 → 6*(r.t-r.penalty*i) ≤ slack r e i j) := by
  have he' : e ∈ ([0,1] : List ℤ) := by simp; omega
  have hi'' : i ∈ ([0,1,2,3,4] : List ℤ) := by simp; omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table r hr) e he') i hi''
  simp only [ok, decide_eq_true_eq] at h
  obtain ⟨hden,hp,ht,hmin⟩ := h
  refine ⟨hden,hp,ht,?_⟩
  rcases hmin with ⟨hfour,ha⟩ | ⟨hc,hd,hl,hm,hs⟩
  · rw [h4 hfour]
    exact ⟨ha, by intro hh; omega⟩
  · have hq := minimum hj hc hd hl hm
    refine ⟨?_,by rintro rfl; exact hs⟩
    convert hq using 1
    unfold poly slack B C
    ring

/-- Signed star adjustment in units of six times the row denominator. -/
def phi (r : Row) (i k extra : ℤ) : ℤ :=
  let b₂ := 6-6*k+3*k*(k-1)
  r.t*(b₂-k*(k-1)*(k-2)) - b₂*(r.t*extra+r.penalty*i)

theorem nonpositive {r : Row} {i k extra : ℤ}
    (hp : 0 ≤ r.penalty) (ht : r.penalty ≤ r.t) (hi : 0 ≤ i)
    (hk : 0 ≤ k) (hc : 0 ≤ extra) (hx : 0 < k ∨ 1 ≤ extra) :
    phi r i k extra ≤ 0 := by
  have ht' : 0 ≤ r.t := le_trans hp ht
  have he := mul_nonneg hp hi
  by_cases h : k = 0
  · have he' : 0 ≤ extra - 1 := by omega
    have hh := mul_nonneg ht' he'
    subst k
    dsimp only [phi]
    linarith only [hh,he]
  · have hn := mul_nonneg (show 0 ≤ k-1 by omega) (falling_two (k-2))
    have h₂ : 0 ≤ 6-6*k+3*k*(k-1) := by linarith only [falling_two (k-1)]
    have h₃ : 6-6*k+3*k*(k-1)-k*(k-1)*(k-2) ≤ 0 := by linarith only [hn]
    exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos ht' h₃)
      (mul_nonneg h₂ (add_nonneg (mul_nonneg ht' hc) he)))

/-- The two combinatorial conditions are explicit. When k=0 the extra
count equals j-2. For j=2 there can be at most one star. -/
theorem subtract_stars {α : Type*} (s : Finset α) (K extra : α → ℤ)
    {r : Row} (hr : r ∈ rows) {e i j : ℤ} (he : e = 0 ∨ e = 1)
    (hi : 0 ≤ i) (hi' : i ≤ 4) (hj : 0 ≤ j) (h4 : i = 4 → j = 0)
    (hcounts : ∀ x ∈ s, 0 ≤ K x ∧ 0 ≤ extra x ∧ (K x = 0 → j = 2+extra x))
    (hunique : j = 2 → s.card ≤ 1) :
    ∑ x ∈ s, phi r i (K x) (extra x) ≤ slack r e i j := by
  obtain ⟨_,hp,ht,hsl,h2⟩ := envelope hr he hi hi' hj h4
  by_cases hex : ∃ x ∈ s, K x = 0 ∧ extra x = 0
  · obtain ⟨x,hx,hk,hc⟩ := hex
    have h := (hcounts x hx).2.2 hk
    have heq : j = 2 := by omega
    have hs : s = {x} := by
      apply Eq.symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
      simpa using hunique heq
    rw [hs,sum_singleton,hk,hc]
    dsimp only [phi]
    linarith only [h2 heq]
  · apply le_trans _ hsl
    apply sum_nonpos
    intro x hx
    obtain ⟨hk,hc,_⟩ := hcounts x hx
    apply nonpositive hp ht hi hk hc
    have h : ¬ (K x = 0 ∧ extra x = 0) := fun heq => hex ⟨x,hx,heq⟩
    omega

end Grimm.Stars
