import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical part of adjacent-endpoint §§2–3, over the reals.
The hypotheses on the analytic estimates are explicit. No sampled values of ν. -/
namespace Grimm.Endpoint
set_option maxHeartbeats 4000000

structure Parameters where
  d : ℝ  -- δ
  lam : ℝ
  a₀ : ℝ -- α
  z : ℝ
  q : ℝ
  e : ℝ
  x : ℝ
  t : ℝ -- t'
  m : ℝ -- M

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

theorem constants :
    Dst ≤ 7/2-W/4 ∧ Dst ≤ 7/5+3*W/10 ∧ Dst ≤ 1+25*W/62 ∧
    Dst ≤ 1/13+17*W/26 ∧ Dst ≤ 53*W/42-15/7 ∧ Dst ≤ 73*W/82-33/41 ∧
    W < 26/7 ∧ 2*U < 0.8 ∧ 2*(E-U) > K-0.52 ∧ bst/4 > K ∧ K > 0.52 ∧
    (2*bst+0.15-6*K)/4 > 0.317 ∧ E+0.15 > 0.317 ∧ 2*bst/10 > 0.317 ∧
    U < L ∧ L < E ∧ 2*(K+1)-L < S := by norm_num

def raw (j l : ℝ) : Prop :=
  p.m ≤ 2*a+2*j*p.t - (2*a+v)*p.x - 4*l*(F-k*p.x)

def relaxed (j l s h : ℝ) : Prop :=
  p.m ≤ 2*a+2*j*p.t - (Yst*p.x+s*(p.lam-2*p.z)-3*h*p.d/2-p.q*h) -
    4*l*(F-K*p.x+s*(K-k))

/-- Inputs of the two-pass exponent argument, from split-stride (1)–(3).
The implications specify when each family of pairs is available. -/
structure Estimates : Prop where
  hd : 0 ≤ p.d
  hl : 0 ≤ p.lam
  ha : 0 ≤ p.a₀
  hz : 0 ≤ p.z
  hq : 0 ≤ p.q
  he : 0 ≤ p.e
  hg : 0 ≤ g
  hx : 0 ≤ p.x
  hx' : p.x ≤ 1
  ht : 0 ≤ τ
  ht' : τ ≤ v
  low : Dst - (12/5)*p.e - (U-u) + (26/21)*p.d + (4/3)*p.lam +
    (4/7)*p.a₀ + (16/21)*p.z ≤ p.m
  unfilled : 0.52*p.x ≤ τ → p.m ≤ 2*a+8*p.t-16*F+8*K*p.x
  four : τ < 0.52*p.x → raw p 1 0 ∧ raw p 1 4 ∧ raw p 4 0 ∧ raw p 4 4
  five : τ < 0.317*p.x → 0.15 < v → raw p 5 0 ∧ raw p 5 3

theorem weaken (h : Estimates p) {j l s t : ℝ} (hl : 0 ≤ l)
    (hs : s ≤ p.x) (ht : p.x ≤ t) (hm : raw p j l) : relaxed p j l s t := by
  have hh : 0 ≤ p.lam-2*p.z := by linarith only [h.hg,h.ha]
  have hK : 0 ≤ K-k := by linarith only [h.hd,h.hl,h.ha,h.hz]
  have hy : Yst*p.x+s*(p.lam-2*p.z)-3*t*p.d/2-p.q*t ≤ (2*a+v)*p.x := by
    linarith only [mul_le_mul_of_nonneg_right hs hh,
      mul_le_mul_of_nonneg_right ht h.hd, mul_le_mul_of_nonneg_left ht h.hq]
  have hgap : F-K*p.x+s*(K-k) ≤ F-k*p.x := by
    linarith only [mul_le_mul_of_nonneg_right hs hK]
  unfold relaxed
  unfold raw at hm
  linarith only [hy,hm,mul_le_mul_of_nonneg_left hgap hl]

theorem first_pass (h : Estimates p) :
    τ < 0.52*p.x ∧ τ < 0.317*p.x ∧ 0.15 < v ∧ lo < p.x ∧ p.x < hi := by
  have t52 : τ < 0.52*p.x := by
    by_contra! nh
    linarith only [nh,h.hd,h.hl,h.ha,h.hz,h.hq,h.he,h.ht',h.low,h.unfilled nh]
  obtain ⟨r10,r14,r40,r44⟩ := h.four t52
  have m10 := weaken p h (by norm_num) h.hx h.hx' r10
  have m14 := weaken p h (by norm_num) h.hx h.hx' r14
  have m40 := weaken p h (by norm_num) h.hx h.hx' r40
  have m44 := weaken p h (by norm_num) h.hx h.hx' r44
  unfold relaxed at m10 m14 m40 m44
  have t317 : τ < 0.317*p.x := by
    linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,h.low,m14,m44]
  have hv : 0.15 < v := by
    linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,h.ht,h.low,m40,m44]
  obtain ⟨r50,r53⟩ := h.five t317 hv
  have m50 := weaken p h (by norm_num) h.hx h.hx' r50
  have m53 := weaken p h (by norm_num) h.hx h.hx' r53
  unfold relaxed at m50 m53
  refine ⟨t52,t317,hv,?_,?_⟩
  · linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,h.low,m53,m50]
  · linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,h.low,m10,m14,m53]

theorem refined (h : Estimates p) :
    relaxed p 1 0 lo hi ∧ relaxed p 1 4 lo hi ∧ relaxed p 4 0 lo hi ∧
    relaxed p 4 4 lo hi ∧ relaxed p 5 0 lo hi ∧ relaxed p 5 3 lo hi := by
  obtain ⟨t52,t317,hv,xl,xh⟩ := first_pass p h
  obtain ⟨r10,r14,r40,r44⟩ := h.four t52
  obtain ⟨r50,r53⟩ := h.five t317 hv
  exact ⟨weaken p h (by norm_num) xl.le xh.le r10,
    weaken p h (by norm_num) xl.le xh.le r14,
    weaken p h (by norm_num) xl.le xh.le r40,
    weaken p h (by norm_num) xl.le xh.le r44,
    weaken p h (by norm_num) xl.le xh.le r50,
    weaken p h (by norm_num) xl.le xh.le r53⟩

/-- Conditions to start the eligible path transfer and discard both
equal-prime terms. -/
theorem transfer (h : Estimates p) :
    g < 0.055 ∧ 0.194 < u-p.z ∧ g+0.22 < 3*0.095 ∧ 2*0.095 < u-p.z ∧
    2*p.e+p.z < u ∧ Q+c-a < 0.44 ∧ u+p.m+1+2*r < T₀ ∧
    b+r+Q+2*β₀-u < G ∧ b+r+2*Q+β₀+3*a/8 < G ∧
    u < L ∧ L < k ∧ 2*β₀-L < S ∧ 0 < Δ := by
  obtain ⟨m10,_,_,_,m50,m53⟩ := refined p h
  unfold relaxed at m10 m50 m53
  have hg : g < 0.055 := by
    linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,h.low,m10,m53,m50]
  have hu : 0.194 < u-p.z := by
    linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,h.low,m10,m53,m50]
  refine ⟨hg,hu,by linarith only [hg],by linarith only [hu],?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,h.low,m10,m53,m50]
  · linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m10,m53,m50]
  · linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m10,m53,m50]
  · linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m10,m53,m50]
  · linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m10,m53,m50]
  · linarith only [h.hd,h.hl,h.ha,h.hz]
  · linarith only [hu,h.hd,h.hl,h.ha,h.hz]
  · linarith only [h.hd,h.hl,h.ha]
  · linarith only [h.hd,h.hg,h.ha,h.hz]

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

def Comparisons (η : ℝ) : Prop :=
  base+η < -0.00032779 ∧ base+η+U₁ < 0 ∧ (0 ≤ base+η+U₂ → 0 < L₁) ∧
  (0 ≤ base+η+U₂ → 0 ≤ base+η+A₁ → 0 < L₃) ∧
  (0 ≤ base+η+U₀ → base+η+A₃ < 0)

theorem compare_zero (h : Estimates p) : Comparisons p ν 0 := by
  obtain ⟨m10,m14,m40,m44,m50,m53⟩ := refined p h
  unfold relaxed at m10 m14 m40 m44 m50 m53
  unfold Comparisons
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m10,m53,m50]
  · linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m10,m53,m50]
  · intro hu
    linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m10,m40,m44,hu]
  · intro hu ha
    linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m53,m50,hu,ha]
  · intro hu
    linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m14,m53,m50,hu]

theorem compare_prime (h : Estimates p) : Comparisons p ν dp := by
  obtain ⟨m10,m14,m40,m44,m50,m53⟩ := refined p h
  unfold relaxed at m10 m14 m40 m44 m50 m53
  unfold Comparisons
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m10,m53,m50]
  · linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m10,m53,m50]
  · intro hu
    linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m10,m40,m44,hu]
  · intro hu ha
    linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m53,m50,hu,ha]
  · intro hu
    linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m14,m53,m50,hu]

theorem compare_length (h : Estimates p) : Comparisons p ν dl := by
  obtain ⟨m10,m14,m40,m44,m50,m53⟩ := refined p h
  unfold relaxed at m10 m14 m40 m44 m50 m53
  unfold Comparisons
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m10,m53,m50]
  · linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m10,m53,m50]
  · intro hu
    linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m10,m40,m44,hu]
  · intro hu ha
    linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m53,m50,hu,ha]
  · intro hu
    linarith only [h.hd,h.hl,h.ha,h.hz,h.hq,h.he,m14,m53,m50,hu]

theorem comparisons (h : Estimates p) : Comparisons p ν loss := by
  rcases max_choice (0 : ℝ) (max dp dl) with hx | hx
  · rw [hx]
    exact compare_zero p ν h
  · rw [hx]
    rcases max_choice dp dl with hp | hl
    · rw [hp]
      exact compare_prime p ν h
    · rw [hl]
      exact compare_length p ν h

/-- The available estimates of split-stride §4 after subtraction of G.
The cost is allowed to depend on the band. -/
def Band (cost : ℝ) : Prop :=
  cost ≤ base+loss ∨
  (cost ≤ base+loss+U₀ ∧ cost ≤ max (base+loss+U₁) (base+loss+U₂) ∧
    (0 < L₁ → cost ≤ base+loss+A₁) ∧ (0 < L₃ → cost ≤ base+loss+A₃))

theorem band_negative (h : Estimates p) (cost : ℝ) (hc : Band p ν cost) : cost < 0 := by
  obtain ⟨hb,h1,hl1,hl3,h3⟩ := comparisons p ν h
  rcases hc with hd | ⟨ht,hy,ha,hb'⟩
  · exact hd.trans_lt (hb.trans (by norm_num))
  by_contra! hn
  have hu := le_of_not_gt fun hh => (not_lt_of_ge (hn.trans hy)) (max_lt h1 hh)
  exact (not_lt_of_ge (hn.trans (hb' (hl3 hu (hn.trans (ha (hl1 hu))))))) (h3 (hn.trans ht))

end Grimm.Endpoint
