import AnalyticBounds.Multiples
import Mathlib.Data.Nat.Factorization.Basic

/-! The two restrictions on the list sizes in §10, derived from integer
divisibility for the quotient U = n/z, uniformly in the interval. -/
namespace SmoothCounting
open Finset Filter Real

noncomputable def primeList (x : ℝ) (U : ℕ) :=
  U.primeFactors.filter fun p : ℕ =>
    x^(0.125700:ℝ) ≤ p ∧ (p:ℝ) ≤ x^(0.148827:ℝ)

noncomputable def compositeList (x : ℝ) (U : ℕ) :=
  U.divisors.filter fun d : ℕ =>
    (∏ p ∈ d.primeFactors, p) = d ∧
    ((d.primeFactors.card = 2 ∧ x^(0.136932:ℝ) ≤ d) ∨
     (d.primeFactors.card = 3 ∧ x^(0.145132:ℝ) ≤ d)) ∧
    (d:ℝ) ≤ x^(0.148827:ℝ) ∧
    ∀ p ∈ d.primeFactors, x^(0.012:ℝ) ≤ (p:ℝ) ∧ (p:ℝ) < x^(0.125700:ℝ)

theorem exponent_budget {x : ℝ} (hx : 1 < x) {U : ℕ} (hu : 0 < U)
    (hu' : (U:ℝ) ≤ x^(1.000001:ℝ)) (s : Finset ℕ) (hs : s ⊆ U.primeFactors)
    {d : ℕ} (hd : d ∣ U) (hc : ∀ p ∈ s, ¬p ∣ d) {t : ℝ} (ht : x^t ≤ d)
    (f : ℕ → ℝ) (hf : ∀ p ∈ s, x^(f p) ≤ p) :
    (∑ p ∈ s, f p) + t ≤ 1.000001 := by
  have hp : 0 < x := by linarith
  have hcop : (∏ p ∈ s, p).Coprime d :=
    Nat.Coprime.prod_left fun p h =>
      (Nat.prime_of_mem_primeFactors (hs h)).coprime_iff_not_dvd.mpr (hc p h)
  have hdiv : (∏ p ∈ s, p) ∣ U :=
    (prod_dvd_prod_of_subset s U.primeFactors id hs).trans (Nat.prod_primeFactors_dvd U)
  have hb : ((∏ p ∈ s, p) : ℕ) * d ≤ U :=
    Nat.le_of_dvd hu (hcop.mul_dvd_of_dvd_of_dvd hdiv hd)
  have hpow : x^(∑ p ∈ s, f p) = ∏ p ∈ s, x^(f p) := by
    exact Real.rpow_sum_of_pos hp f s
  apply le_of_not_gt
  intro he
  apply not_le.mpr (Real.rpow_lt_rpow_of_exponent_lt hx he)
  rw [Real.rpow_add hp, hpow]
  calc
    _ ≤ (∏ p ∈ s, (p:ℝ)) * (d:ℝ) := mul_le_mul
      (prod_le_prod (fun _ _ => by positivity) hf) ht (by positivity) (by positivity)
    _ ≤ (U:ℝ) := by
      rw [← Nat.cast_prod (fun p => p) s]
      exact_mod_cast hb
    _ ≤ _ := hu'

theorem joint_budget {x : ℝ} (hx : 1 < x) {U P : ℕ} (hu : 0 < U)
    (hu' : (U:ℝ) ≤ x^(1.000001:ℝ)) (hp : P.Prime) (hp' : P ∣ U)
    (hl : x^(0.399479:ℝ) < P) {d : ℕ} (hd : d ∣ U)
    (hsmall : ∀ p ∈ d.primeFactors, (p:ℝ) < x^(0.125700:ℝ))
    {t : ℝ} (ht : x^t ≤ d) :
    (primeList x U).card * (0.125700:ℝ) + 0.399479 + t ≤ 1.000001 := by
  have hn : P ∉ primeList x U := by
    intro h
    have h' := (mem_filter.mp h).2.2
    exact (not_lt_of_ge (h'.trans (rpow_le_rpow_of_exponent_le hx.le (by norm_num)))) hl
  have hP : P ∈ U.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hp',hu.ne'⟩
  have hs : insert P (primeList x U) ⊆ U.primeFactors := by
    intro p h
    exact (mem_insert.mp h).elim (fun he => he.symm ▸ hP) (fun he => (mem_filter.mp he).1)
  have hd' : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd hu).ne'
  have hc : ∀ p ∈ insert P (primeList x U), ¬p ∣ d := by
    intro p h hpd
    have hlt := hsmall p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (hs h),hpd,hd'⟩)
    rcases mem_insert.mp h with rfl|h'
    · exact (not_lt_of_ge ((rpow_le_rpow_of_exponent_le hx.le (by norm_num :
        (0.125700:ℝ) ≤ 0.399479)).trans hl.le)) hlt
    · exact (not_lt_of_ge (mem_filter.mp h').2.1) hlt
  let f := fun p : ℕ => if p = P then (0.399479:ℝ) else 0.125700
  have hf : ∀ p ∈ insert P (primeList x U), x^(f p) ≤ p := by
    intro p h
    by_cases he : p = P
    · simpa [f,he] using hl.le
    · simpa [f,he] using (mem_filter.mp ((mem_insert.mp h).resolve_left he)).2.1
  have h := exponent_budget hx hu hu' _ hs hd hc ht f hf
  rw [sum_insert hn, sum_congr (s₂ := primeList x U) (g := fun _ => (0.125700:ℝ))
    rfl (fun p hp => if_neg (by intro e; exact hn (e ▸ hp))), sum_const, nsmul_eq_mul] at h
  simp only [f,if_true] at h
  linarith


theorem list_limits {x : ℝ} (hx : 1 < x) {U P : ℕ} (hu : 0 < U)
    (hu' : (U:ℝ) ≤ x^(1.000001:ℝ)) (hp : P.Prime) (hp' : P ∣ U)
    (hl : x^(0.399479:ℝ) < P) :
    (primeList x U).card ≤ 4 ∧
    ((primeList x U).card = 4 → (compositeList x U).card = 0) := by
  have h := joint_budget hx hu hu' hp hp' hl (d:=1) (one_dvd U)
    (by simp) (t:=0) (by simp)
  constructor
  · have h' : ((primeList x U).card:ℝ) < 5 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast h')
  · intro hi
    apply card_eq_zero.mpr
    by_contra hne
    obtain ⟨d,hd⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨hdiv,_,ht,_,hsmall⟩ := mem_filter.mp hd
    have hd' : x^(0.136932:ℝ) ≤ (d:ℝ) := ht.elim (fun h => h.2)
      (fun h => (rpow_le_rpow_of_exponent_le hx.le (by norm_num : (0.136932:ℝ) ≤ 0.145132)).trans h.2)
    have h' := joint_budget hx hu hu' hp hp' hl (Nat.dvd_of_mem_divisors hdiv)
      (fun p h => (hsmall p h).2) hd'
    rw [hi] at h'
    norm_num at h'

theorem interval_list_limits :
    ∀ᶠ x : ℝ in atTop, ∀ n ∈ block x (x^(0.399480:ℝ)), ∀ z : ℕ, z ∣ n →
    (z:ℝ) ≤ x^(0.049603:ℝ) → ∀ P : ℕ, P.Prime → P ∣ n → x^(0.399479:ℝ) < P →
    (primeList x (n/z)).card ≤ 4 ∧
    ((primeList x (n/z)).card = 4 → (compositeList x (n/z)).card = 0) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.000001)).eventually (eventually_ge_atTop 2)]
    with x hx hx'
  intro n hn z hz hz' P hp hpn hl
  have hx0 : 0 < x := by linarith
  obtain ⟨hlo,hhi⟩ := (in_block hx0.le (by positivity) n).mp hn
  have hpos : 0 < n := by exact_mod_cast hx0.trans hlo
  have hpz : ¬P ∣ z := by
    intro h
    have hle : (P:ℝ) ≤ z := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hz hpos) h
    exact (not_le.mpr hl) ((hle.trans hz').trans (rpow_le_rpow_of_exponent_le hx.le (by norm_num)))
  have hpu : P ∣ n/z := by
    have h := hpn
    rw [← Nat.mul_div_cancel' hz] at h
    exact (hp.dvd_mul.mp h).resolve_left hpz
  apply list_limits hx (Nat.div_pos (Nat.le_of_dvd hpos hz) (Nat.pos_of_dvd_of_pos hz hpos)) _ hp hpu hl
  have hle : ((n/z:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n z
  have hpow : x^(0.399480:ℝ) ≤ x := by
    simpa using rpow_le_rpow_of_exponent_le hx.le (show (0.399480:ℝ) ≤ 1 by norm_num)
  have hpow' : x^(1.000001:ℝ) = x*x^(0.000001:ℝ) := by
    rw [show (1.000001:ℝ) = 1+0.000001 by norm_num, rpow_add hx0, rpow_one]
  rw [hpow']
  change 2 ≤ x^(0.000001:ℝ) at hx'
  linarith [mul_le_mul_of_nonneg_left hx' hx0.le]

end SmoothCounting
