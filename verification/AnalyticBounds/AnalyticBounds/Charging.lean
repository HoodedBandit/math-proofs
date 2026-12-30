import AnalyticBounds.Records

/-! Charge either orientation n = d · (zP) · k of a nonsmooth
factorization. This step precedes all estimates of the signed sums. -/
namespace SmoothCounting
open Finset Filter Real Grimm.Smooth Grimm.Stars

def Listed (x : ℝ) (n d : ℕ) : Prop :=
  d ∈ primeList x n ∨ d ∈ compositeList x n

theorem listed_range {x : ℝ} {n d : ℕ} (h : Listed x n d) :
    d ∣ n ∧ (d:ℝ) ≤ x^(0.148827:ℝ) := by
  rcases h with h|h
  · exact ⟨Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  · exact ⟨Nat.dvd_of_mem_divisors (mem_filter.mp h).1,(mem_filter.mp h).2.2.2.1⟩

theorem orientation {x : ℝ} (hx : 1 < x) {n d m k P : ℕ} (hd : Listed x n d)
    (he : n = d*m*k) (hp : P.Prime) (hpn : P ∣ n) (hl : cutoff x < P) :
    (∃ z : ℕ, m = z*P) ∨ (∃ z : ℕ, k = z*P) := by
  have hh : ¬ P ∣ d := by
    intro hd'
    have hpos : 0 < d := by
      rcases hd with h|h
      · exact (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos
      · exact Nat.pos_of_dvd_of_pos (listed_range (Or.inr h)).1
          (Nat.pos_of_ne_zero (Nat.mem_divisors.mp (mem_filter.mp h).1).2)
    have hle : (P:ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hpos hd'
    exact not_le.mpr hl ((hle.trans (listed_range hd).2).trans
      (rpow_le_rpow_of_exponent_le hx.le (by norm_num)))
  rw [he] at hpn
  rcases hp.dvd_mul.mp hpn with hm|hk
  · obtain ⟨z,hz⟩ := (hp.dvd_mul.mp hm).resolve_left hh
    exact Or.inl ⟨z,hz.trans (mul_comm _ _)⟩
  · obtain ⟨z,hz⟩ := hk
    exact Or.inr ⟨z,hz.trans (mul_comm _ _)⟩

theorem charged_range {x : ℝ} (hx : 1 < x) {n d z P k : ℕ} (hn : x < n)
    (hd : (d:ℝ) ≤ x^(0.148827:ℝ)) (he : n = d*(z*P)*k)
    (hm : ((z*P:ℕ):ℝ) ≤ x^(0.449082:ℝ)) (hk : (k:ℝ) ≤ x^(0.449082:ℝ))
    (hl : cutoff x < P) :
    z ∣ n ∧ (z:ℝ) ≤ x^(0.049603:ℝ) ∧ d ∣ n/z ∧ indicator x z P = 1 := by
  have hx0 := zero_lt_one.trans hx
  have hh : n = z*(d*P*k) := by rw [he]; ring
  have hn' : 0 < n := by exact_mod_cast hx0.trans hn
  have hz : 0 < z := by
    by_contra! hz
    rw [hh,Nat.eq_zero_of_le_zero hz,zero_mul] at hn'
    omega
  have h1 : (z:ℝ) ≤ x^(0.049603:ℝ) := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hx0 (0.399479:ℝ))
    rw [← rpow_add hx0,show (0.049603:ℝ)+0.399479 = 0.449082 by norm_num]
    rw [Nat.cast_mul] at hm
    exact (mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg z)).trans hm
  have h2 : x^(0.402091:ℝ) ≤ ((z*P:ℕ):ℝ) := by
    by_contra! h
    apply not_le.mpr hn
    rw [he,Nat.cast_mul,Nat.cast_mul]
    refine (mul_le_mul (mul_le_mul hd h.le (by positivity) (by positivity))
      hk (by positivity) (by positivity)).trans ?_
    rw [← rpow_add hx0,← rpow_add hx0]
    norm_num
  refine ⟨⟨_,hh⟩,h1,?_,if_pos ⟨h2,hm⟩⟩
  rw [hh,Nat.mul_div_cancel_left _ hz]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- Distinct choices in one orientation with n,z,P fixed. Once d is
fixed, the remaining factor is forced. -/
noncomputable def fiber (x : ℝ) (n z P : ℕ) (s : Finset ℕ) : Finset ℕ := by
  classical
  exact s.filter fun d => ∃ k : ℕ, n = d*(z*P)*k ∧
    ((z*P:ℕ):ℝ) ≤ x^(0.449082:ℝ) ∧ (k:ℝ) ≤ x^(0.449082:ℝ)

theorem fixed_cofactor {n d z P k l : ℕ} (hn : 0 < n)
    (h : n = d*(z*P)*k) (h' : n = d*(z*P)*l) : k = l :=
  Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos ⟨k,h⟩ hn) (h.symm.trans h')


theorem fiber_bound {x : ℝ} (hx : 1 < x) {n z P : ℕ} (hn : x < n)
    (hl : cutoff x < P) {s : Finset ℕ} (hs : ∀ d ∈ s, Listed x n d)
    {t : Finset ℕ} (ht : ∀ d ∈ s, d ∣ n/z → d ∈ t) :
    ((fiber x n z P s).card : ℤ) ≤ indicator x z P * (t.card : ℤ) := by
  classical
  have ha (d : ℕ) (hd : d ∈ fiber x n z P s) : d ∈ t ∧ indicator x z P = 1 := by
    obtain ⟨h,k,he,hm,hk⟩ := mem_filter.mp hd
    have hu := charged_range hx hn (listed_range (hs d h)).2 he hm hk hl
    exact ⟨ht d h hu.2.2.1,hu.2.2.2⟩
  by_cases he : (fiber x n z P s).Nonempty
  · obtain ⟨d,hd⟩ := he
    rw [(ha d hd).2,one_mul]
    exact_mod_cast card_le_card (show fiber x n z P s ⊆ t from fun d h => (ha d h).1)
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Int.natCast_zero]
    unfold indicator
    split <;> simp

noncomputable def orientedCost (x : ℝ) (n z P : ℕ) : ℤ :=
  2 * ((fiber x n z P (primeList x n)).card : ℤ) +
    ((fiber x n z P (compositeList x n)).card : ℤ)

theorem charge_bound {x : ℝ} (hx : 1 < x) {n z P : ℕ} (hn : x < n)
    (hz : z ∣ n) (hl : cutoff x < P) (r : Row) (retained : ℕ → Prop) :
    orientedCost x n z P ≤ charge (divisorRecord x n z P r retained) := by
  have hn' : 0 < n := by exact_mod_cast (zero_lt_one.trans hx).trans hn
  have hu := (Nat.div_pos (Nat.le_of_dvd hn' hz) (Nat.pos_of_dvd_of_pos hz hn')).ne'
  have h1 : ∀ d ∈ primeList x n, d ∣ n/z → d ∈ primeList x (n/z) := by
    intro d hd hd'
    obtain ⟨hp,hr⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,hd',hu⟩,hr⟩
  have h2 : ∀ d ∈ compositeList x n, d ∣ n/z → d ∈ compositeList x (n/z) :=
    fun d hd hd' => mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd',hu⟩,(mem_filter.mp hd).2⟩
  have h₁ := fiber_bound hx hn hl (fun _ h => Or.inl h) h1
  have h₂ := fiber_bound hx hn hl (fun _ h => Or.inr h) h2
  simp only [orientedCost,charge,divisorRecord]
  linarith only [h₁,h₂]

theorem oriented_upper :
    ∀ᶠ x : ℝ in atTop, ∀ n ∈ block x (H x), ∀ z : ℕ, z ∣ n →
    (z:ℝ) ≤ x^(0.049603:ℝ) → ∀ P : ℕ, P.Prime → P ∣ n → cutoff x < P →
    ∀ r ∈ rows, ∀ retained : ℕ → Prop,
    (orientedCost x n z P : ℝ) ≤ upper (divisorRecord x n z P r retained) := by
  filter_upwards [actual_admissible,eventually_gt_atTop (1:ℝ)] with x ha hx
  intro n hn z hz hsz P hp hpn hl r hr retained
  have hx0 := zero_lt_one.trans hx
  have hnx := ((in_block hx0.le (rpow_pos_of_pos hx0 _).le n).mp hn).1
  exact (Int.cast_le.mpr (charge_bound hx hnx hz hl r retained)).trans
    (pointwise (ha n hn z hz hsz P hp hpn hl r hr retained))

end SmoothCounting
