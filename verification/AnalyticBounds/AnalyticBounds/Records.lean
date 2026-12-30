import AnalyticBounds.Divisors
import SmoothIntervals.Smooth
import Mathlib.Data.Nat.Pairing

/-! Actual divisor records in §§10 and 16.1. Encode an unordered pair
of distinct semiprimes by putting the smaller integer first. Its common
prime, when present, is the gcd, so the encoding needs no further index. -/
namespace SmoothCounting
open Finset Filter Grimm.Stars Grimm.Smooth

noncomputable section

def starPairs (J : Finset ℕ) (retained : ℕ → Prop) : Finset ℕ := by
  classical
  exact ((J ×ˢ J).filter fun de =>
    let (d,e) := de
    let R := Nat.gcd d e
    d < e ∧ retained R ∧ R.Prime ∧ (d/R).Prime ∧ (e/R).Prime).image
      (fun de => Nat.pair de.1 de.2)

theorem star_members {J : Finset ℕ} {retained : ℕ → Prop} {t : ℕ}
    (ht : t ∈ starPairs J retained) :
    t.unpair.1 ∈ J ∧ t.unpair.2 ∈ J ∧ t.unpair.1 < t.unpair.2 := by
  classical
  obtain ⟨⟨d,e⟩,h,rfl⟩ := mem_image.mp ht
  rw [Nat.unpair_pair]
  obtain ⟨hmem,hde⟩ := mem_filter.mp h
  exact ⟨(mem_product.mp hmem).1,(mem_product.mp hmem).2,hde.1⟩

theorem unique_star {J : Finset ℕ} (retained : ℕ → Prop) (hj : J.card = 2) :
    (starPairs J retained).card ≤ 1 := by
  have hpair (t : ℕ) (ht : t ∈ starPairs J retained) :
      ({t.unpair.1,t.unpair.2} : Finset ℕ) = J := by
    obtain ⟨ha,hb,hl⟩ := star_members ht
    apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    rw [card_pair hl.ne,hj]
  apply card_le_one.mpr
  intro t ht u hu
  obtain ⟨ha,hb,hl⟩ := star_members ht
  obtain ⟨hc,hd,hm⟩ := star_members hu
  rw [← hpair u hu] at ha hb
  simp only [mem_insert,mem_singleton] at ha hb
  have h : t.unpair = u.unpair := Prod.ext (by omega) (by omega)
  simpa using congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) h

/-- The other partners in L_r, excluding p and q. The two product
inequalities are the exponent conditions D₂-r ≤ ℓv ≤ D-r. -/
def partners (x : ℝ) (U t : ℕ) : Finset ℕ :=
  let d := t.unpair.1
  let e := t.unpair.2
  let R := Nat.gcd d e
  U.primeFactors.filter fun v =>
    v ≠ d/R ∧ v ≠ e/R ∧ x^(0.012:ℝ) ≤ v ∧
    x^(0.136932:ℝ) ≤ (R*v:ℕ) ∧ ((R*v:ℕ):ℝ) ≤ x^(0.148827:ℝ)

/-- The other choices containing no additional partner. -/
def competitors (J K : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (J \ {t.unpair.1,t.unpair.2}).filter fun d => Disjoint d.primeFactors K

theorem no_other_partner {J K : Finset ℕ} {retained : ℕ → Prop} {t : ℕ}
    (ht : t ∈ starPairs J retained) (hk : K.card = 0) :
    J.card = 2 + (competitors J K t).card := by
  obtain ⟨ha,hb,hl⟩ := star_members ht
  have hs : ({t.unpair.1,t.unpair.2} : Finset ℕ) ⊆ J :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  have he := card_sdiff_add_card_eq_card hs
  rw [card_pair hl.ne] at he
  simp [competitors,card_eq_zero.mp hk]
  omega

def indicator (x : ℝ) (z P : ℕ) : ℤ :=
  if x^(0.402091:ℝ) ≤ (z*P:ℕ) ∧ ((z*P:ℕ):ℝ) ≤ x^(0.449082:ℝ) then 1 else 0

def divisorRecord (x : ℝ) (n z P : ℕ) (r : Row) (retained : ℕ → Prop) : Record :=
  let U := n/z
  let J := compositeList x U
  ⟨r,indicator x z P,(primeList x U).card,J.card,starPairs J retained,
    fun t => (partners x U t).card,fun t => (competitors J (partners x U t) t).card⟩

theorem actual_admissible :
    ∀ᶠ x : ℝ in atTop, ∀ n ∈ block x (H x), ∀ z : ℕ, z ∣ n →
    (z:ℝ) ≤ x^(0.049603:ℝ) → ∀ P : ℕ, P.Prime → P ∣ n → cutoff x < P →
    ∀ r ∈ rows, ∀ retained : ℕ → Prop, Admissible (divisorRecord x n z P r retained) := by
  filter_upwards [interval_list_limits] with x hx
  intro n hn z hz hz' P hp hpn hl r hr retained
  obtain ⟨h₁,h₂⟩ := hx n hn z hz hz' P hp hpn hl
  simp only [Admissible,divisorRecord]
  refine ⟨hr,?_,by positivity,by exact_mod_cast h₁,by positivity,?_,?_,?_⟩
  · unfold indicator
    split <;> simp
  · intro hi
    exact_mod_cast h₂ (by exact_mod_cast hi)
  · intro t ht
    refine ⟨by positivity,by positivity,fun hk => ?_⟩
    have h : (partners x (n/z) t).card = 0 := by exact_mod_cast hk
    exact_mod_cast no_other_partner ht h
  · intro hj
    exact unique_star retained (by exact_mod_cast hj)

end
end SmoothCounting
