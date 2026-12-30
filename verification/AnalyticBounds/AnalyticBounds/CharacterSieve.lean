import AnalyticBounds.Fractions
import AnalyticBounds.Gauss
import Mathlib.Data.PNat.Basic

/-! The primitive-character form of the large sieve of §12. We work
directly on a progression a + l n and use a positive modulus type to
index the different character groups. -/
namespace PrimeBounds
open Finset ZMod DirichletCharacter
open scoped ComplexConjugate

theorem wave_cast {q : ℕ} [NeZero q] (a : ZMod q) (n : ℤ) :
    stdAddChar (a * (n : ZMod q)) = wave n ((a.val:ℝ)/q) := by
  have he : a * (n : ZMod q) = (((a.val:ℤ)*n:ℤ) : ZMod q) := by simp
  rw [he,stdAddChar_coe,wave,freq]
  push_cast
  congr 1
  ring

theorem phase_mod {q : ℕ} [NeZero q] (j : ZMod q) (l : ℕ) :
    (j * (l:ZMod q)).val = j.val*l%q := by
  rw [← val_natCast, Nat.cast_mul,natCast_zmod_val]

theorem additive_on_progression {q : ℕ} [NeZero q] (a : ℤ) (l : ℕ)
    (s : Finset ℤ) (c : ℤ → ℂ) (j : ZMod q) :
    ‖additive s c (fun n => (a:ZMod q) + (l:ZMod q)*(n:ZMod q)) j‖ =
      ‖trig s (fun n => conj (c n)) (((j.val*l%q:ℕ):ℝ)/q)‖ := by
  have he : additive s c (fun n => (a:ZMod q) + (l:ZMod q)*(n:ZMod q)) j =
      stdAddChar (j*(a:ZMod q)) * trig s (fun n => conj (c n)) (((j.val*l%q:ℕ):ℝ)/q) := by
    rw [additive,trig,Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    rw [mul_add,← mul_assoc,AddChar.map_add_eq_mul,wave_cast _ n,phase_mod]
    ring
  rw [he,norm_mul,stdAddChar_apply,Circle.norm_coe,one_mul]

local instance positive_modulus (q : ℕ+) : NeZero q.val := ⟨q.property.ne'⟩

noncomputable def residues (q : ℕ+) : Finset (ℕ × ℕ) :=
  (units q.val).image fun j => (j.val,q.val)

theorem residue_members {Q : ℕ} {q : ℕ+} (hq : q.val ≤ Q)
    {i : ℕ × ℕ} (hi : i ∈ residues q) :
    Reduced Q i.1 i.2 ∧ i.2 = q.val := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have hu : IsUnit j := (mem_filter.mp hj).2
  have hc : j.val.Coprime q.val := (isUnit_iff_coprime _ _).mp (by simpa using hu)
  exact ⟨⟨j.val_lt,hq,hc⟩,rfl⟩

theorem modulus_bound (q : ℕ+) (a : ℤ) (l : ℕ) (s : Finset ℤ) (c : ℤ → ℂ)
    (X : Finset (DirichletCharacter ℂ q.val)) (hx : ∀ χ ∈ X, IsPrimitive χ) :
    ∑ χ ∈ X, ‖∑ n ∈ s, c n * χ ((a:ZMod q.val) + (l:ZMod q.val)*(n:ZMod q.val))‖^2 ≤
      ∑ i ∈ residues q, ‖trig s (fun n => conj (c n)) (((i.1*l%i.2:ℕ):ℝ)/i.2)‖^2 := by
  refine (primitive_bound s c (fun n => (a:ZMod q.val) + (l:ZMod q.val)*(n:ZMod q.val)) X hx).trans ?_
  rw [residues,sum_image (by
    intro j _ k _ he
    exact ZMod.val_injective _ (congrArg Prod.fst he))]
  exact le_of_eq (sum_congr rfl (fun j _ =>
    congrArg (fun r : ℝ => r^2) (additive_on_progression a l s c j)))

theorem character_sieve (u : Finset ℕ+) {Q l : ℕ} (hq : 0 < Q)
    (hu : ∀ q ∈ u, q.val ≤ Q ∧ l.Coprime q.val) (a : ℤ)
    (s : Finset ℤ) (c : ℤ → ℂ) {M : ℝ} (hp : 0 < M) (hm : ∀ n ∈ s, |(n:ℝ)| ≤ M)
    (X : (q : ℕ+) → Finset (DirichletCharacter ℂ q.val))
    (hx : ∀ q ∈ u, ∀ χ ∈ X q, IsPrimitive χ) :
    ∑ q ∈ u, ∑ χ ∈ X q, ‖∑ n ∈ s, c n * χ ((a:ZMod q.val) + (l:ZMod q.val)*(n:ZMod q.val))‖^2 ≤
      ((Q:ℝ)^2 + 4*Real.pi*M) * energy s c := by
  have hd : (u : Set ℕ+).PairwiseDisjoint residues := by
    intro q hq' r hr hne
    apply disjoint_left.mpr
    intro i hi hj
    have h := (residue_members (hu q hq').1 hi).2.symm.trans
      (residue_members (hu r hr).1 hj).2
    exact hne (Subtype.ext h)
  have hh : ∀ i ∈ u.biUnion residues, Reduced Q i.1 i.2 ∧ l.Coprime i.2 := by
    intro i hi
    obtain ⟨q,hq',hi⟩ := mem_biUnion.mp hi
    obtain ⟨ha,hb⟩ := residue_members (hu q hq').1 hi
    exact ⟨ha,hb.symm ▸ (hu q hq').2⟩
  have h := progression_sieve (u.biUnion residues) hq hh s (fun n => conj (c n)) hp hm
  rw [sum_biUnion hd] at h
  have he : energy s (fun n => conj (c n)) = energy s c := by simp [energy]
  rw [he] at h
  exact (sum_le_sum fun q hq' => modulus_bound q a l s c (X q) (hx q hq')).trans h


/-- For squarefree q this says that the character is nonprincipal on
each prime component. The kernel definition also works at prime powers. -/
def activeComponents {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ h : p ∣ q, ∃ u : (ZMod q)ˣ,
    ZMod.unitsMap (Nat.div_dvd_of_dvd h) u = 1 ∧ χ.toUnitHom u ≠ 1

theorem primitive_of_active {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (h : activeComponents χ) : IsPrimitive χ := by
  obtain ⟨k,hk⟩ := conductor_dvd_level χ
  by_cases he : k = 1
  · rw [he,mul_one] at hk
    exact hk.symm
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd he
  have hq : p ∣ q := hk.symm ▸ dvd_mul_of_dvd_right hpk _
  have hd := Nat.div_dvd_of_dvd hq
  have hc : χ.conductor ∣ q/p := by
    rw [Nat.dvd_div_iff_mul_dvd hq,mul_comm]
    exact (Nat.mul_dvd_mul_left χ.conductor hpk).trans (dvd_of_eq hk.symm)
  obtain ⟨_,ψ,hψ⟩ := factorsThrough_conductor χ
  have hf : FactorsThrough χ (q/p) := by
    refine ⟨hd,changeLevel hc ψ,?_⟩
    rw [← changeLevel_trans]
    exact hψ
  obtain ⟨u,hu,hu'⟩ := h p hp hq
  exact False.elim (hu' (((factorsThrough_iff_ker_unitsMap hd).mp hf)
    (show u ∈ (ZMod.unitsMap hd).ker from hu)))

/-- Lemma 2 on the original integer support. A coefficient indexed by n
is evaluated at n itself. The proof shifts and rescales only internally. -/
theorem residue_class_sieve (u : Finset ℕ+) {Q l : ℕ} (hq : 0 < Q) (hl : 0 < l)
    (hu : ∀ q ∈ u, q.val ≤ Q ∧ l.Coprime q.val)
    (s : Finset ℤ) (c : ℤ → ℂ) {N : ℝ} (hp : 1 ≤ N) (hm : ∀ n ∈ s, |(n:ℝ)| ≤ N)
    (a : ℤ) (ha : 0 ≤ a) (ha' : a < l) (hs : ∀ n ∈ s, (l:ℤ) ∣ n-a)
    (X : (q : ℕ+) → Finset (DirichletCharacter ℂ q.val))
    (hx : ∀ q ∈ u, ∀ χ ∈ X q, activeComponents χ) :
    ∑ q ∈ u, ∑ χ ∈ X q, ‖∑ n ∈ s, c n * χ (n:ZMod q.val)‖^2 ≤
      ((Q:ℝ)^2 + 4*Real.pi*(1 + N/l)) * energy s c := by
  let v := fun n : ℤ => (n-a)/l
  let w := fun m : ℤ => a + l*m
  have hv (n : ℤ) (hn : n ∈ s) : w (v n) = n := by
    unfold v w
    rw [mul_comm,Int.ediv_mul_cancel (hs n hn)]
    omega
  have hi : Set.InjOn v (↑s) := fun n hn m hm' he =>
    (hv n hn).symm.trans ((congrArg w he).trans (hv m hm'))
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hM : ∀ m ∈ s.image v, |(m:ℝ)| ≤ 1 + N/l := by
    intro m hm'
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm'
    have hw : (a:ℝ) + (l:ℝ)*(v n:ℝ) = (n:ℝ) := by exact_mod_cast hv n hn
    have ha₀ : (0:ℝ) ≤ a := by exact_mod_cast ha
    have ha₁ : (a:ℝ) < l := by exact_mod_cast ha'
    apply le_of_mul_le_mul_right _ hl'
    have ha₂ : |(v n:ℝ)| * l = |(v n:ℝ) * l| := by rw [abs_mul,abs_of_pos hl']
    rw [add_mul,div_mul_cancel₀ _ hl'.ne',ha₂,abs_le]
    constructor <;> linarith [(abs_le.mp (hm n hn)).1,(abs_le.mp (hm n hn)).2]
  have hp' : 0 < N := by linarith
  have h := character_sieve u hq hu a (s.image v) (c ∘ w)
    (by positivity) hM X
    (fun q hq' χ hχ => primitive_of_active (hx q hq' χ hχ))
  have he : energy (s.image v) (c ∘ w) = energy s c := by
    rw [energy,sum_image hi,energy]
    exact sum_congr rfl fun n hn => by simp [hv n hn]
  rw [he] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro χ _
  rw [sum_image hi]
  congr 2
  apply sum_congr rfl
  intro n hn
  have hval : (a:ZMod q.val) + (l:ZMod q.val)*(v n:ZMod q.val) = (n:ZMod q.val) := by
    simpa [w] using congrArg (fun z : ℤ => (z:ZMod q.val)) (hv n hn)
  simp only [Function.comp_apply,hv n hn,hval]

end PrimeBounds
