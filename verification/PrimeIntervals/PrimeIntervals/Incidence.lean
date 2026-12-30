import PrimeIntervals.Geometry

/-! A finite, explicit version of the line argument in positive-gram §4.
Each point is (k,x), each line is (slope,intercept). We count length-three
paths by their endpoints and by the middle incidence. -/
namespace Grimm.Geometry
open Finset
abbrev Pair := ℤ × ℤ
def hits (p l : Pair) : Prop := p.2 = l.2+l.1*p.1
instance (p l : Pair) : Decidable (hits p l) := by unfold hits; infer_instance

def gap (p l : Pair) := l.2+l.1*p.1-p.2
def signed (n : ℤ) : Finset ℤ :=
  n.natAbs.divisors.image (fun d : ℕ => (d : ℤ)) ∪
    n.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))

theorem signed_bound (n : ℤ) : (signed n).card ≤ 2*n.natAbs.divisors.card := by
  unfold signed
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add card_image_le card_image_le

theorem signed_mem {a b n : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a*b=n) :
    a ∈ signed n := by
  have hn : n ≠ 0 := by rw [← h]; exact mul_ne_zero ha hb
  have hm := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr
    (show a ∣ n from ⟨b,h.symm⟩), Int.natAbs_ne_zero.mpr hn⟩
  rcases Int.natAbs_eq a with e | e
  · exact mem_union_left _ (mem_image.mpr ⟨_,hm,e.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,hm,e.symm⟩)

def through (p l q m : Pair) : Prop :=
  hits p m ∧ hits q m ∧ hits q l ∧ p ≠ q ∧ m ≠ l
instance (p l q m : Pair) : Decidable (through p l q m) := by
  unfold through
  infer_instance

theorem factors {p l q m : Pair} (h : through p l q m) :
    m.1 ≠ l.1 ∧ q.1 ≠ p.1 ∧ (m.1-l.1)*(q.1-p.1) = gap p l := by
  obtain ⟨hp,hq,hl,hpq,hml⟩ := h
  unfold hits at *
  refine ⟨?_,?_,path_factorization hp (hq.symm.trans hl)⟩
  · intro he
    rw [he] at hq
    exact hml (Prod.ext he (add_right_cancel (hq.symm.trans hl)))
  · intro he
    rw [he] at hq
    exact hpq (Prod.ext he.symm (hp.trans hq.symm))

theorem path_count (P L : Finset Pair) (p l : Pair) :
    ((P ×ˢ L).filter (fun z => through p l z.1 z.2)).card ≤
      2*(gap p l).natAbs.divisors.card := by
  apply le_trans _ (signed_bound _)
  apply card_le_card_of_injOn (fun z => z.2.1-l.1)
  · intro z hz
    obtain ⟨hv,hk,he⟩ := factors (mem_filter.mp hz).2
    exact signed_mem (sub_ne_zero.mpr hv) (sub_ne_zero.mpr hk) he
  · intro z hz z' hz' he
    have h := (mem_filter.mp hz).2
    have h' := (mem_filter.mp hz').2
    have hv := (factors h).1
    obtain ⟨hp,hq,hl,_,_⟩ := h
    obtain ⟨hp',hq',hl',_,_⟩ := h'
    unfold hits at *
    obtain ⟨hs,ht,hk⟩ := path_unique hp (hq.symm.trans hl) hp' (hq'.symm.trans hl') hv he
    apply Prod.ext _ (Prod.ext hs ht)
    apply Prod.ext hk
    rw [hl,hl',hk]

def degree (L : Finset Pair) (p : Pair) := (L.filter (hits p)).card
def width (P : Finset Pair) (l : Pair) := (P.filter fun p => hits p l).card

theorem incidence_sum (P L : Finset Pair) :
    ∑ p ∈ P, degree L p = ∑ l ∈ L, width P l := by
  simp only [degree,width,card_filter]
  exact sum_comm

theorem endpoints {P L : Finset Pair} {q m : Pair}
    (hq : q ∈ P) (hm : m ∈ L) (hh : hits q m) :
    ((P ×ˢ L).filter (fun z => through z.1 z.2 q m)).card =
    (width P m-1)*(degree L q-1) := by
  have e : ((P ×ˢ L).filter (fun z => through z.1 z.2 q m)) =
      ((P.filter fun x => hits x m).erase q) ×ˢ ((L.filter (hits q)).erase m) := by
    ext z
    simp only [through,mem_filter,mem_product,mem_erase,hh,ne_eq]
    constructor
    · rintro ⟨⟨hp,hl⟩,ha,_,hb,hc,hd⟩
      exact ⟨⟨hc,hp,ha⟩,Ne.symm hd,hl,hb⟩
    · rintro ⟨⟨hc,hp,ha⟩,hd,hl,hb⟩
      exact ⟨⟨hp,hl⟩,ha,trivial,hb,hc,Ne.symm hd⟩
  rw [e,card_product,card_erase_of_mem (mem_filter.mpr ⟨hq,hh⟩),
    card_erase_of_mem (mem_filter.mpr ⟨hm,hh⟩)]
  rfl

theorem paths_lower {P L : Finset Pair} {m : ℕ} (hm : ∀ l ∈ L, m ≤ width P l) :
    (m-1)*(∑ q ∈ P, degree L q * (degree L q-1)) ≤
      ∑ z ∈ P ×ˢ L, ((P ×ˢ L).filter (fun t => through z.1 z.2 t.1 t.2)).card := by
  simp only [card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  rw [sum_product, mul_sum]
  apply sum_le_sum
  intro q hq
  calc
    _ = ∑ _l ∈ L.filter (hits q), (m-1)*(degree L q-1) := by
      rw [sum_const,smul_eq_mul]
      unfold degree
      ring
    _ ≤ ∑ l ∈ L.filter (hits q), ((P ×ˢ L).filter (fun z => through z.1 z.2 q l)).card := by
      apply sum_le_sum
      intro l hl
      obtain ⟨hl,hh⟩ := mem_filter.mp hl
      rw [endpoints hq hl hh]
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hm _ hl) _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)

theorem path_bound {P L : Finset Pair} {m T : ℕ} (hm : ∀ l ∈ L, m ≤ width P l)
    (ht : ∀ p ∈ P, ∀ l ∈ L, (gap p l).natAbs.divisors.card ≤ T) :
    (m-1)*(∑ q ∈ P, degree L q * (degree L q-1)) ≤ P.card*L.card*(2*T) := by
  refine (paths_lower hm).trans ?_
  rw [← card_product, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro z hz
  obtain ⟨hp,hl⟩ := mem_product.mp hz
  exact (path_count P L z.1 z.2).trans (Nat.mul_le_mul_left 2 (ht _ hp _ hl))

theorem cs_degrees {α : Type*} (s : Finset α) (d : α → ℕ) :
    (∑ x ∈ s, d x)^2 ≤ s.card*((∑ x ∈ s, d x) + ∑ x ∈ s, d x*(d x-1)) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℕ)) d
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at h
  rw [← sum_add_distrib]
  apply h.trans
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro x _
  by_cases h0 : d x = 0
  · simp [h0]
  · have he : d x = (d x-1)+1 := by omega
    generalize d x = z at *
    set t := z-1
    rw [he]
    exact le_of_eq (by ring)

theorem cubic {U V m T A B : ℕ} (hm : 2 ≤ m) (hi : U*m ≤ A)
    (hc : A^2 ≤ V*(A+B)) (hb : (m-1)*B ≤ V*U*(2*T)) :
    U*m ≤ 2*V ∨ U*m^3 ≤ 8*T*V^2 := by
  by_cases hl : U*m ≤ 2*V
  · exact Or.inl hl
  right
  have hu : 0 < U := Nat.pos_of_mul_pos_right (by omega : 0 < U*m)
  have h1 : 2*V*A ≤ A*A := Nat.mul_le_mul_right _ (by omega)
  have h2 : A^2 ≤ 2*V*B := by linarith only [h1,hc]
  have h3 : (U*m)^2 ≤ A^2 := Nat.pow_le_pow_left hi 2
  have h4 : m ≤ 2*(m-1) := by omega
  apply Nat.le_of_mul_le_mul_left _ hu
  calc
    U*(U*m^3) = (U*m)^2*m := by ring
    _ ≤ (2*V*B)*(2*(m-1)) := Nat.mul_le_mul (h3.trans h2) h4
    _ = (4*V)*((m-1)*B) := by ring
    _ ≤ (4*V)*(V*U*(2*T)) := Nat.mul_le_mul_left _ hb
    _ = U*(8*T*V^2) := by ring

/-- Rich integer lines. This argument requires no minimum degree on the
point side and gives explicit constants, including the signed divisor loss. -/
theorem rich_lines {P L : Finset Pair} {m T : ℕ} (hm : 2 ≤ m)
    (hs : ∀ l ∈ L, m ≤ width P l)
    (ht : ∀ p ∈ P, ∀ l ∈ L, (gap p l).natAbs.divisors.card ≤ T) :
    L.card*m ≤ 2*P.card ∨ L.card*m^3 ≤ 8*T*P.card^2 := by
  apply cubic hm _ (cs_degrees P (degree L)) (path_bound hs ht)
  rw [incidence_sum]
  simpa using (sum_le_sum hs : (∑ _l ∈ L, m) ≤ ∑ l ∈ L, width P l)

end Grimm.Geometry
