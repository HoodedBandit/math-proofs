import OffsetBounds.Paths

/-! A finite, explicit version of the line argument for integer lines.
Each point is (k,x), each line is (slope,intercept). We count length-three
paths by their endpoints and by the middle incidence. -/
namespace OffsetBounds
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

end OffsetBounds
