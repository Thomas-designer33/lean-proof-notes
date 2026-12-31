/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Hartmut F. W. Hoft, OEIS A400412, Conjecture 2.
  Two geometric progressions and the parity of a gap count.
-/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Stagger
open Finset

variable {n m t p q r i j d e u v a b k x B : ℕ}

/-- Starts of maximal runs with successive ratios at most B.
    A start is exactly a divisor with no close smaller divisor. -/
def First (m B d : ℕ) := ∀ e ∈ m.divisors, e<d → B*e<d

open Classical in
noncomputable def heads (m B : ℕ) := m.divisors.filter (First m B)

open Classical in
theorem head : d ∈ heads m B ↔ d ∈ m.divisors ∧ First m B d := mem_filter

def oddDivs (n : ℕ) := n.divisors.filter fun d => d%2=1

theorem remove_twos (odd : Odd m) (t : ℕ) : oddDivs (2^t*m)=m.divisors := by
  have nz := odd.pos
  have pos : 0<2^t*m := by positivity
  ext d
  rw [oddDivs,mem_filter,Nat.mem_divisors,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,_⟩,o⟩
    exact ⟨((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr o)).pow_right t).dvd_of_dvd_mul_left hd,
      nz.ne'⟩
  · rintro ⟨hd,_⟩
    refine ⟨⟨dvd_mul_of_dvd_right hd _,pos.ne'⟩,?_⟩
    by_contra no
    have := dvd_trans (show 2 ∣ d by omega) hd
    have := Nat.odd_iff.mp odd
    omega

theorem stretch (odd : Odd m) (t : ℕ) : heads (2^t*m) 2=heads m (2*2^t) := by
  have nz := odd.pos
  have pos : 0<2^t*m := by positivity
  ext d
  rw [head,head]
  constructor
  · rintro ⟨hd,h⟩
    have o : d%2=1 := by
      by_contra no
      have pd := Nat.pos_of_mem_divisors hd
      have half : d/2 ∈ (2^t*m).divisors := Nat.mem_divisors.mpr
        ⟨dvd_trans ⟨2,by omega⟩ (Nat.dvd_of_mem_divisors hd),pos.ne'⟩
      have := h _ half (by omega)
      omega
    refine ⟨by rw [← remove_twos odd t]; exact mem_filter.mpr ⟨hd,o⟩,?_⟩
    intro e he ed
    have lift (i : ℕ) (le : i≤t) : 2^i*e ∈ (2^t*m).divisors := Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (pow_dvd_pow _ le) (Nat.dvd_of_mem_divisors he),pos.ne'⟩
    have push (i : ℕ) (le : i≤t) : 2^i*e<d := by
      induction i with
      | zero => simpa using ed
      | succ i ih =>
        rw [pow_succ',Nat.mul_assoc]
        exact h _ (lift i (by omega)) (ih (by omega))
    rw [Nat.mul_assoc]
    exact h _ (lift t le_rfl) (push t le_rfl)
  · rintro ⟨hd,h⟩
    refine ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors hd) _,pos.ne'⟩,?_⟩
    intro x hx xd
    obtain ⟨j,e,oe,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_of_mem_divisors hx).ne'
    have div := Nat.dvd_of_mem_divisors hx
    have he : e ∈ m.divisors := Nat.mem_divisors.mpr
      ⟨((Nat.coprime_two_right.mpr oe).pow_right t).dvd_of_dvd_mul_left
        (dvd_trans (Nat.dvd_mul_left e _) div),nz.ne'⟩
    have jt : j≤t := (Nat.pow_dvd_pow_iff_le_right (by omega : 1<2)).mp
      (((Nat.coprime_two_left.mpr odd).pow_left j).dvd_of_dvd_mul_right
        (dvd_trans (Nat.dvd_mul_right _ _) div))
    have ed := lt_of_le_of_lt (Nat.le_mul_of_pos_left e (by positivity : 0<2^j)) xd
    rw [← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right e
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) jt))) (h _ he ed)

/-- The two progressions have equal length, have no common element,
    and exhaust the divisors of the odd part. -/
structure Rows (m p q r : ℕ) : Prop where
  base : 1<q
  shift : 1<r
  separate : Disjoint ((range p).image (q^·)) ((range p).image fun i => r*q^i)
  all : m.divisors=(range p).image (q^·) ∪ (range p).image (fun i => r*q^i)

theorem factor (hp : p.Prime) (S : Finset ℕ) (f : ℕ → ℕ) (h : p ∣ ∏ x ∈ S, f x) :
    ∃ x ∈ S, p ∣ f x := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty] at h
    exact (hp.not_dvd_one h).elim
  | @insert x S hx ih =>
    rw [prod_insert hx] at h
    rcases hp.dvd_mul.mp h with u|u
    · exact ⟨x,mem_insert_self _ _,u⟩
    obtain ⟨y,hy,v⟩ := ih u
    exact ⟨y,mem_insert_of_mem hy,v⟩

theorem rows (hp : p.Prime) (pos : 0<m) (cnt : m.divisors.card=2*p) :
    ∃ q r, Rows m p q r := by
  have pp := hp.pos
  have div : p ∣ ∏ q ∈ m.primeFactors, (m.factorization q+1) := by
    rw [← Nat.card_divisors pos.ne',cnt]
    exact Nat.dvd_mul_left _ _
  obtain ⟨q,hq,fac⟩ := factor hp _ _ div
  have prime := Nat.prime_of_mem_primeFactors hq
  have le := Nat.le_of_dvd (Nat.succ_pos _) fac
  obtain ⟨r,eq⟩ := dvd_trans (pow_dvd_pow q (show p-1≤m.factorization q by omega))
    (Nat.ordProj_dvd m q)
  have pr : 0<r := Nat.pos_of_dvd_of_pos ⟨q^(p-1),by rw [eq,Nat.mul_comm r]⟩ pos
  have avoid (i : ℕ) (hi : i<p) : r≠q^i := by
    intro eqr
    rw [eq,eqr,← pow_add,Nat.divisors_prime_pow prime,card_map,card_range] at cnt
    omega
  have large : 1<r := by have := avoid 0 pp; rw [pow_zero] at this; omega
  have sep : Disjoint ((range p).image (q^·)) ((range p).image fun i => r*q^i) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,e⟩ := mem_image.mp hy
    have ji := (Nat.pow_lt_pow_iff_right prime.one_lt).mp
      (show q^j<q^i by rw [← e]; simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right large (pow_pos prime.pos j))
    have f : r*q^j=q^(i-j)*q^j := by rw [e,← pow_add,Nat.sub_add_cancel ji.le]
    exact avoid (i-j) (by have := mem_range.mp hi; omega) (Nat.mul_right_cancel (pow_pos prime.pos _) f)
  refine ⟨q,r,prime.one_lt,large,sep,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,pos.ne'⟩
    rw [eq]
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by have := mem_range.mp hi; omega)) _
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      rw [Nat.mul_comm r]
      exact mul_dvd_mul (pow_dvd_pow _ (by have := mem_range.mp hi; omega)) (dvd_refl _)
  · have inj : Function.Injective (fun i : ℕ => r*q^i) :=
      fun _ _ e => Nat.pow_right_injective prime.two_le (Nat.mul_left_cancel pr e)
    rw [cnt,card_union_of_disjoint sep,card_image_of_injective _ (Nat.pow_right_injective prime.two_le),
        card_image_of_injective _ inj,card_range]
    omega

theorem Rows.mem (R : Rows m p q r) :
    x ∈ m.divisors ↔ (∃ i<p, q^i=x) ∨ (∃ j<p, r*q^j=x) := by
  simp only [R.all,mem_union,mem_image,mem_range]

open Classical in
theorem Rows.count (R : Rows m p q r) (B : ℕ) :
    (heads m B).card =
    ((range p).filter fun i => First m B (q^i)).card +
    ((range p).filter fun i => First m B (r*q^i)).card := by
  have inj : Function.Injective (fun i : ℕ => r*q^i) :=
    fun _ _ e => Nat.pow_right_injective R.base
      (Nat.mul_left_cancel (show 0<r by have := R.shift; omega) e)
  unfold heads
  rw [R.all,filter_union,card_union_of_disjoint
    (R.separate.mono (filter_subset _ _) (filter_subset _ _)),filter_image,filter_image,
    card_image_of_injective _ (Nat.pow_right_injective R.base),card_image_of_injective _ inj]

open Classical in
theorem Rows.short (R : Rows m p q r) (close : q≤B) : (heads m B).card≤2 := by
  have one (c : ℕ) (hc : 0<c) (mem : ∀ i<p, c*q^i ∈ m.divisors) :
      ((range p).filter fun i => First m B (c*q^i)).card≤1 := by
    apply le_trans (card_le_card (t:={0}) _) (by rw [card_singleton])
    intro i hi
    rw [mem_singleton]
    obtain ⟨hi,first⟩ := mem_filter.mp hi
    have := mem_range.mp hi
    by_contra ne
    have carry : c*q^i=q*(c*q^(i-1)) := by
      rw [← Nat.mul_assoc,Nat.mul_comm q c,Nat.mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1≤i)]
    have lo := Nat.mul_lt_mul_of_pos_right R.base
      (show 0<c*q^(i-1) by have := R.base; positivity)
    rw [one_mul,← carry] at lo
    have small := first _ (mem _ (by omega)) lo
    rw [carry] at small
    exact (Nat.mul_le_mul_right _ close).not_gt small
  have first := one 1 (by omega) (fun i hi => R.mem.mpr (Or.inl ⟨i,hi,by rw [one_mul]⟩))
  simp only [one_mul] at first
  have second := one r (by have := R.shift; omega)
    (fun i hi => R.mem.mpr (Or.inr ⟨i,hi,rfl⟩))
  rw [R.count]
  omega

theorem space (hq : 1<q) (wide : B<q) (lt : i<j) : B*q^i<q^j := by
  have := Nat.mul_lt_mul_of_pos_right wide (show 0<q^i by positivity)
  rw [← pow_succ'] at this
  exact this.trans_le (Nat.pow_le_pow_right (by omega) lt)

theorem Rows.left_link (R : Rows m p q r) (wide : B<q)
    (hi : i<p) (miss : ¬First m B (q^i)) :
    ∃ a<p, 0<a ∧ r<q^a ∧ q^a≤B*r := by
  unfold First at miss
  push Not at miss
  obtain ⟨x,hx,lt,ge⟩ := miss
  have qr := R.base
  have rr := R.shift
  rcases R.mem.mp hx with ⟨j,_,rfl⟩|⟨j,_,rfl⟩
  · exact ((space qr wide ((Nat.pow_lt_pow_iff_right qr).mp lt)).not_ge ge).elim
  have ji := (Nat.pow_lt_pow_iff_right qr).mp
    ((Nat.le_mul_of_pos_left _ (by omega : 0<r)).trans_lt lt)
  have pos : 0<q^j := by positivity
  have e : q^i=q^(i-j)*q^j := by rw [← pow_add,Nat.sub_add_cancel ji.le]
  rw [e] at lt ge
  rw [← Nat.mul_assoc] at ge
  exact ⟨i-j,by omega,by omega,lt_of_mul_lt_mul_right lt pos.le,Nat.le_of_mul_le_mul_right ge pos⟩

theorem Rows.right_link (R : Rows m p q r) (wide : B<q)
    (miss : ¬First m B (r*q^i)) :
    ∃ b<p, q^b<r ∧ r≤B*q^b := by
  unfold First at miss
  push Not at miss
  obtain ⟨x,hx,lt,ge⟩ := miss
  have qr := R.base
  have rr := R.shift
  have pos : 0<r := by omega
  rcases R.mem.mp hx with ⟨j,hj,rfl⟩|⟨j,_,rfl⟩
  · have ij : i≤j := by
      by_contra! gt
      have := space qr wide gt
      have := Nat.le_mul_of_pos_left (q^i) pos
      omega
    have e : q^j=q^(j-i)*q^i := by rw [← pow_add,Nat.sub_add_cancel ij]
    rw [e] at lt ge
    rw [← Nat.mul_assoc] at ge
    exact ⟨j-i,by omega,lt_of_mul_lt_mul_right lt (Nat.zero_le _),
      Nat.le_of_mul_le_mul_right ge (by positivity)⟩
  · have ji := (Nat.pow_lt_pow_iff_right qr).mp (Nat.lt_of_mul_lt_mul_left lt)
    have u := Nat.mul_lt_mul_of_pos_left (space qr wide ji) pos
    rw [← Nat.mul_assoc,Nat.mul_comm r B,Nat.mul_assoc] at u
    exact (u.not_ge ge).elim


theorem offset (hq : 1<q) (wide : B<q) (large : 1<r)
    (x : r<q^a) (y : q^a≤B*r) (u : q^b<r) (v : r≤B*q^b) : a=b+1 := by
  have low := (Nat.pow_lt_pow_iff_right hq).mp (u.trans x)
  have upper : q^a<q^(b+1+1) := by
    calc
      q^a ≤ B*r := y
      _ < q*r := Nat.mul_lt_mul_of_pos_right wide (by omega)
      _ < q*q^(b+1) := Nat.mul_lt_mul_of_pos_left
        (v.trans_lt (space hq wide (Nat.lt_succ_self b))) (by omega)
      _ = _ := (pow_succ' _ _).symm
  have := (Nat.pow_lt_pow_iff_right hq).mp upper
  omega

theorem Rows.left (R : Rows m p q r) (wide : B<q)
    (low : q^b<r) (hi : r<q^(b+1)) (reach : q^(b+1)≤B*r) (ip : i<p) :
    First m B (q^i) ↔ i<b+1 := by
  have hq := R.base
  constructor
  · intro h
    by_contra! ge
    let j := i-(b+1)
    have e : q^i=q^(b+1)*q^j := by rw [← pow_add,show b+1+j=i by unfold j; omega]
    have pos : 0<q^j := by positivity
    have mem := R.mem.mpr (Or.inr ⟨j,by unfold j; omega,rfl⟩)
    rw [e] at h
    have bad := h _ mem (Nat.mul_lt_mul_of_pos_right hi pos)
    rw [← Nat.mul_assoc] at bad
    exact (Nat.mul_le_mul_right _ reach).not_gt bad
  · intro ib d hd lt
    rcases R.mem.mp hd with ⟨j,_,rfl⟩|⟨j,_,rfl⟩
    · exact space hq wide ((Nat.pow_lt_pow_iff_right hq).mp lt)
    · have := Nat.le_mul_of_pos_right r (show 0<q^j by positivity)
      have := Nat.pow_le_pow_right (show 0<q by omega) (show i≤b by omega)
      omega

theorem Rows.right (R : Rows m p q r) (wide : B<q)
    (low : q^b<r) (reach : r≤B*q^b) : First m B (r*q^i) ↔ p-b≤i := by
  have hq := R.base
  have hr := R.shift
  constructor
  · intro h
    by_contra! small
    have mem := R.mem.mpr (Or.inl ⟨b+i,by omega,rfl⟩)
    have lt : q^(b+i)<r*q^i := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right low (by positivity)
    have bad := h _ mem lt
    rw [pow_add,← Nat.mul_assoc] at bad
    exact (Nat.mul_le_mul_right _ reach).not_gt bad
  · intro ib d hd lt
    rcases R.mem.mp hd with ⟨j,jp,rfl⟩|⟨j,_,rfl⟩
    · have gap := space hq wide (show j<b+i by omega)
      rw [pow_add] at gap
      exact gap.trans (Nat.mul_lt_mul_of_pos_right low (by positivity))
    · have ji := (Nat.pow_lt_pow_iff_right hq).mp (Nat.lt_of_mul_lt_mul_left lt)
      have u := Nat.mul_lt_mul_of_pos_left (space hq wide ji) (by omega : 0<r)
      rwa [← Nat.mul_assoc,Nat.mul_comm r B,Nat.mul_assoc] at u

open Classical in
theorem missing (P : ℕ → Prop) (lt : ((range p).filter P).card<p) :
    ∃ i<p, ¬P i := by
  by_contra! all
  have e : (range p).filter P=range p := filter_true_of_mem fun _ h => all _ (mem_range.mp h)
  rw [e,card_range] at lt
  omega

open Classical in
theorem Rows.parity (R : Rows m p q r) (few : (heads m B).card<p)
    (many : 2<(heads m B).card) : Odd (heads m B).card := by
  have wide : B<q := lt_of_not_ge fun e => many.not_ge (R.short e)
  rw [R.count] at few ⊢
  obtain ⟨i,hi,mi⟩ := missing (p:=p) (fun i => First m B (q^i)) (by omega)
  obtain ⟨j,_,mj⟩ := missing (p:=p) (fun i => First m B (r*q^i)) (by omega)
  obtain ⟨a,ap,_,x,y⟩ := R.left_link wide hi mi
  obtain ⟨b,bp,u,v⟩ := R.right_link wide mj
  have e := offset R.base wide R.shift x y u v
  subst a
  have left : ((range p).filter fun i => First m B (q^i))=range (b+1) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    exact ⟨fun h => (R.left wide u x y h.1).mp h.2,fun h =>
      ⟨by omega,(R.left wide u x y (by omega)).mpr h⟩⟩
  have right : ((range p).filter fun i => First m B (r*q^i))=Ico (p-b) p := by
    ext i
    rw [mem_filter,mem_range,mem_Ico,R.right wide u v,and_comm]
  rw [left,right,card_range,Nat.card_Ico]
  exact ⟨b,by omega⟩

/-- Stronger than the claimed zero entries. Every attainable number of
    groups strictly between 2 and p has to be odd. -/
theorem odd_middle (hp : p.Prime) (pos : 0<n) (cnt : (oddDivs n).card=2*p)
    (many : 2<(heads n 2).card) (few : (heads n 2).card<p) :
    Odd (heads n 2).card := by
  obtain ⟨t,m,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  rw [remove_twos odd] at cnt
  obtain ⟨q,r,R⟩ := rows hp odd.pos cnt
  rw [stretch odd] at many few ⊢
  exact R.parity few many

def Matches (u k n : ℕ) := 0<n ∧ (oddDivs n).card=u ∧ (heads n 2).card=k

open Classical in
noncomputable def T (u k : ℕ) :=
  if h : ∃ n, Matches u k n then Nat.find h else 0

theorem zero_entries (hp : p.Prime) (even : Even k) (lo : 4≤k) (hi : k<p) :
    T (2*p) k=0 := by
  have none : ¬∃ n, Matches (2*p) k n := by
    rintro ⟨n,pos,cnt,rfl⟩
    have odd := odd_middle hp pos cnt (by omega) hi
    have := Nat.odd_iff.mp odd
    obtain ⟨v,e⟩ := even
    omega
  simp [T,none]

#print axioms odd_middle
#print axioms zero_entries
end Stagger
