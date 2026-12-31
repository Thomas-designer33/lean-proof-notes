/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Omar E. Pol, OEIS A280940 and A384225, conjecture 1.
  Layers are counted in the full reflected width row A262045.
  We use the Munn--Hoft divisor formula A249223 for its left half.
-/
module
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Layers
open Finset

variable {n r a b d e i j k x y : ℕ}

/-- r is the largest triangular index of n. -/
structure Shape (n r : ℕ) : Prop where
  pos : 0<n
  lo : r*(r+1)≤2*n
  hi : 2*n<(r+1)*(r+2)

theorem exists_shape (pos : 0<n) : ∃ r, Shape n r := by
  have ex : ∃ r, 2*n<(r+1)*(r+2) := ⟨n,by nlinarith⟩
  refine ⟨Nat.find ex,pos,?_,Nat.find_spec ex⟩
  cases e : Nat.find ex with
  | zero => simp
  | succ r =>
    have h := Nat.find_min ex (show r<Nat.find ex by omega)
    exact le_of_not_gt h

/-- Number of divisors in the half-open interval (k/2,k]. -/
def half (n k : ℕ) := (n.divisors.filter fun d => d≤k ∧ k<2*d).card

/-- The actual width row, extended by zero on either side. -/
def width (n r k : ℕ) := half n (if k≤r then k else 2*r+1-k)

/-- A part comprises exactly the consecutive positive widths in [i,j). -/
structure Part (n r i j : ℕ) : Prop where
  pos : 0<i
  lt : i<j
  start : width n r (i-1)=0
  stop : width n r j=0
  inside : ∀ k, i≤k → k<j → 0<width n r k

/-- Layer h, numbered from zero, starts a new subpart in column k
    when the preceding column has no such layer and the present one does. -/
def starts (n r i j : ℕ) :=
  (Ico i j).sigma fun k => Ico (width n r (k-1)) (width n r k)

/-- Maximal two-dense block with endpoints a and b, both included.
    The next divisor after each d before b must be at most 2d. -/
structure Block (n a b : ℕ) : Prop where
  first : a ∈ n.divisors
  last : b ∈ n.divisors
  le : a≤b
  left : ∀ d ∈ n.divisors, d<a → 2*d<a
  right : ∀ d ∈ n.divisors, b<d → 2*b<d
  chain : ∀ d ∈ n.divisors, a≤d → d<b →
    ∃ e ∈ n.divisors, d<e ∧ e≤b ∧ e≤2*d

def odds (n a b : ℕ) := n.divisors.filter fun d => a≤d ∧ d≤b ∧ d%2=1

/-- Place every divisor of 2n on the folded row. -/
def cut (n r x : ℕ) := if x≤r then x else 2*r+2-2*n/x

theorem base (h : d ∈ n.divisors) : d ∣ 2*n :=
  dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors h) _

theorem twice (h : d ∈ n.divisors) : 2*d ∣ 2*n :=
  Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors h)

theorem mate (h : d ∈ n.divisors) : n/d ∈ n.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors h),
    (Nat.mem_divisors.mp h).2⟩

theorem Shape.large (s : Shape n r) (hx : r<x) : 2*n/x≤r+1 := by
  by_contra! gt
  have m := (Nat.le_div_iff_mul_le (show 0<x by omega)).mp (show r+2≤2*n/x from gt)
  have t := Nat.mul_le_mul_left (r+2) (show r+1≤x from hx)
  rw [Nat.mul_comm (r+2)] at t
  exact (not_lt_of_ge (t.trans m)) s.hi

theorem Shape.side (s : Shape n r) (_hx : x ∣ 2*n) (hk : k≤r) :
    cut n r x≤k ↔ x≤k := by
  unfold cut
  split
  · rfl
  · next h => have := s.large (lt_of_not_ge h); omega

theorem Shape.strict (s : Shape n r) (hx : x ∣ 2*n) (hy : y ∣ 2*n) (lt : x<y) :
    cut n r x<cut n r y := by
  unfold cut
  by_cases small : y≤r
  · rw [ite_eq_left small,ite_eq_left (lt.le.trans small)]
    exact lt
  rw [ite_eq_right small]
  have := s.large (lt_of_not_ge small)
  split
  · omega
  · next h =>
    have lo := s.large (lt_of_not_ge h)
    have opp := (Nat.div_lt_div_left (show 2*n≠0 by have := s.pos; omega) hy hx).mpr lt
    omega

theorem Shape.le (s : Shape n r) (hx : x ∣ 2*n) (hy : y ∣ 2*n) :
    cut n r x≤cut n r y ↔ x≤y := by
  constructor
  · exact fun h => le_of_not_gt fun e => (s.strict hy hx e).not_ge h
  · intro h
    rcases h.eq_or_lt with rfl|lt
    · exact le_rfl
    · exact (s.strict hx hy lt).le

theorem Shape.lt (s : Shape n r) (hx : x ∣ 2*n) (hy : y ∣ 2*n) :
    cut n r x<cut n r y ↔ x<y := by
  rw [← not_le,s.le hy hx,not_le]

theorem Shape.inj (s : Shape n r) (hx : x ∣ 2*n) (hy : y ∣ 2*n)
    (eq : cut n r x=cut n r y) : x=y :=
  le_antisymm ((s.le hx hy).mp eq.le) ((s.le hy hx).mp eq.ge)

theorem Shape.positive (s : Shape n r) (hx : x ∣ 2*n) : 0<cut n r x := by
  have p := Nat.pos_of_dvd_of_pos hx (show 0<2*n by have := s.pos; omega)
  exact lt_of_not_ge (fun h => p.not_ge ((s.side hx (Nat.zero_le r)).mp h))

theorem Shape.flip (s : Shape n r) (h : x*y=2*n) :
    cut n r x+cut n r y=2*r+2 := by
  have pos := s.pos
  have px : 0<x := Nat.pos_of_dvd_of_pos ⟨y,h.symm⟩ (show 0<2*n by omega)
  have py : 0<y := Nat.pos_of_dvd_of_pos ⟨x,by rw [Nat.mul_comm y,h]⟩ (show 0<2*n by omega)
  have xx : 2*n/y=x := by rw [← h,Nat.mul_div_cancel _ py]
  have yy : 2*n/x=y := by rw [← h,Nat.mul_div_cancel_left _ px]
  unfold cut
  rw [xx,yy]
  split_ifs with u v v
  · have := Nat.mul_le_mul u v
    have := s.lo
    nlinarith
  · omega
  · omega
  · have := s.large (lt_of_not_ge u)
    have := s.large (lt_of_not_ge v)
    omega

def active (n r k : ℕ) :=
  n.divisors.filter fun d => cut n r d≤k ∧ k<cut n r (2*d)

theorem active_iff : d ∈ active n r k ↔
    d ∈ n.divisors ∧ cut n r d≤k ∧ k<cut n r (2*d) := mem_filter

theorem Shape.reflect (s : Shape n r) (hd : d ∈ n.divisors) (hk : k≤2*r+1) :
    d ∈ active n r k ↔ n/d ∈ active n r (2*r+1-k) := by
  have e := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have l := s.flip (show d*(2*(n/d))=2*n by rw [← Nat.mul_assoc,Nat.mul_comm d 2,Nat.mul_assoc,e])
  have u := s.flip (show 2*d*(n/d)=2*n by rw [Nat.mul_assoc,e])
  rw [active_iff,active_iff,and_iff_right hd,and_iff_right (mate hd)]
  omega

theorem Shape.half (s : Shape n r) (hk : k≤r) :
    (active n r k).card=Layers.half n k := by
  apply congrArg Finset.card
  ext d
  rw [active_iff,mem_filter]
  exact and_congr_right fun hd => and_congr (s.side (base hd) hk)
    (by rw [← not_le,s.side (twice hd) hk,not_le])

theorem Shape.row (s : Shape n r) (k : ℕ) : width n r k=(active n r k).card := by
  have nz : n≠0 := s.pos.ne'
  unfold width
  split
  · next h => exact (s.half h).symm
  · next h =>
    rw [← s.half (by omega : 2*r+1-k≤r)]
    by_cases hk : k≤2*r+1
    · symm
      refine card_bij' (fun d _ => n/d) (fun d _ => n/d)
        (fun d hd => (s.reflect (active_iff.mp hd).1 hk).mp hd) ?_ ?_ ?_
      · intro d hd
        have hit := (s.reflect (active_iff.mp hd).1
          (show 2*r+1-k≤2*r+1 by omega)).mp hd
        rwa [Nat.sub_sub_self hk] at hit
      · exact fun _ hd => Nat.div_div_self (Nat.dvd_of_mem_divisors (active_iff.mp hd).1) nz
      · exact fun _ hd => Nat.div_div_self (Nat.dvd_of_mem_divisors (active_iff.mp hd).1) nz
    · apply congrArg Finset.card
      ext d
      rw [active_iff,active_iff]
      refine and_congr_right fun hd => iff_of_false (fun e => ?_) (fun e => ?_)
      · have := s.positive (base hd)
        omega
      · have eq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        have := s.flip (show 2*d*(n/d)=2*n by rw [Nat.mul_assoc,eq])
        omega

theorem Shape.cover (s : Shape n r) :
    0<width n r k ↔ ∃ d ∈ n.divisors, cut n r d≤k ∧ k<cut n r (2*d) := by
  rw [s.row,card_pos]
  exact ⟨fun ⟨d,h⟩ => ⟨d,active_iff.mp h⟩,fun ⟨d,h⟩ => ⟨d,active_iff.mpr h⟩⟩

theorem Shape.span (s : Shape n r) (hd : d ∈ n.divisors) :
    cut n r d<cut n r (2*d) :=
  s.strict (base hd) (twice hd) (by have := Nat.pos_of_mem_divisors hd; omega)

/-- Union of touching intervals in one block, using descent on the
    remaining distance to the last divisor. -/
theorem Shape.fill (s : Shape n r) (B : Block n a b) {d : ℕ}
    (hd : d ∈ n.divisors) (ad : a≤d) (db : d≤b)
    (left : cut n r d≤k) (right : k<cut n r (2*b)) : 0<width n r k := by
  by_cases inside : k<cut n r (2*d)
  · exact s.cover.mpr ⟨d,hd,left,inside⟩
  have lt : d<b := lt_of_le_of_ne db (by rintro rfl; contradiction)
  obtain ⟨e,he,de,eb,ed⟩ := B.chain d hd ad lt
  have step := (s.le (base he) (twice hd)).mpr ed
  exact s.fill B he (by omega) eb (by omega) right
termination_by b-d
decreasing_by omega

theorem Shape.part (s : Shape n r) (B : Block n a b) :
    Part n r (cut n r a) (cut n r (2*b)) := by
  have left := s.positive (base B.first)
  have lt := s.strict (base B.first) (twice B.last)
    (show a<2*b by have := Nat.pos_of_mem_divisors B.first; have := B.le; omega)
  refine ⟨left,lt,?_,?_,fun _ => s.fill B B.first le_rfl B.le⟩
  · by_contra! ne
    obtain ⟨d,hd,l,u⟩ := s.cover.mp (Nat.pos_of_ne_zero ne)
    have small := (s.lt (base hd) (base B.first)).mp (by omega)
    have := s.strict (twice hd) (base B.first) (B.left d hd small)
    omega
  · by_contra! ne
    obtain ⟨d,hd,l,u⟩ := s.cover.mp (Nat.pos_of_ne_zero ne)
    have big := (s.lt (twice B.last) (twice hd)).mp u
    exact (s.strict (twice B.last) (base hd) (B.right d hd (by omega))).not_ge l

theorem Shape.block (s : Shape n r) (P : Part n r i j) :
    ∃ a b, Block n a b ∧ cut n r a=i ∧ cut n r (2*b)=j := by
  have pos := P.pos
  obtain ⟨a,ha,ai,ia⟩ := s.cover.mp (P.inside i le_rfl P.lt)
  obtain ⟨b,hb,bj,jb⟩ := s.cover.mp (P.inside (j-1) (by have := P.lt; omega) (by have := P.lt; omega))
  have l : cut n r a=i := by
    by_contra n
    exact ((s.cover (k:=i-1)).mpr ⟨a,ha,by omega,by omega⟩).ne' P.start
  have u : cut n r (2*b)=j := by
    by_contra n
    exact ((s.cover (k:=j)).mpr ⟨b,hb,by omega,by omega⟩).ne' P.stop
  have left (d : ℕ) (hd : d ∈ n.divisors) (lt : d<a) : 2*d<a := by
    have := s.strict (base hd) (base ha) lt
    apply (s.lt (twice hd) (base ha)).mp
    by_contra! ge
    exact ((s.cover (k:=i-1)).mpr ⟨d,hd,by omega,by omega⟩).ne' P.start
  have right (d : ℕ) (hd : d ∈ n.divisors) (lt : b<d) : 2*b<d := by
    have := s.strict (twice hb) (twice hd) (by omega)
    apply (s.lt (twice hb) (base hd)).mp
    by_contra! ge
    exact ((s.cover (k:=j)).mpr ⟨d,hd,by omega,by omega⟩).ne' P.stop
  have ab : a≤b := by
    by_contra! lt
    have := s.strict (twice hb) (base ha) (left _ hb lt)
    have := P.lt
    omega
  refine ⟨a,b,⟨ha,hb,ab,left,right,?_⟩,l,u⟩
  intro d hd ad db
  have h₁ := (s.le (base ha) (twice hd)).mpr (by omega)
  have h₂ := s.strict (twice hd) (twice hb) (by omega)
  obtain ⟨e,he,ed,de⟩ := s.cover.mp (P.inside (cut n r (2*d)) (by omega) (by omega))
  have := (s.lt (twice hd) (twice he)).mp de
  have := (s.le (base he) (twice hd)).mp ed
  exact ⟨e,he,by omega,le_of_not_gt (fun be => by have := right _ he be; omega),by omega⟩

/-- A transition introduces precisely the interval with left endpoint k,
    and drops precisely the interval with right endpoint k. -/
theorem Shape.incoming (s : Shape n r) (hk : 0<k) :
    d ∈ active n r k \ active n r (k-1) ↔ d ∈ n.divisors ∧ cut n r d=k := by
  rw [mem_sdiff,active_iff,active_iff]
  constructor
  · rintro ⟨⟨hd,l,u⟩,no⟩
    exact ⟨hd,by by_contra ne; exact no ⟨hd,by omega,by omega⟩⟩
  · rintro ⟨hd,e⟩
    have := s.span hd
    exact ⟨⟨hd,e.le,by omega⟩,fun h => by omega⟩

theorem Shape.outgoing (s : Shape n r) (hk : 0<k) :
    d ∈ active n r (k-1) \ active n r k ↔ d ∈ n.divisors ∧ cut n r (2*d)=k := by
  rw [mem_sdiff,active_iff,active_iff]
  constructor
  · rintro ⟨⟨hd,l,u⟩,no⟩
    exact ⟨hd,by by_contra ne; exact no ⟨hd,by omega,by omega⟩⟩
  · rintro ⟨hd,e⟩
    have := s.span hd
    exact ⟨⟨hd,by omega,by omega⟩,fun h => by omega⟩


/-- Even arrivals cancel the departure of the interval indexed by half
    the divisor. An odd arrival opens exactly one layer. -/
theorem Shape.rise (s : Shape n r) (hk : 0<k) (l : ℕ) :
    (width n r (k-1)≤l ∧ l<width n r k) ↔
    l=width n r (k-1) ∧ ∃ d ∈ n.divisors, cut n r d=k ∧ d%2=1 := by
  rw [s.row,s.row]
  let A := active n r k
  let B := active n r (k-1)
  have plus := card_sdiff_add_card_inter A B
  have minus := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at minus
  have only : (A \ B).card≤1 := by
    apply card_le_one.mpr
    intro d hd e he
    obtain ⟨hd,ld⟩ := (s.incoming hk).mp hd
    obtain ⟨he,le⟩ := (s.incoming hk).mp he
    exact s.inj (base hd) (base he) (ld.trans le.symm)
  change (B.card≤l ∧ l<A.card) ↔ l=B.card ∧ _
  constructor
  · intro h
    obtain ⟨d,hd⟩ := card_pos.mp (show 0<(A \ B).card by omega)
    obtain ⟨hd,ld⟩ := (s.incoming hk).mp hd
    refine ⟨by omega,d,hd,ld,?_⟩
    by_contra ne
    have half : 2*(d/2)=d := by omega
    have mem : d/2 ∈ n.divisors := Nat.mem_divisors.mpr
      ⟨dvd_trans ⟨2,by rw [Nat.mul_comm,half]⟩ (Nat.dvd_of_mem_divisors hd),s.pos.ne'⟩
    have out : d/2 ∈ B \ A := (s.outgoing hk).mpr ⟨mem,by rwa [half]⟩
    have := card_pos.mpr (show (B \ A).Nonempty from ⟨_,out⟩)
    omega
  · rintro ⟨rfl,d,hd,ld,odd⟩
    have pos := card_pos.mpr (show (A \ B).Nonempty from
      ⟨d,(s.incoming hk).mpr ⟨hd,ld⟩⟩)
    have no : (B \ A).card=0 := by
      by_contra! ne
      obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
      obtain ⟨he,le⟩ := (s.outgoing hk).mp he
      have := s.inj (base hd) (twice he) (ld.trans le.symm)
      omega
    omega

theorem Shape.layers (s : Shape n r) (B : Block n a b) :
    (starts n r (cut n r a) (cut n r (2*b))).card=(odds n a b).card := by
  symm
  refine card_bij (fun d _ => ⟨cut n r d,width n r (cut n r d-1)⟩) ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd,ad,db,odd⟩ := mem_filter.mp hd
    have bp := Nat.pos_of_mem_divisors B.last
    exact mem_sigma.mpr ⟨mem_Ico.mpr ⟨(s.le (base B.first) (base hd)).mpr ad,
      s.strict (base hd) (twice B.last) (by omega)⟩,
      mem_Ico.mpr ((s.rise (s.positive (base hd)) _).mpr ⟨rfl,d,hd,rfl,odd⟩)⟩
  · intro d hd e he eq
    exact s.inj (base (mem_filter.mp hd).1) (base (mem_filter.mp he).1)
      (congrArg Sigma.fst eq)
  · rintro ⟨k,l⟩ hk
    obtain ⟨bounds,step⟩ := mem_sigma.mp hk
    obtain ⟨lo,hi⟩ := mem_Ico.mp bounds
    change cut n r a≤k at lo
    change k<cut n r (2*b) at hi
    obtain ⟨rfl,d,hd,rfl,odd⟩ :=
      (s.rise ((s.positive (base B.first)).trans_le lo) l).mp (mem_Ico.mp step)
    have ad := (s.le (base B.first) (base hd)).mp lo
    have small := (s.lt (base hd) (twice B.last)).mp hi
    have db : d≤b := le_of_not_gt (fun h => (B.right _ hd h).not_ge small.le)
    exact ⟨d,mem_filter.mpr ⟨hd,ad,db,odd⟩,rfl⟩

/-- The ordered correspondence, including the count in each part.
    Left endpoints increase strictly, so the same ordinal k is used on
    both sides. Conversely every part has unique divisor endpoints. -/
theorem subparts (s : Shape n r) :
    (∀ a b, Block n a b → Part n r (cut n r a) (cut n r (2*b)) ∧
      (starts n r (cut n r a) (cut n r (2*b))).card=(odds n a b).card) ∧
    (∀ i j, Part n r i j → ∃ a b, Block n a b ∧ cut n r a=i ∧ cut n r (2*b)=j ∧
      (∀ x y, Block n x y → cut n r x=i → cut n r (2*y)=j → x=a ∧ y=b)) ∧
    (∀ a b c d, Block n a b → Block n c d → (cut n r a<cut n r c ↔ a<c)) := by
  refine ⟨fun _ _ B => ⟨s.part B,s.layers B⟩,?_,
    fun _ _ _ _ B C => s.lt (base B.first) (base C.first)⟩
  intro i j P
  obtain ⟨a,b,B,rfl,rfl⟩ := s.block P
  refine ⟨a,b,B,rfl,rfl,?_⟩
  intro x y C l u
  exact ⟨s.inj (base C.first) (base B.first) l,
    Nat.mul_left_cancel (by omega : 0<2) (s.inj (twice C.last) (twice B.last) u)⟩



/-- Recover the ruler factor, then specialize to the central block. -/
def size (n a b : ℕ) := (n.divisors.filter fun d => a≤d ∧ d≤b).card

theorem exponent {t : ℕ} (odd : d%2=1) : (2^t*d).factorization 2=t := by
  have nz : 2^t≠(0:ℕ) := by positivity
  rw [Nat.factorization_mul nz (by omega),add_apply,
    Nat.prime_two.factorization_pow,Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ d),Nat.add_zero]

theorem Block.scale (B : Block n a b) {t : ℕ} (hd : 2^t*d ∈ n.divisors) :
    (a≤2^t*d ∧ 2^t*d≤b) ↔ a≤d ∧ d≤b := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',Nat.mul_assoc] at hd ⊢
    have he : 2^t*d ∈ n.divisors := Nat.mem_divisors.mpr
      ⟨dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_of_mem_divisors hd),(Nat.mem_divisors.mp hd).2⟩
    rw [← ih he]
    constructor
    · intro m
      exact ⟨le_of_not_gt (fun e => (B.left _ he e).not_ge m.1),by omega⟩
    · intro m
      exact ⟨by omega,le_of_not_gt (fun e => by have := B.right _ hd e; omega)⟩

theorem Block.ruler (B : Block n a b) :
    size n a b=(n.factorization 2+1)*(odds n a b).card := by
  have nz := (Nat.mem_divisors.mp B.first).2
  have power : 2^(n.factorization 2) ∣ n := by
    obtain ⟨t,m,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd nz
    rw [eq,exponent (Nat.odd_iff.mp odd)]
    exact Nat.dvd_mul_right _ _
  unfold size
  rw [← card_range (n.factorization 2+1),← card_product]
  symm
  refine card_bij (fun p _ => 2^p.1*p.2) ?_ ?_ ?_
  · rintro ⟨i,d⟩ hi
    obtain ⟨hi,hd⟩ := mem_product.mp hi
    obtain ⟨hd,l,u,odd⟩ := mem_filter.mp hd
    have e := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)).pow_right i
    have le : i≤n.factorization 2 := Nat.le_of_lt_succ (mem_range.mp hi)
    have mem : 2^i*d ∈ n.divisors := Nat.mem_divisors.mpr
      ⟨e.symm.mul_dvd_of_dvd_of_dvd (dvd_trans (pow_dvd_pow _ le) power)
        (Nat.dvd_of_mem_divisors hd),nz⟩
    exact mem_filter.mpr ⟨mem,(B.scale mem).mpr ⟨l,u⟩⟩
  · rintro ⟨i,d⟩ hd ⟨j,e⟩ he eq
    have od : d%2=1 := (mem_filter.mp (mem_product.mp hd).2).2.2.2
    have oe : e%2=1 := (mem_filter.mp (mem_product.mp he).2).2.2.2
    change 2^i*d=2^j*e at eq
    have ij : i=j := by rw [← exponent (t:=i) od,eq,exponent oe]
    subst j
    exact Prod.ext rfl (Nat.mul_left_cancel (by positivity : 0<2^i) eq)
  · intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    have px := Nat.pos_of_mem_divisors hx
    obtain ⟨i,d,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd px.ne'
    have fac := (Nat.factorization_le_iff_dvd px.ne' nz).mpr (Nat.dvd_of_mem_divisors hx) 2
    rw [exponent (Nat.odd_iff.mp odd)] at fac
    have hd : d ∈ n.divisors := Nat.mem_divisors.mpr
      ⟨dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_of_mem_divisors hx),nz⟩
    obtain ⟨l,u⟩ := (B.scale hx).mp h
    exact ⟨⟨i,d⟩,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le fac),
      mem_filter.mpr ⟨hd,l,u,Nat.odd_iff.mp odd⟩⟩,rfl⟩

/-- A self-conjugate divisor block corresponds to a reflected part.
    Neither family has a central member when its length is even. -/
theorem Shape.middle (s : Shape n r) (B : Block n a b) :
    cut n r a+cut n r (2*b)=2*r+2 ↔ a*b=n := by
  constructor
  · intro eq
    have mateb := mate B.last
    have m := s.flip (show n/b*(2*b)=2*n by
      rw [← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc,
        Nat.div_mul_cancel (Nat.dvd_of_mem_divisors B.last)])
    have aeq := s.inj (base B.first) (base mateb) (by omega)
    rw [aeq,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors B.last)]
  · intro eq
    exact s.flip (by rw [← Nat.mul_assoc,Nat.mul_comm a 2,Nat.mul_assoc,eq])

def centralSize (n v : ℕ) :=
  (v=0 ∧ ¬∃ a b, Block n a b ∧ a*b=n) ∨
  ∃ a b, Block n a b ∧ a*b=n ∧ size n a b=v

def centralCount (n r c : ℕ) :=
  (c=0 ∧ ¬∃ i j, Part n r i j ∧ i+j=2*r+2) ∨
  ∃ i j, Part n r i j ∧ i+j=2*r+2 ∧ (starts n r i j).card=c

theorem central (s : Shape n r) (v : ℕ) :
    centralSize n v ↔ ∃ c, centralCount n r c ∧ v=(n.factorization 2+1)*c := by
  have exist : (∃ a b, Block n a b ∧ a*b=n) ↔ ∃ i j, Part n r i j ∧ i+j=2*r+2 := by
    constructor
    · rintro ⟨a,b,B,e⟩
      exact ⟨_,_,s.part B,(s.middle B).mpr e⟩
    · rintro ⟨i,j,P,e⟩
      obtain ⟨a,b,B,rfl,rfl⟩ := s.block P
      exact ⟨a,b,B,(s.middle B).mp e⟩
  constructor
  · rintro (⟨rfl,empty⟩|⟨a,b,B,e,rfl⟩)
    · exact ⟨0,Or.inl ⟨rfl,exist.not.mp empty⟩,by simp⟩
    · exact ⟨_,Or.inr ⟨_,_,s.part B,(s.middle B).mpr e,s.layers B⟩,B.ruler⟩
  · rintro ⟨c,⟨rfl,empty⟩|⟨i,j,P,e,rfl⟩,rfl⟩
    · exact Or.inl ⟨by simp,exist.not.mpr empty⟩
    · obtain ⟨a,b,B,rfl,rfl⟩ := s.block P
      exact Or.inr ⟨a,b,B,(s.middle B).mp e,by rw [s.layers B,B.ruler]⟩

theorem nested_start (P : Part n r i j) (Q : Part n r a b)
    (p : i+j=2*r+2) (q : a+b=2*r+2) : i≤a := by
  by_contra! lt
  have := P.lt
  exact (Q.inside (i-1) (by omega) (by omega)).ne' P.start

theorem unique_count {c d : ℕ} (h : centralCount n r c) (g : centralCount n r d) :
    c=d := by
  rcases h with ⟨rfl,h⟩|⟨i,j,P,p,rfl⟩
  · rcases g with ⟨rfl,_⟩|⟨i,j,P,p,_⟩
    · rfl
    · exact (h ⟨i,j,P,p⟩).elim
  rcases g with ⟨_,g⟩|⟨a,b,Q,q,rfl⟩
  · exact (g ⟨i,j,P,p⟩).elim
  have h := le_antisymm (nested_start P Q p q) (nested_start Q P q p)
  rw [h,show j=b by omega]

theorem middle_product (s : Shape n r) : ∃ v c, centralSize n v ∧ centralCount n r c ∧
    ∀ u w, centralSize n u → centralCount n r w → u=(n.factorization 2+1)*w := by
  have ex : ∃ c, centralCount n r c := by
    by_cases h : ∃ i j, Part n r i j ∧ i+j=2*r+2
    · obtain ⟨i,j,P,p⟩ := h
      exact ⟨_,Or.inr ⟨i,j,P,p,rfl⟩⟩
    · exact ⟨0,Or.inl ⟨rfl,h⟩⟩
  obtain ⟨c,hc⟩ := ex
  refine ⟨_,c,(central s _).mpr ⟨c,hc,rfl⟩,hc,?_⟩
  intro u w h g
  obtain ⟨d,hd,eq⟩ := (central s u).mp h
  rwa [← unique_count hd g]

#print axioms middle_product
#print axioms exists_shape
#print axioms subparts
#print axioms central
end Layers
