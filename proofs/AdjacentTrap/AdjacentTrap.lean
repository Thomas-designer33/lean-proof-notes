/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Adjacent lags. A test at one index detects all eventual periods,
  and the residue classes are given by doubling blocks.
  Hoang Xuan Thanh, Volume I, version 2.1, Chapter 2, Question 1.
  Indices start at zero, and a 0 = 1.
-/
module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Adjacent
open Finset
noncomputable section

abbrev Stream := ℕ → ℕ
variable {a b : Stream} {d i j k r s p q n m t u v x y z N P : ℕ}

def In (a : Stream) (x : ℕ) := ∃ i, a i=x
def hole (d : ℕ) (a : Stream) (j : ℕ) := a (j/2)+a (d+(j+1)/2)

theorem even_hole (d : ℕ) (a : Stream) (i : ℕ) :
    hole d a (2*i)=a i+a (i+d) := by
  rw [hole,show 2*i/2=i by omega,show d+(2*i+1)/2=i+d by omega]

theorem odd_hole (d : ℕ) (a : Stream) (i : ℕ) :
    hole d a (2*i+1)=a i+a (i+d+1) := by
  rw [hole,show (2*i+1)/2=i by omega,show d+(2*i+1+1)/2=i+d+1 by omega]

def Allowed (d : ℕ) (a : Stream) (n x : ℕ) :=
  a n < x ∧ ∀ j, d+(j+1)/2 ≤ n → hole d a j ≠ x

structure Run (d : ℕ) (a : Stream) : Prop where
  start : a 0=1
  accepts : ∀ n, Allowed d a n (a (n+1))
  least : ∀ n x, Allowed d a n x → a (n+1) ≤ x

theorem can (d : ℕ) (a : Stream) (n : ℕ) : ∃ x, Allowed d a n x := by
  let S := ∑ i ∈ range (n+1), a i
  have le (i : ℕ) (hi : i ≤ n) : a i ≤ S :=
    single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have := le n le_rfl
  refine ⟨S+S+1,by omega,?_⟩
  intro j old
  have := le _ old
  have := le (j/2) (by omega)
  unfold hole
  omega

def past (a : Stream) (n i : ℕ) := if i ≤ n then a i else 0

theorem past_ok (d : ℕ) (a : Stream) (n x : ℕ) :
    Allowed d (past a n) n x ↔ Allowed d a n x := by
  have first : past a n n=a n := by simp [past]
  have val (j : ℕ) (old : d+(j+1)/2 ≤ n) : hole d (past a n) j=hole d a j := by
    simp only [hole,past,ite_eq_left old,ite_eq_left (by omega : j/2 ≤ n)]
  rw [Allowed,Allowed,first]
  constructor <;> rintro ⟨h,g⟩ <;> refine ⟨h,fun j e => ?_⟩ <;>
    simpa only [val j e] using g j e

open Classical in
def choose (d : ℕ) (a : Stream) (n : ℕ) := Nat.find (can d a n)

def build (d : ℕ) (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | n+1 => choose d (fun i => if _hi : i ≤ n then build d i else 0) n
termination_by k

theorem infinite (d : ℕ) : Run d (build d) := by
  classical
  have eq (n : ℕ) : build d (n+1) = choose d (past (build d) n) n := by
    rw [build]
    rfl
  refine ⟨by rw [build],?_,?_⟩
  · intro n
    rw [eq,← past_ok,choose]
    exact Nat.find_spec _
  · intro n x ok
    rw [eq,choose]
    exact Nat.find_min' _ ((past_ok _ _ _ _).mpr ok)

theorem Run.inc (h : Run d a) : StrictMono a :=
  strictMono_nat_of_lt_succ fun n => (h.accepts n).1

theorem Run.low (h : Run d a) (n : ℕ) : n+1 ≤ a n := by
  induction n with
  | zero => rw [h.start]
  | succ n ih => exact Nat.succ_le_succ ih |>.trans (h.inc (Nat.lt_succ_self n))

theorem Run.unique (ha : Run d a) (hb : Run d b) : a=b := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [ha.start,hb.start]
    | succ n =>
      have same : past a n=past b n := by
        funext i
        unfold past
        split
        · exact ih i (by omega)
        · rfl
      have ok (x : ℕ) : Allowed d a n x ↔ Allowed d b n x := by
        rw [← past_ok,same,past_ok]
      exact Nat.le_antisymm (ha.least _ _ ((ok _).mpr (hb.accepts n)))
        (hb.least _ _ ((ok _).mp (ha.accepts n)))
/-- Two lists in increasing order partition the positive integers. -/
structure Merge (a b : Stream) : Prop where
  ai : StrictMono a
  bi : StrictMono b
  apos : ∀ i, 0 < a i
  bpos : ∀ i, 0 < b i
  apart : ∀ i j, a i ≠ b j
  cover : ∀ x, 0 < x → In a x ∨ In b x

theorem Merge.flip (e : Merge a b) : Merge b a :=
  ⟨e.bi,e.ai,e.bpos,e.apos,fun i j => (e.apart j i).symm,fun _ h => (e.cover _ h).symm⟩

theorem Run.hi (h : Run d a) : StrictMono (hole d a) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have lo := h.inc.monotone (show j/2 ≤ (j+1)/2 by omega)
  have hi := h.inc.monotone (show d+(j+1)/2 ≤ d+(j+1+1)/2 by omega)
  unfold hole
  rcases show j/2 < (j+1)/2 ∨ d+(j+1)/2 < d+(j+1+1)/2 by omega with l | l <;>
    have := h.inc l <;> omega

theorem Run.above (h : Run d a) (j : ℕ) : a (d+(j+1)/2)<hole d a j := by
  rw [hole]; have := h.low (j/2); omega

theorem Run.apart (h : Run d a) (i j : ℕ) : a i ≠ hole d a j := by
  by_cases le : i ≤ d+(j+1)/2
  · exact ne_of_lt ((h.inc.monotone le).trans_lt (h.above j))
  have ne := (h.accepts (i-1)).2 j (by omega)
  rw [show i-1+1=i by omega] at ne
  exact ne.symm

theorem Run.cover (h : Run d a) (x : ℕ) (pos : 0 < x) : In a x ∨ In (hole d a) x := by
  classical
  have ex : ∃ i, x ≤ a i := ⟨x,by have := h.low x; omega⟩
  let i := Nat.find ex
  have le : x ≤ a i := Nat.find_spec ex
  by_cases eq : x=a i
  · exact .inl ⟨i,eq.symm⟩
  right
  have nz : 0<i := by
    by_contra! z
    rw [show i=0 by omega,h.start] at le eq
    omega
  have lt : a (i-1) < x := lt_of_not_ge (Nat.find_min ex (show i-1<i by omega))
  by_contra no
  have ok : Allowed d a (i-1) x := ⟨lt,fun j _ hit => no ⟨j,hit⟩⟩
  have small := h.least _ _ ok
  rw [Nat.sub_add_cancel nz] at small
  omega

theorem Run.merge (h : Run d a) : Merge a (hole d a) :=
  ⟨h.inc,h.hi,fun i => (Nat.succ_pos i).trans_le (h.low i),
    fun i => (Nat.zero_le _).trans_lt (h.above i),h.apart,h.cover⟩

def rank (a : Stream) (n : ℕ) := a n-(n+1)

theorem Merge.low (e : Merge a b) (n : ℕ) : n+1 ≤ a n := by
  induction n with
  | zero => exact e.apos _
  | succ n ih => exact (Nat.succ_le_succ ih).trans (e.ai (Nat.lt_succ_self _))

theorem Merge.height (e : Merge a b) (n : ℕ) : a n=n+1+rank a n := by
  rw [rank,Nat.add_sub_of_le (e.low n)]

theorem Merge.increasing (e : Merge a b) : Monotone (rank a) := by
  apply monotone_nat_of_le_succ
  intro i
  have := e.ai (show i < i+1 by omega)
  unfold rank
  omega

theorem Merge.count (e : Merge a b) (x : ℕ) :
    ∃ i j, i+j=x ∧ (∀ k, a k ≤ x ↔ k<i) ∧ (∀ k, b k ≤ x ↔ k<j) := by
  induction x with
  | zero =>
    refine ⟨0,0,rfl,fun k => ?_,fun k => ?_⟩
    · have := e.apos k; omega
    · have := e.bpos k; omega
  | succ x ih =>
    obtain ⟨i,j,s,ha,hb⟩ := ih
    rcases e.cover (x+1) (Nat.succ_pos x) with ⟨u,l⟩ | ⟨u,l⟩
    · have eq : u=i := by
        have left := ha u
        have right := ha i
        by_cases c : i<u
        · have := e.ai c; omega
        omega
      subst u
      refine ⟨i+1,j,by omega,fun k => ?_,fun k => ?_⟩
      · rw [← l,e.ai.le_iff_le]; omega
      · have := e.apart i k
        have := hb k
        omega
    · have eq : u=j := by
        have left := hb u
        have right := hb j
        by_cases c : j<u
        · have := e.bi c; omega
        omega
      subst u
      refine ⟨i,j+1,by omega,fun k => ?_,fun k => ?_⟩
      · have := e.apart k j
        have := ha k
        omega
      · rw [← l,e.bi.le_iff_le]; omega

theorem Merge.cross (e : Merge a b) (i j : ℕ) : b j<a i ↔ j<rank a i := by
  obtain ⟨u,v,eq,h,k⟩ := e.count (a i)
  have s := h i
  have t := h (i+1)
  have := e.ai (show i < i+1 by omega)
  have := e.apart i j
  have := k j
  unfold rank
  omega

theorem Merge.other (e : Merge a b) (i j : ℕ) : a i<b j ↔ rank a i ≤ j := by
  have := e.cross i j
  have := e.apart i j
  omega


/- If one of two complementary streams translates, the other
   translates over exactly the same interval of integers. -/
theorem Merge.forward (e : Merge a b) (base : a n<b j)
    (tailShift : ∀ i, n ≤ i → a (i+p)=a i+(p+q)) :
    b (j+q)=b j+(p+q) := by
  have hj : n < rank b j := (e.flip.cross j n).mp base
  have test (i : ℕ) (li : n ≤ i) : i+p < rank b (j+q) ↔ i < rank b j := by
    have f : rank a (i+p)=rank a i+q := by
      have := e.height (i+p)
      have := e.height i
      have := tailShift i li
      omega
    rw [← e.flip.cross,← e.flip.cross j, e.other, e.other,f]
    omega
  have ok := test (rank b j-1) (by omega)
  have endpt := test (rank b j) (by omega)
  have := e.flip.height j
  have := e.flip.height (j+q)
  omega

theorem Merge.backward (e : Merge a b) (zero : a p=p+q+1)
    (endpt : a i<b j)
    (prefixShift : ∀ k, k ≤ j → b (k+q)=b k+(p+q)) :
    a (i+p)=a i+(p+q) := by
  have cap : rank a i ≤ j := (e.other i j).mp endpt
  have test (k : ℕ) (lk : k ≤ j) : k+q < rank a (i+p) ↔ k < rank a i := by
    have f : rank b (k+q)=rank b k+p := by
      have := e.flip.height (k+q)
      have := e.flip.height k
      have := prefixShift k lk
      omega
    rw [← e.cross,← e.cross i, e.flip.other, e.flip.other,f]
    omega
  have hi := test (rank a i) cap
  have lo := test (rank a i-1) (by omega)
  have first := e.height p
  have mono := e.increasing (show p ≤ i+p by omega)
  have := e.height i
  have := e.height (i+p)
  omega

def lap (d : ℕ) := 2*d+1

theorem transmission (d : ℕ) (a : Stream) (j : ℕ) :
    hole d a (j+lap d)+a (j/2) = hole d a j + a (j/2+lap d) := by
  rw [hole,hole,lap,show (j+(2*d+1))/2=d+(j+1)/2 by omega,
    show d+(j+(2*d+1)+1)/2=j/2+(2*d+1) by omega]
  omega

theorem Run.pure (h : Run d a) (one : a (lap d)=2*lap d+1) (n : ℕ) :
    a (n+lap d)=a n+2*lap d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [Nat.zero_add,h.start,one,Nat.add_comm]
    | succ n =>
      have ht : a (n+1)<hole d a (2*n+1) := by
        rw [odd_hole]
        have := h.inc.monotone (show n+1 ≤ n+d+1 by omega)
        have := h.low n
        omega
      rw [two_mul]
      apply h.merge.backward (by omega) ht
      intro k le
      have := transmission d a k
      have := ih (k/2) (by omega)
      omega

theorem Run.descent (h : Run d a) (tailShift : ∀ i, n+1 ≤ i → a (i+lap d)=a i+2*lap d) :
    a (n+lap d)=a n+2*lap d := by
  have ht : a (n+1)<hole d a (2*n+1) := by
    rw [odd_hole]
    have := h.inc.monotone (show n+1 ≤ n+d+1 by omega)
    have := h.low n
    omega
  have shift := h.merge.forward (p:=lap d) (q:=lap d) ht (by
    intro i li
    rw [tailShift i li,two_mul])
  have tr := transmission d a (2*n+1)
  rw [show (2*n+1)/2=n by omega] at tr
  omega

theorem Run.to_start (h : Run d a) (s : ∀ i, n ≤ i → a (i+lap d)=a i+2*lap d) :
    a (lap d)=2*lap d+1 := by
  induction n with
  | zero =>
    have := s 0 le_rfl
    rw [Nat.zero_add,h.start] at this
    omega
  | succ n ih =>
    apply ih
    intro i hi
    rcases eq_or_lt_of_le hi with e | e
    · subst i; exact h.descent s
    · exact s _ e


/- Arbitrary eventual periods, including patterns with a putative
   nonempty initial transient. -/
def Trap (a : Stream) :=
  ∃ N M : ℕ, 0<M ∧ ∀ x, N ≤ x → (In a (x+M) ↔ In a x)

def Shift (a : Stream) (n p q : ℕ) :=
  ∀ i, n ≤ i → a (i+p)=a i+q

theorem Run.from_period (h : Run d a) {M : ℕ} (mpos : 0<M)
    (per : ∀ x, N ≤ x → (In a (x+M) ↔ In a x)) :
    ∃ r s, 0 < r ∧ M=r+s ∧ Shift a N r (r+s) := by
  have above (i : ℕ) (li : N ≤ i) : N ≤ a i := by have := h.low i; omega
  obtain ⟨j,eq⟩ := (per (a N) (above _ le_rfl)).mpr ⟨N,rfl⟩
  have lt := h.inc.lt_iff_lt.mp (show a N<a j by omega)
  let r := j-N
  have hp : 0<r := by unfold r; omega
  have eq' : a (N+r)=a N+M := by rw [show N+r=j by unfold r; omega,eq]
  have rle : r ≤ M := by
    have := h.merge.increasing (show N ≤ N+r by omega)
    have := h.merge.height (N+r)
    have := h.merge.height N
    omega
  refine ⟨r,M-r,hp,by omega,?_⟩
  rw [Nat.add_sub_of_le rle]
  intro i li
  induction i,li using Nat.le_induction with
  | base => exact eq'
  | succ i li ih =>
    obtain ⟨k,hk⟩ := (per (a (i+1)) (above _ (by omega))).mpr ⟨i+1,rfl⟩
    have v := h.inc (show i < i+1 by omega)
    have l := h.inc.lt_iff_lt.mp (show a (i+r)<a k by omega)
    have up := h.inc.monotone (show i+1+r ≤ k by omega)
    have w := h.inc (show i+r<i+1+r by omega)
    let y := a (i+1+r)-M
    have equal : y+M=a (i+1+r) := by unfold y; omega
    have near := above i li
    obtain ⟨t,ht⟩ := (per y (by omega)).mp ⟨i+1+r,equal.symm⟩
    have gt := h.inc.lt_iff_lt.mp (show a i<a t by omega)
    have down := h.inc.monotone (show i+1 ≤ t from gt)
    omega

theorem Run.hole_shift (h : Run d a) (sh : Shift a n r (r+s)) :
    Shift (hole d a) (2*n+1) s (r+s) := by
  intro i li
  have base : a n < hole d a (2*n+1) := by
    rw [odd_hole]; have := h.low (n+d+1); omega
  exact h.merge.forward (base.trans_le (h.hi.monotone li)) sh

theorem Run.half_density (h : Run d a) (sh : Shift a n r (r+s)) : s=r := by
  have hh := h.hole_shift sh
  have one := hh (2*n+1) le_rfl
  have two := hh (2*n+1+s) (by omega)
  have alt : hole d a (2*n+1+2*r)=hole d a (2*n+1)+(r+s)+(r+s) := by
    rw [show 2*n+1+2*r=2*(n+r)+1 by omega,odd_hole,odd_hole,sh n le_rfl,
      show n+r+d+1=n+d+1+r by omega,sh (n+d+1) (by omega)]
    omega
  have := h.hi.injective (show hole d a (2*n+1+s+s)=hole d a (2*n+1+2*r) by omega)
  omega

theorem extend_diff (a : Stream) (n p : ℕ)
    (step : ∀ i, n ≤ i → a (i+1+p)+a i=a (i+p)+a (i+1)) (i : ℕ) (li : n ≤ i) (k : ℕ) :
    a (i+k+p)+a i=a (i+p)+a (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := step (i+k) (by omega)
    rw [show i+k.succ=i+k+1 by omega]
    omega

theorem Run.halve (h : Run d a) (sh : Shift a n (2*r) (2*r+2*r)) :
    Shift a n r (r+r) := by
  have b := h.hole_shift sh
  have step (i : ℕ) (li : n ≤ i) :
      a (i+1+r)+a i=a (i+r)+a (i+1) := by
    have u := b (2*i+1) (by omega)
    have v := b (2*(i+1)) (by omega)
    rw [show 2*i+1+2*r=2*(i+r)+1 by omega,odd_hole,odd_hole] at u
    rw [show 2*(i+1)+2*r=2*(i+1+r) by omega,even_hole,even_hole,
      show i+1+r+d=i+r+d+1 by omega,show i+1+d=i+d+1 by omega] at v
    omega
  intro i li
  have eq := extend_diff a n r step i li r
  rw [show i+r+r=i+2*r by omega,sh i li] at eq
  omega

theorem Run.odd_shift (h : Run d a) (sh : Shift a n r (r+r)) (rp : 0<r) :
    ∃ k, k%2=1 ∧ Shift a n k (k+k) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases odd : r%2=1
    · exact ⟨r,odd,sh⟩
    have eq : r=2*(r/2) := by omega
    have sm : Shift a n (2*(r/2)) (2*(r/2)+2*(r/2)) := by rwa [← eq]
    exact ih (r/2) (by omega) (h.halve sm) (by omega)


theorem Shift.repeat (sh : Shift a n r s) (i : ℕ) (li : n ≤ i) (k : ℕ) :
    a (i+k*r)=a i+k*s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,sh (i+k*r) (by omega),ih]
    omega

theorem Run.forced (h : Run d a) (sh : Shift a n r (r+r)) (odd : r%2=1) :
    Shift a n (lap d) (2*lap d) := by
  have b := h.hole_shift sh
  have step (i : ℕ) (li : n ≤ i) :
      a (i+1+lap d)+a i=a (i+lap d)+a (i+1) := by
    have trans (j : ℕ) (lj : 2*n+1 ≤ j) :
        a ((j+r)/2+lap d)+a (j/2) = a (j/2+lap d)+a ((j+r)/2) := by
      have l := transmission d a j
      have v := transmission d a (j+r)
      rw [show j+r+lap d=j+lap d+r by omega,b (j+lap d) (by omega),b j lj] at v
      omega
    have u := trans (2*i+1) (by omega)
    have v := trans (2*i+2) (by omega)
    rw [show (2*i+1)/2=i by omega] at u
    rw [show (2*i+2)/2=i+1 by omega,show (2*i+2+r)/2=(2*i+1+r)/2 by omega] at v
    omega
  let z := a (n+lap d)-a n
  have other : Shift a n (lap d) z := by
    intro i li
    have add := extend_diff a n (lap d) step n le_rfl (i-n)
    rw [Nat.add_sub_of_le li] at add
    have := h.inc.monotone (show n ≤ n+lap d by omega)
    unfold z
    omega
  have u := sh.repeat n le_rfl (lap d)
  have v := other.repeat n le_rfl r
  rw [Nat.mul_comm r (lap d)] at v
  have eq : r*z=r*(2*lap d) := by
    rw [show r*(2*lap d)=lap d*(r+r) by ring]
    omega
  have z2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) eq
  rwa [← z2]

theorem Run.detect (h : Run d a) (trap : Trap a) : a (lap d)=2*lap d+1 := by
  obtain ⟨n,M,mpos,per⟩ := trap
  obtain ⟨r,s,pos,_,sh⟩ := h.from_period mpos per
  have e := h.half_density sh
  subst s
  obtain ⟨k,odd,b⟩ := h.odd_shift sh pos
  exact h.to_start (h.forced b odd)

theorem pure_trap (h : StrictMono a) (start : a 0=1)
    (eq : ∀ i, a (i+p)=a i+2*p) :
    ∀ x, 0<x → (In a (x+2*p) ↔ In a x) := by
  intro x xp
  constructor
  · rintro ⟨i,v⟩
    have first := eq 0
    rw [Nat.zero_add,start] at first
    have le : p ≤ i := h.le_iff_le.mp (by omega)
    have := eq (i-p)
    rw [Nat.sub_add_cancel le] at this
    exact ⟨i-p,by omega⟩
  · rintro ⟨i,v⟩
    exact ⟨i+p,by rw [eq,v]⟩


/- The initial run and the alternating doubling blocks. -/
theorem Run.initial (h : Run d a) (le : i ≤ d) : a i=i+1 := by
  induction i with
  | zero => exact h.start
  | succ i ih =>
    have prev := ih (by omega)
    have up := h.least i (i+2) ⟨by omega,fun j w => by omega⟩
    have lo := h.low (i+1)
    omega

/-- A power block of length P starts immediately after hole 2P-2.
    Reading the rank of that hole determines the next P terms. -/
theorem Run.block (h : Run d a) (pos : 0<P) (lim : P ≤ d+1)
    (prev : a (d+(P-1))=d+1+2*(P-1)) (lt : u<P) :
    a (d+P+u)=d+3*P+u := by
  let j := 2*(P-1)
  have first : hole d a j=d+3*P-1 := by
    unfold j
    rw [even_hole,h.initial (by omega : P-1≤d),Nat.add_comm (P-1) d,prev]
    omega
  have cnt : rank (hole d a) j=d+P := by
    rw [rank,first]; unfold j; omega
  have lo : hole d a j<a (d+P) :=
    (h.merge.flip.other _ _).mpr (by omega)
  have next : hole d a (j+1)=P+a (d+P) := by
    unfold j
    rw [odd_hole,h.initial (by omega : P-1≤d),show P-1+d+1=d+P by omega,
      Nat.sub_add_cancel pos]
  have many : d+P+u < rank (hole d a) (j+1) := by
    rw [rank,next]
    unfold j at *
    omega
  have left := (h.merge.cross (d+P+u) j).mp
    (lo.trans_le (h.inc.monotone (by omega : d+P≤d+P+u)))
  have right := (h.merge.other (d+P+u) (j+1)).mp ((h.merge.flip.cross _ _).mpr many)
  have height := h.merge.height (d+P+u)
  unfold j at *
  omega

theorem Run.boundary (h : Run d a) (e : ℕ) (lim : 2^e ≤ d+1) :
    a (d+(2^e-1))=d+1+2*(2^e-1) := by
  induction e with
  | zero => simpa using h.initial (i:=d) le_rfl
  | succ e ih =>
    rw [pow_succ] at lim ⊢
    have pos : 0<(2:ℕ)^e := by positivity
    have small : 2^e ≤ d+1 := by omega
    have val := h.block pos small (ih small) (show 2^e-1 < 2^e by omega)
    rw [show d+(2^e*2-1)=d+2^e+(2^e-1) by omega,val]
    omega

theorem Run.at_power (h : Run d a) (e : ℕ) (lim : 2^e ≤ d+1) (lt : u<2^e) :
    a (d+2^e+u)=d+3*2^e+u :=
  h.block (by positivity) lim (h.boundary e lim) lt

theorem dyadic (n : ℕ) (pos : 0<n) : ∃ e : ℕ, 2^e ≤ n ∧ n<2*2^e := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n=1
    · exact ⟨0,by rw [pow_zero]; omega,by rw [pow_zero]; omega⟩
    obtain ⟨e,lo,hi⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨e+1,?_,?_⟩ <;> rw [pow_succ] <;> omega

theorem Run.sample (h : Run d a) {e : ℕ} (lim : 2^e ≤ d+1) (upper : d+1<2*2^e) :
    a (lap d)=2*d+1+2*2^e := by
  have val := h.at_power e lim (u:=d+1-2^e) (by omega)
  rw [show d+2^e+(d+1-2^e)=lap d by unfold lap; omega] at val
  omega

theorem Run.criterion (h : Run d a) :
    Trap a ↔ ∃ e : ℕ, d+1=2^e := by
  constructor
  · intro trap
    obtain ⟨e,lim,upper⟩ := dyadic (d+1) (by omega)
    have v := h.sample lim upper
    have eq := h.detect trap
    unfold lap at v eq
    exact ⟨e,by omega⟩
  · rintro ⟨e,equ⟩
    have v := h.sample (e:=e) (by omega) (by omega)
    have one : a (lap d)=2*lap d+1 := by unfold lap at *; omega
    exact ⟨1,2*lap d,by unfold lap; omega,
      fun _ pos => pure_trap h.inc h.start (h.pure one) _ pos⟩


/-- Positive representatives. The initial interval is followed by
    intervals of lengths 1,2,4,..., one for each power at most d. -/
def Labels (d y : ℕ) : Prop :=
  (1≤y ∧ y≤d+1) ∨ ∃ k : ℕ, 2^k ≤ d ∧ d+3*2^k ≤ y ∧ y < d+4*2^k

def Blocks (d : ℕ) : ℕ → ℕ → Prop
  | 0, y => 1≤y ∧ y≤d+1
  | k+1, y => Blocks d k y ∨ (d+3*2^k ≤ y ∧ y < d+4*2^k)

theorem blocks_description (d e y : ℕ) :
    Blocks d e y ↔ (1≤y ∧ y≤d+1) ∨ ∃ k : ℕ, k < e ∧ d+3*2^k ≤ y ∧ y < d+4*2^k := by
  induction e with
  | zero => simp [Blocks]
  | succ e ih =>
    rw [Blocks,ih]
    constructor
    · rintro ((a | ⟨k,lt,u⟩) | b)
      · exact .inl a
      · exact .inr ⟨k,by omega,u⟩
      · exact .inr ⟨e,by omega,b⟩
    · rintro (a | ⟨k,lt,u⟩)
      · exact .inl (.inl a)
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ lt) with v|v
        · subst k; exact .inr u
        · exact .inl (.inr ⟨k,v,u⟩)

theorem labels_rec {e : ℕ} (eq : d+1=2^e) (y : ℕ) : Labels d y ↔ Blocks d e y := by
  have cmp (k : ℕ) : 2^k ≤ d ↔ k < e := by
    rw [← Nat.lt_succ_iff,Nat.succ_eq_add_one,eq,Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))]
  simp only [Labels,blocks_description,cmp]

theorem Run.initial_blocks (h : Run d a) (small : i<lap d) :
    Labels d (a i) ∧ (0<i → a i≤2*i) := by
  unfold lap at small
  by_cases lo : i≤d
  · rw [h.initial lo]
    exact ⟨.inl ⟨by omega,by omega⟩,by omega⟩
  obtain ⟨e,lim,hi⟩ := dyadic (i-d) (by omega)
  have v := h.at_power e (by omega) (u:=i-d-2^e) (by omega)
  rw [show d+2^e+(i-d-2^e)=i by omega] at v
  exact ⟨.inr ⟨e,by omega,by omega,by omega⟩,by omega⟩

theorem Run.labels (h : Run d a) (one : a (lap d)=2*lap d+1) (cap : y≤2*lap d) :
    Labels d y ↔ ∃ i, i<lap d ∧ a i=y := by
  constructor
  · have good (i : ℕ) (eq : a i=y) : i<lap d := h.inc.lt_iff_lt.mp (by omega)
    rintro (⟨lo,hi⟩ | ⟨e,lim,lo,hi⟩)
    · have v := h.initial (show y-1≤d by omega)
      exact ⟨y-1,good _ (by exact v.trans (by omega)),by omega⟩
    · have v := h.at_power e (by omega) (u:=y-(d+3*2^e)) (by omega)
      have val := v.trans (show d+3*2^e+(y-(d+3*2^e))=y by omega)
      exact ⟨_,good _ val,val⟩
  · rintro ⟨i,lt,rfl⟩
    exact (h.initial_blocks lt).1

def rep (d x : ℕ) := (x-1)%(2*lap d)+1

theorem Run.residues (h : Run d a) (one : a (lap d)=2*lap d+1) (xp : 0<x) :
    In a x ↔ Labels d (rep d x) := by
  have pp : 0<lap d := by unfold lap; omega
  have sh : Shift a 0 (lap d) (2*lap d) := fun i _ => h.pure one i
  have cap : rep d x ≤ 2*lap d := Nat.mod_lt _ (by omega)
  rw [h.labels one cap]
  constructor
  · rintro ⟨i,rfl⟩
    let j := i%lap d
    have lt : j<lap d := Nat.mod_lt _ pp
    have v := sh.repeat j (Nat.zero_le _) (i/lap d)
    have eq : j + i/lap d * lap d=i := by
      rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
    rw [eq] at v
    have lo := h.low j
    have hi := h.inc lt
    refine ⟨j,lt,?_⟩
    rw [rep,v,show a j + i/lap d * (2*lap d)-1=a j-1+i/lap d*(2*lap d) by omega,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : a j-1<2*lap d)]
    omega
  · rintro ⟨i,_,v⟩
    refine ⟨i+(x-1)/(2*lap d)*lap d,?_⟩
    rw [sh.repeat _ (by omega),v,rep,Nat.mul_comm ((x-1)/(2*lap d))]
    have := Nat.mod_add_div (x-1) (2*lap d)
    omega

theorem Run.least_period (h : Run d a) (one : a (lap d)=2*lap d+1) {M : ℕ}
    (mpos : 0<M) (per : ∀ x, N ≤ x → (In a (x+M) ↔ In a x)) : 2*lap d ≤ M := by
  obtain ⟨r,s,pos,sum,sh⟩ := h.from_period mpos per
  have := h.half_density sh
  have pure : Shift a 0 (lap d) (2*lap d) := fun i _ => h.pure one i
  have high : N ≤ N*lap d := Nat.le_mul_of_pos_right N (by unfold lap; omega)
  have left := pure.repeat 0 le_rfl N
  have right := pure.repeat r (Nat.zero_le _) N
  have mid := sh _ high
  rw [Nat.zero_add,h.start] at left
  rw [Nat.add_comm (N*lap d) r] at mid
  by_contra! small
  have := (h.initial_blocks (by omega : r<lap d)).2 pos
  omega

/-- The trap classification, the recursive description, and minimality
    even among periods that need only work sufficiently far out. -/
theorem adjacent_trap (d : ℕ) :
    (∃! a, Run d a) ∧ ∀ a, Run d a →
      (Trap a ↔ ∃ e : ℕ, d+1=2^e) ∧
      (∀ e : ℕ, d+1=2^e →
        (∀ i, a (i+lap d)=a i+2*lap d) ∧
        (∀ x, 0<x → (In a x ↔ Blocks d e (rep d x))) ∧
        (∀ N M : ℕ, 0<M → (∀ x, N≤x → (In a (x+M) ↔ In a x)) → 2*lap d≤M)) := by
  refine ⟨⟨build d,infinite d,fun _ h => h.unique (infinite d)⟩,fun a h => ⟨h.criterion,?_⟩⟩
  intro e eq
  have one := h.detect (h.criterion.mpr ⟨e,eq⟩)
  exact ⟨h.pure one,fun _ xp => (h.residues one xp).trans (labels_rec eq _),
    fun _ _ pos per => h.least_period one pos per⟩

#print axioms transmission
#print axioms Run.half_density
#print axioms Run.detect
#print axioms Run.pure
#print axioms Run.at_power
#print axioms Run.sample
#print axioms Run.criterion
#print axioms Run.residues
#print axioms Run.least_period
#print axioms adjacent_trap
end
end Adjacent
