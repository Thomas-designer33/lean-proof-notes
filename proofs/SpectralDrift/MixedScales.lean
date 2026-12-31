/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A nonperiodic base-thirty example with two independent sums.
  All four positive-endpoint forms have unboundedly many private holes.
  Hoang Xuan Thanh, Volume II, Chapter 4, the dichotomy conjecture.
-/
module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace Mixed
open Finset

abbrev Stream := ℕ → ℕ

/-- (l, 0, ..., 0, r) with d-1 internal zero coefficients. -/
structure Form where
  l : ℕ
  r : ℕ
  d : ℕ
deriving DecidableEq

def Form.sum (f : Form) := f.l+f.r
def Form.valid (f : Form) : Prop := 0<f.l ∧ 0<f.r ∧ 0<f.d
def Form.val (f : Form) (a : Stream) (i : ℕ) := f.l*a i+f.r*a (i+f.d)
def Form.blocks (f : Form) (a : Stream) (x : ℕ) := ∃ i, f.val a i=x
def In (a : Stream) (x : ℕ) := ∃ i, a i=x

variable {a b : Stream} {C : Finset Form} {f : Form} {n i j d k l m r u v w x y z : ℕ}

def Allowed (C : Finset Form) (a : Stream) (n x : ℕ) : Prop :=
  a n < x ∧ ∀ f ∈ C, ∀ i, i+f.d ≤ n → f.val a i ≠ x

structure Run (C : Finset Form) (a : Stream) : Prop where
  start : a 0=1
  accepts : ∀ n, Allowed C a n (a (n+1))
  least : ∀ n x, Allowed C a n x → a (n+1) ≤ x

theorem can (C : Finset Form) (a : Stream) (n : ℕ) : ∃ x, Allowed C a n x := by
  let S := ∑ f ∈ C, ∑ i ∈ range (n+1), f.val a i
  refine ⟨a n+S+1,by omega,?_⟩
  intro f mem i hi
  have v : f.val a i ≤ ∑ j ∈ range (n+1), f.val a j :=
    single_le_sum (f:=f.val a) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have h : (∑ j ∈ range (n+1), f.val a j) ≤ S :=
    single_le_sum (f:=fun g : Form => ∑ j ∈ range (n+1), g.val a j)
      (fun _ _ => Nat.zero_le _) mem
  omega

def past (a : Stream) (n i : ℕ) := if i≤n then a i else 0

theorem past_ok (C : Finset Form) (a : Stream) (n x : ℕ) :
    Allowed C (past a n) n x ↔ Allowed C a n x := by
  have first : past a n n=a n := by simp [past]
  have val (f : Form) (i : ℕ) (old : i+f.d≤n) : f.val (past a n) i=f.val a i := by
    simp only [Form.val,past,ite_eq_left old,ite_eq_left (by omega : i≤n)]
  rw [Allowed,Allowed,first]
  constructor <;> rintro ⟨h,g⟩ <;> refine ⟨h,fun f mem i e => ?_⟩ <;>
    simpa only [val f i e] using g f mem i e

noncomputable section
open Classical in
def choose (C : Finset Form) (a : Stream) (n : ℕ) := Nat.find (can C a n)

def build (C : Finset Form) (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | n+1 => choose C (fun i => if _hi : i≤n then build C i else 0) n
termination_by k

theorem infinite (C : Finset Form) : Run C (build C) := by
  classical
  have eq (n : ℕ) : build C (n+1)=choose C (past (build C) n) n := by
    rw [build]
    rfl
  refine ⟨by rw [build],?_,?_⟩
  · intro n
    rw [eq,← past_ok,choose]
    exact Nat.find_spec _
  · intro n x ok
    rw [eq,choose]
    exact Nat.find_min' _ ((past_ok _ _ _ _).mpr ok)
end

theorem Run.inc (h : Run C a) : StrictMono a :=
  strictMono_nat_of_lt_succ fun n => (h.accepts n).1

theorem Run.low (h : Run C a) (n : ℕ) : n+1 ≤ a n := by
  induction n with
  | zero => rw [h.start]
  | succ n ih => exact (Nat.succ_le_succ ih).trans (h.inc (Nat.lt_succ_self n))

theorem Run.span (h : Run C a) (le : i≤j) : a i+(j-i) ≤ a j := by
  induction j,le using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have := h.inc (show j<j+1 by omega)
    omega

theorem Run.unique (ha : Run C a) (hb : Run C b) : a=b := by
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
      have ok (x : ℕ) : Allowed C a n x ↔ Allowed C b n x := by
        rw [← past_ok,same,past_ok]
      exact Nat.le_antisymm (ha.least _ _ ((ok _).mpr (hb.accepts n)))
        (hb.least _ _ ((ok _).mp (ha.accepts n)))

theorem Run.reject (h : Run C a) (mem : f∈C) (good : f.valid)
    (bad : f.blocks a x) : ¬In a x := by
  obtain ⟨i,rfl⟩ := bad
  rintro ⟨j,eq⟩
  have lo := h.low i
  have l := Nat.le_mul_of_pos_left (a i) good.1
  have r := Nat.le_mul_of_pos_left (a (i+f.d)) good.2.1
  have gt : i+f.d<j := h.inc.lt_iff_lt.mp (by unfold Form.val at eq; omega)
  have := (h.accepts (j-1)).2 f mem i (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤j)] at this
  exact this eq.symm

theorem Run.witness (h : Run C a) (pos : 0<x) (hx : ¬In a x) :
    ∃ f ∈ C, f.blocks a x := by
  classical
  have ex : ∃ i, x≤a i := ⟨x,by have := h.low x; omega⟩
  let i := Nat.find ex
  have le : x≤a i := Nat.find_spec ex
  have ne : a i≠x := fun e => hx ⟨i,e⟩
  have nz : 0<i := by
    by_contra! z
    rw [show i=0 by omega,h.start] at le ne
    omega
  have lt : a (i-1)<x := lt_of_not_ge (Nat.find_min ex (show i-1<i by omega))
  by_contra no
  have ok : Allowed C a (i-1) x :=
    ⟨lt,fun f mem j _ hit => no ⟨f,mem,j,hit⟩⟩
  have small := h.least _ _ ok
  rw [Nat.sub_add_cancel nz] at small
  omega

theorem Run.next (h : Run C a) (hu : In a u) (hv : In a (u+1)) :
    ∃ i, a i=u ∧ a (i+1)=u+1 := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,eq⟩ := hv
  have lt : i<j := h.inc.lt_iff_lt.mp (by omega)
  have := h.span lt.le
  exact ⟨i,rfl,by rwa [show i+1=j by omega]⟩

/-- The three forms at scale 20 and the independent form at scale 30. -/
def mid (d : ℕ) : Form := ⟨10,10,d⟩
def side : Form := ⟨25,5,1⟩
def family : Finset Form := {mid 1,mid 2,mid 3,side}

theorem forms : f∈family ↔ f=mid 1 ∨ f=mid 2 ∨ f=mid 3 ∨ f=side := by
  simp [family]

theorem good (mem : f∈family) : f.valid := by
  rcases forms.mp mem with rfl|rfl|rfl|rfl <;> simp [Form.valid,mid,side]

theorem mid_mem (pos : 0<d) (le : d≤3) : mid d∈family := by
  have cases' : d=1 ∨ d=2 ∨ d=3 := by omega
  rcases cases' with rfl|rfl|rfl <;> simp [forms]

theorem side_mem : side∈family := forms.mpr (.inr (.inr (.inr rfl)))

theorem Run.free (h : Run family a) (nz : x%5≠0) : In a x := by
  by_contra no
  obtain ⟨f,mem,i,eq⟩ := h.witness (by omega) no
  rcases forms.mp mem with rfl|rfl|rfl|rfl <;>
    simp only [Form.val,mid,side] at eq <;> omega

theorem Run.gap (h : Run family a) (i : ℕ) :
    a (i+1)=a i+1 ∨ a (i+1)=a i+2 := by
  have lt := h.inc (show i<i+1 by omega)
  have upper (t : ℕ) (gt : a i<t) (r : t%5≠0) : a (i+1)≤t := by
    obtain ⟨j,rfl⟩ := h.free r
    exact h.inc.monotone (h.inc.lt_iff_lt.mp gt)
  by_cases test : (a i+1)%5=0
  · have := upper (a i+2) (by omega) (by omega); omega
  · have := upper (a i+1) (by omega) test; omega

def Middle (a : Stream) (x : ℕ) := ∃ d, 0<d ∧ d≤3 ∧ (mid d).blocks a x

theorem Run.bridge (h : Run family a) (hu : In a u) (hv : In a v) (lt : u<v)
    (width : v≤u+3 ∨ (v≤u+4 ∧ ∃ w, u<w ∧ w<v ∧ ¬In a w)) :
    Middle a (10*(u+v)) := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  have ij : i<j := h.inc.lt_iff_lt.mp lt
  have up := h.span ij.le
  have bound : j≤i+3 := by
    by_contra! large
    rcases width with sm | ⟨b,w,lo,hi,hole⟩
    · omega
    have l : i≤i+(w-a i) := by omega
    have r : i+(w-a i)≤j := by omega
    have := h.span l
    have := h.span r
    exact hole ⟨i+(w-a i),by omega⟩
  refine ⟨j-i,by omega,by omega,i,?_⟩
  simp only [Form.val,mid,Nat.add_sub_of_le ij.le,Nat.mul_add]

theorem Run.middle_iff (h : Run family a) :
    Middle a x ↔ 30≤x ∧ x%10=0 := by
  constructor
  · rintro ⟨d,pos,_,i,eq⟩
    have := h.low i
    have := h.low (i+d)
    simp only [Form.val,mid] at eq
    omega
  rintro ⟨large,div⟩
  let u := x/20
  have decomp : x=10*(u+u) ∨ x=10*(u+(u+1)) := by unfold u; omega
  rcases decomp with even | odd
  · have lo : 2≤u := by omega
    by_cases left : In a (u-1)
    · by_cases right : In a (u+1)
      · rw [show x=10*((u-1)+(u+1)) by omega]
        exact h.bridge left right (by omega) (.inl (by omega))
      have bad : (u+1)%5=0 := by by_contra no; exact right (h.free no)
      have up : 3≤u := by omega
      rw [show x=10*((u-2)+(u+2)) by omega]
      exact h.bridge (h.free (by omega)) (h.free (by omega)) (by omega)
        (.inr ⟨by omega,u+1,by omega,by omega,right⟩)
    have bad : (u-1)%5=0 := by by_contra no; exact left (h.free no)
    have up : 3≤u := by omega
    rw [show x=10*((u-2)+(u+2)) by omega]
    exact h.bridge (h.free (by omega)) (h.free (by omega)) (by omega)
      (.inr ⟨by omega,u-1,by omega,by omega,left⟩)
  · have lo : 1≤u := by omega
    by_cases near : In a u ∧ In a (u+1)
    · rw [odd]; exact h.bridge near.1 near.2 (by omega) (.inl (by omega))
    have bad : u%5=0 ∨ (u+1)%5=0 := by
      by_contra! none
      exact near ⟨h.free none.1,h.free none.2⟩
    rw [show x=10*((u-1)+(u+2)) by omega]
    exact h.bridge (h.free (by omega)) (h.free (by omega)) (by omega) (.inl (by omega))

theorem Run.multiple (h : Run family a) (large : 30≤x) (div : x%10=0) : ¬In a x := by
  obtain ⟨d,pos,le,bad⟩ := h.middle_iff.mpr ⟨large,div⟩
  exact h.reject (mid_mem pos le) (good (mid_mem pos le)) bad

def Pair (a : Stream) (n : ℕ) := In a n ∧ In a (n+1)

theorem Run.holes (h : Run family a) (pos : 0<x) :
    ¬In a x ↔ (30≤x ∧ x%10=0) ∨ (x%30=5 ∧ Pair a (x/30)) := by
  constructor
  · intro no
    obtain ⟨f,mem,bad⟩ := h.witness pos no
    rcases forms.mp mem with rfl|rfl|rfl|rfl
    · exact .inl (h.middle_iff.mp ⟨1,by omega,by omega,bad⟩)
    · exact .inl (h.middle_iff.mp ⟨2,by omega,by omega,bad⟩)
    · exact .inl (h.middle_iff.mp ⟨3,by omega,by omega,bad⟩)
    obtain ⟨i,eq⟩ := bad
    simp only [Form.val,side] at eq
    have := h.low i
    rcases h.gap i with g|g
    · exact .inr ⟨by omega,⟨i,by omega⟩,⟨i+1,by omega⟩⟩
    · exact .inl ⟨by omega,by omega⟩
  · rintro (⟨large,hit⟩|⟨last,left,right⟩)
    · exact h.multiple large hit
    obtain ⟨i,lo,hi⟩ := h.next left right
    apply h.reject side_mem (good side_mem)
    refine ⟨i,?_⟩
    simp only [Form.val,side]
    omega

theorem Run.marker (h : Run family a) (n : ℕ) :
    ¬In a (30*n+5) ↔ Pair a n := by
  rw [h.holes (by omega),show (30*n+5)/30=n by omega]
  have f : ¬(30≤30*n+5 ∧ (30*n+5)%10=0) := by omega
  simp only [f, false_or,show (30*n+5)%30=5 by omega, true_and]

theorem Run.pairs (h : Run family a) (pos : 0<x) :
    In a x ↔ Pair a (x-1) ∨ Pair a x := by
  rw [Pair,Pair,Nat.sub_add_cancel pos]
  constructor
  · intro hx
    by_cases left : (x-1)%5=0
    · exact .inr ⟨hx,h.free (by omega)⟩
    · exact .inl ⟨h.free left,hx⟩
  · rintro (⟨_,hx⟩|⟨hx,_⟩) <;> exact hx

def Tail (a : Stream) (N p : ℕ) := ∀ x, N≤x → (In a (x+p) ↔ In a x)

theorem Run.period_div (h : Run family a) {N p : ℕ} (per : Tail a N p) : p%30=0 := by
  have move (x : ℕ) (le : N≤x) (pos : 0<x) (no : ¬In a x) :
      (x+p)%10=0 ∨ (x+p)%30=5 := by
    have bad := (h.holes (x:=x+p) (by omega)).mp (fun hx => no ((per _ le).mp hx))
    rcases bad with h₁|h₂
    · exact .inl h₁.2
    · exact .inr h₂.1
  have h₁ := move (30*N+30) (by omega) (by omega) (h.multiple (by omega) (by omega))
  have h₂ := move (30*N+40) (by omega) (by omega) (h.multiple (by omega) (by omega))
  have h₃ := move (30*(5*N+1)+5) (by omega) (by omega)
    ((h.marker _).mpr ⟨h.free (by omega),h.free (by omega)⟩)
  omega

theorem Run.period_down (h : Run family a) {N p : ℕ} (per : Tail a N (30*p)) :
    Tail a (N+1) p := by
  have step (x : ℕ) (hx : N≤x) : Pair a (x+p) ↔ Pair a x := by
    rw [← h.marker,← h.marker,show 30*(x+p)+5=30*x+5+30*p by omega,per _ (by omega)]
  intro x hx
  rw [h.pairs (by omega : 0<x+p),h.pairs (by omega : 0<x),
    show x+p-1=x-1+p by omega,step _ (by omega),step _ (by omega)]

theorem Run.aperiodic (h : Run family a) (p : ℕ) (pos : 0<p) :
    ∀ N, ¬Tail a N p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro N per
    have := h.period_div per
    have small : Tail a N (30*(p/30)) := by rwa [show 30*(p/30)=p by omega]
    exact ih (p/30) (by omega) (by omega) (N+1) (h.period_down small)

/- A digit reader, most significant digit first. The three bits are
   positivity of the prefix and membership at the prefix and its successor. -/
abbrev State := Bool × Bool × Bool

def output (q : State) (d : ℕ) : Bool :=
  decide ((q.1=true ∨ 0<d) ∧
    ¬(((q.1=true ∨ d=30) ∧ d%10=0) ∨ (d=5 ∧ q.2.1=true ∧ q.2.2=true)))

def push (q : State) (d : Fin 30) : State :=
  (decide (q.1=true ∨ 0<d.val),output q d.val,output q (d.val+1))

def initial : State := (false,false,true)

def value {b : ℕ} (w : List (Fin b)) : ℕ :=
  w.foldl (fun x d => b*x+d.val) 0

def Automatic (b : ℕ) (P : ℕ → Prop) :=
  ∃ Q : Type, Finite Q ∧ ∃ (q : Q) (step : Q → Fin b → Q) (out : Q → Bool),
    (∀ z : Fin b, z.val=0 → step q z=q) ∧
    ∀ w : List (Fin b), out (w.foldl step q)=true ↔ P (value w)

open Classical in
noncomputable def state (a : Stream) (n : ℕ) : State :=
  (decide (0<n),decide (In a n),decide (In a (n+1)))

theorem Run.no_zero (h : Run C a) : ¬In a 0 := by
  rintro ⟨i,eq⟩
  have := h.low i
  omega

theorem Run.init (h : Run family a) : state a 0=initial := by
  have one : In a 1 := ⟨0,h.start⟩
  simp [state,initial,h.no_zero,one]

theorem Run.digit (h : Run family a) (n : ℕ) (le : d≤30) :
    output (state a n) d=true ↔ In a (30*n+d) := by
  rw [output,decide_eq_true_eq]
  simp only [state,decide_eq_true_eq]
  by_cases pos : 0<30*n+d
  · have mark : ((30*n+d)%30=5 ∧ Pair a ((30*n+d)/30)) ↔ d=5 ∧ Pair a n := by
      by_cases five : d=5
      · rw [show (30*n+d)/30=n by omega,show (30*n+d)%30=5 by omega,five]
      · simp only [show (30*n+d)%30≠5 by omega,five,false_and]
    have rel := h.holes pos
    rw [mark,Pair,show (30≤30*n+d)=(0<n ∨ d=30) by apply propext; omega,
      show (30*n+d)%10=d%10 by omega] at rel
    rw [← rel,not_not,and_iff_right (by omega : 0<n ∨ 0<d)]
  · rw [show 30*n+d=0 by omega]
    simp only [show ¬(0<n ∨ 0<d) by omega,h.no_zero,false_and]

theorem Run.digit_step (h : Run family a) (n : ℕ) (d : Fin 30) :
    push (state a n) d=state a (30*n+d.val) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Bool.eq_iff_iff.mpr
  · simp only [push,decide_eq_true_eq]
    simp only [state,decide_eq_true_eq]
    omega
  · simp only [push,state,decide_eq_true_eq]
    exact h.digit n (by omega)
  · simp only [push,state,decide_eq_true_eq]
    rw [Nat.add_assoc]
    exact h.digit n (by omega)

theorem Run.read (h : Run family a) (w : List (Fin 30)) :
    w.foldl push initial=state a (value w) := by
  have aux (ds : List (Fin 30)) (n : ℕ) :
      ds.foldl push (state a n)=state a (ds.foldl (fun x d => 30*x+d.val) n) := by
    induction ds generalizing n with
    | nil => rfl
    | cons d ds ih =>
      rw [List.foldl_cons,List.foldl_cons,h.digit_step]
      exact ih _
  rw [← h.init]
  exact aux w 0

theorem Run.automatic (h : Run family a) : Automatic 30 (In a) := by
  refine ⟨State,inferInstance,initial,push,fun q => q.2.1,?_,?_⟩
  · intro z eq
    rw [← h.init,h.digit_step,eq]
  · intro w
    rw [h.read]
    simp only [state,decide_eq_true_eq]

/- Every form has infinitely many holes that no other form makes.
   Thus the change of scales survives a non-redundancy requirement. -/
def Private (a : Stream) (f : Form) (x : ℕ) :=
  ¬In a x ∧ f.blocks a x ∧ ∀ g ∈ family, g.blocks a x → g=f

theorem Run.private_of (h : Run family a) (pos : 0<x) (no : ¬In a x)
    (only : ∀ g ∈ family, g.blocks a x → g=f) : Private a f x := by
  obtain ⟨g,mem,bad⟩ := h.witness pos no
  exact ⟨no,(only g mem bad) ▸ bad,only⟩

theorem Run.side_mod (h : Run family a) (hit : side.blocks a x) :
    x%30=5 ∨ x%30=10 := by
  obtain ⟨i,eq⟩ := hit
  simp only [Form.val,side] at eq
  rcases h.gap i with g|g <;> omega

theorem Run.inner (h : Run family a) (hu : In a u) (lo : a i<u) (hi : u<a j) :
    ∃ k, i<k ∧ k<j ∧ a k=u := by
  obtain ⟨k,rfl⟩ := hu
  exact ⟨k,h.inc.lt_iff_lt.mp lo,h.inc.lt_iff_lt.mp hi,rfl⟩

theorem Run.three (h : Run family a) (hu : In a u) (hv : In a (u+1))
    (hw : In a (u+2)) (lo : a i<u) (hi : u+2<a j) : i+4≤j := by
  obtain ⟨l,hl,_,el⟩ := h.inner hu lo (by omega : u<a j)
  obtain ⟨m,_,_,em⟩ := h.inner hv (by omega : a i<u+1) (by omega : u+1<a j)
  obtain ⟨r,_,hr,er⟩ := h.inner hw (by omega : a i<u+2) hi
  have lm := h.inc.lt_iff_lt.mp (show a l<a m by omega)
  have mr := h.inc.lt_iff_lt.mp (show a m<a r by omega)
  omega

theorem Run.private_mid (h : Run family a) (large : 3≤m) (avoid : (10*m)%30≠10)
    (only : ∀ i k, 0<k → k≤3 → a i+a (i+k)=m → k=d) :
    Private a (mid d) (10*m) := by
  apply h.private_of (by omega) (h.multiple (by omega) (by omega))
  intro g mem hit
  have use (k : ℕ) (pos : 0<k) (le : k≤3) (v : (mid k).blocks a (10*m)) : mid k=mid d := by
    obtain ⟨i,eq⟩ := v
    simp only [Form.val,mid] at eq
    rw [only i k pos le (by omega)]
  rcases forms.mp mem with rfl|rfl|rfl|rfl
  · exact use 1 (by omega) (by omega) hit
  · exact use 2 (by omega) (by omega) hit
  · exact use 3 (by omega) (by omega) hit
  · have := h.side_mod hit; omega

theorem Run.private_one (h : Run family a) (large : 30≤x) (res : x%30=1) :
    Private a (mid 1) (10*(2*x+1)) := by
  apply h.private_mid (by omega) (by omega)
  intro i k pos le eq
  have span := h.span (show i≤i+k by omega)
  have skip := h.multiple (x:=x-1) (by omega) (by omega)
  have ne : a i≠x-1 := fun e => skip ⟨i,e⟩
  by_contra! no
  have b := h.three (u:=x) (i:=i) (j:=i+k) (h.free (by omega))
    (h.free (by omega)) (h.free (by omega)) (by omega) (by omega)
  omega

theorem Run.private_two (h : Run family a) (large : 30≤x) (res : x%30=3) :
    Private a (mid 2) (10*(2*x)) := by
  apply h.private_mid (by omega) (by omega)
  intro i k pos le eq
  have span := h.span (show i≤i+k by omega)
  obtain ⟨j,lo,hi,_⟩ := h.inner (h.free (by omega : x%5≠0))
    (by omega : a i<x) (by omega : x<a (i+k))
  by_contra! no
  have b := h.three (u:=x-1) (i:=i) (j:=i+k) (h.free (by omega))
    (h.free (by omega)) (h.free (by omega)) (by omega) (by omega)
  omega

theorem Run.private_three (h : Run family a) (large : 30≤x) (res : x%30=1) :
    Private a (mid 3) (10*(2*x)) := by
  apply h.private_mid (by omega) (by omega)
  intro i k pos le eq
  have span := h.span (show i≤i+k by omega)
  have skip := h.multiple (x:=x-1) (by omega) (by omega)
  have ne : a i≠x-1 := fun e => skip ⟨i,e⟩
  obtain ⟨j,lo,_,ej⟩ := h.inner (h.free (by omega : x%5≠0))
    (by omega : a i<x) (by omega : x<a (i+k))
  obtain ⟨t,_,hi,et⟩ := h.inner (h.free (by omega : (x+1)%5≠0))
    (by omega : a i<x+1) (by omega : x+1<a (i+k))
  have := h.inc.lt_iff_lt.mp (show a j<a t by omega)
  omega

theorem Run.private_side (h : Run family a) (res : x%5=1) : Private a side (30*x+5) := by
  apply h.private_of (by omega) ((h.marker _).mpr ⟨h.free (by omega),h.free (by omega)⟩)
  rintro g mem ⟨i,eq⟩
  rcases forms.mp mem with rfl|rfl|rfl|rfl
  · simp only [Form.val,mid] at eq; omega
  · simp only [Form.val,mid] at eq; omega
  · simp only [Form.val,mid] at eq; omega
  · rfl

theorem Run.indispensable (h : Run family a) (f : Form) (mem : f∈family) (N : ℕ) :
    ∃ x, N<x ∧ Private a f x := by
  rcases forms.mp mem with rfl|rfl|rfl|rfl
  · refine ⟨_,?_,h.private_one (x:=30*N+31) (by omega) (by omega)⟩; omega
  · refine ⟨_,?_,h.private_two (x:=30*N+33) (by omega) (by omega)⟩; omega
  · refine ⟨_,?_,h.private_three (x:=30*N+31) (by omega) (by omega)⟩; omega
  · refine ⟨_,?_,h.private_side (x:=5*N+1) (by omega)⟩; omega

def Common (C : Finset Form) := ∃ t : ℕ, 2≤t ∧ ∀ f ∈ C, ∃ e : ℕ, 0<e ∧ f.sum=t^e

theorem independent : ¬Common family := by
  rintro ⟨t,_,all⟩
  obtain ⟨j,_,p⟩ := all side side_mem
  obtain ⟨k,pos,q⟩ := all (mid 1) (mid_mem (by omega) (by omega))
  have pr : Nat.Prime 3 := Nat.prime_three
  have dt : 3∣t := pr.dvd_of_dvd_pow (n:=j) (by rw [← p]; norm_num [Form.sum,side])
  have dm := dvd_pow dt (by omega : k≠0)
  rw [← q] at dm
  norm_num [Form.sum,mid] at dm

def weight (C : Finset Form) : ℚ := ∑ f ∈ C, (1:ℚ)/f.sum

theorem mass : weight family = 11/60 := by
  norm_num [weight,family,Form.sum,mid,side,Finset.sum_insert]

theorem mixed_counterexample :
    (∀ f ∈ family, f.valid) ∧ weight family<1 ∧ ¬Common family ∧
    (∃! a, Run family a) ∧
    ∀ a, Run family a →
      Automatic 30 (In a) ∧ (∀ p : ℕ, 0<p → ∀ N, ¬Tail a N p) ∧
      (∀ f ∈ family, ∀ N, ∃ x, N<x ∧ Private a f x) := by
  refine ⟨fun _ m => good m,?_,independent,
    ⟨build family,infinite family,fun _ h => h.unique (infinite family)⟩,
    fun _ h => ⟨h.automatic,h.aperiodic,h.indispensable⟩⟩
  rw [mass]
  norm_num

theorem Run.removing_changes (h : Run family a) (mem : f∈family) :
    ¬Run (family.erase f) a := by
  intro small
  obtain ⟨x,pos,hx,_,only⟩ := h.indispensable f mem 0
  obtain ⟨g,hg,bad⟩ := small.witness pos hx
  obtain ⟨ne,inside⟩ := Finset.mem_erase.mp hg
  exact ne (only g inside bad)

/-- Even this restricted version of the necessary condition in the
    dichotomy, just for positive-endpoint two-term forms, is false. -/
theorem no_dichotomy :
    ¬(∀ (C : Finset Form) (a : Stream), (∀ f ∈ C, f.valid) → weight C<1 → Run C a →
        (∀ p : ℕ, 0<p → ∀ N, ¬Tail a N p) →
        (∃ b : ℕ, 2≤b ∧ Automatic b (In a)) → Common C) := by
  intro claim
  have h := infinite family
  exact independent (claim family _ (fun _ m => good m) (by rw [mass]; norm_num) h
    h.aperiodic ⟨30,by omega,h.automatic⟩)

#print axioms Run.middle_iff
#print axioms Run.holes
#print axioms Run.aperiodic
#print axioms Run.automatic
#print axioms Run.indispensable
#print axioms independent
#print axioms mass
#print axioms mixed_counterexample
#print axioms Run.removing_changes
#print axioms no_dichotomy
end Mixed
