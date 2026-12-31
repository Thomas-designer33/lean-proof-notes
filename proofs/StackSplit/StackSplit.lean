/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Chaz Reid's conjecture of 26 November 2026, OEIS A001523.
  A direct bijection with the disjoint union involving A342528.
-/
module
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
namespace Stacks

abbrev Boards := List (ℕ × ℕ)
abbrev Word := List ℕ
variable {a b x y n : ℕ} {s : Boards} {w : Word}

/-- Read from the top board down. The anchor is the rightmost cell of
    the top board. A board (x,y) fills the integer columns -x through y.
    Containment is precisely weak increase in both coordinates. -/
def covers (a b : ℕ) : Boards → Prop
  | [] => True
  | (x,y)::t => a≤x ∧ b≤y ∧ covers x y t

def aligned : Boards → Prop
  | [] => True
  | (_,y)::_ => y=0

def weight : Boards → ℕ
  | [] => 0
  | (x,y)::t => x+1+y+weight t

/-- Lower bounds for the next odd and even slots. After reading x the
    first bound rotates to the second position, now with value x. -/
def rise (a b : ℕ) : Word → Prop
  | [] => True
  | x::t => a≤x ∧ rise b x t

def stack (n : ℕ) (s : Boards) := aligned s ∧ covers 0 0 s ∧ weight s=n
def alt (n : ℕ) (w : Word) := rise 1 1 w ∧ w.sum=n

abbrev Pile (n : ℕ) := {s : Boards // stack n s}
abbrev Comp (n : ℕ) := {w : Word // alt n w}

def swap : Boards → Boards
  | [] => []
  | (x,y)::t => (y,x)::swap t

def weave : Boards → Word
  | [] => []
  | (x,y)::t => (x+1)::y::weave t

def undo : Word → Boards
  | x::y::w => (x-1,y)::undo w
  | _ => []

theorem twice (s : Boards) : swap (swap s)=s := by
  induction s with
  | nil => rfl
  | cons p s ih => rcases p with ⟨x,y⟩; simp only [swap,ih]

theorem exchanged (s : Boards) (a b : ℕ) : covers a b (swap s) ↔ covers b a s := by
  induction s generalizing a b with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨x,y⟩
    simp only [swap,covers,ih,and_left_comm]

theorem mass (s : Boards) : weight (swap s)=weight s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨x,y⟩
    simp only [swap,weight,ih]
    omega

theorem woven (s : Boards) (a b : ℕ) : rise (a+1) b (weave s) ↔ covers a b s := by
  induction s generalizing a b with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨x,y⟩
    simp only [weave,rise,covers,ih,Nat.add_le_add_iff_right]

theorem total (s : Boards) : (weave s).sum=weight s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨x,y⟩
    simp only [weave,List.sum_cons,weight,ih,Nat.add_assoc]

theorem even (s : Boards) : (weave s).length%2=0 := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨x,y⟩
    simp only [weave,List.length_cons]
    omega

theorem undo_weave (s : Boards) : undo (weave s)=s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨x,y⟩
    simp only [weave,undo,Nat.add_sub_cancel,ih]

theorem weave_undo {a b : ℕ} (w : Word) (e : w.length%2=0) (h : rise (a+1) b w) :
    weave (undo w)=w := by
  match w with
  | [] => rfl
  | [x] => simp at e
  | x::y::w =>
    rw [rise,rise] at h
    simp only [List.length_cons] at e
    have px : x-1+1=x := by omega
    have z := weave_undo (a:=x-1) (b:=y) w (by omega) (by rw [px]; exact h.2.2)
    rw [undo,weave,z,px]
termination_by w.length

theorem lowered (h : covers x y s) (u : a≤x) (v : b≤y) : covers a b s := by
  cases s with
  | nil => trivial
  | cons p s =>
    rcases p with ⟨i,j⟩
    exact ⟨u.trans h.1,v.trans h.2.1,h.2.2⟩

theorem raised (h : covers 0 0 s) (z : ¬aligned s) : covers 0 1 s := by
  cases s with
  | nil => exact (z trivial).elim
  | cons p s =>
    rcases p with ⟨i,j⟩
    rw [aligned] at z
    exact ⟨h.1,by omega,h.2.2⟩

theorem unaligned (h : covers 0 1 s) (p : 0<weight s) : ¬aligned s := by
  cases s with
  | nil => rw [weight] at p; omega
  | cons q s =>
    rcases q with ⟨i,j⟩
    rw [aligned]
    exact Nat.ne_of_gt h.2.1

abbrev Result := Boards ⊕ Word

def valid (n : ℕ) : Result → Prop
  | .inl s => stack n s
  | .inr w => alt n w

instance decidableAligned (s : Boards) : Decidable (aligned s) :=
  match s with
  | [] => isTrue trivial
  | (_,y)::_ => inferInstanceAs (Decidable (y=0))

def split : Boards → Result
  | [] => .inl []
  | (0,_)::s => if aligned s then .inl s else .inr (weave s)
  | (x+1,_)::s => .inr ((x+1)::weave (swap s))

def join : Result → Boards
  | .inl s => (0,0)::s
  | .inr [] => [(0,0)]
  | .inr (x::w) => if w.length%2=0 then (x,0)::swap (undo w) else (0,0)::undo (x::w)

theorem forward (h : stack (n+1) s) :
    valid n (split s) ∧ join (split s)=s := by
  obtain ⟨top,ok,size⟩ := h
  cases s with
  | nil => rw [weight] at size; omega
  | cons p s =>
    rcases p with ⟨x,y⟩
    rw [aligned] at top
    subst y
    rw [covers] at ok
    rw [weight] at size
    cases x with
    | zero =>
      rw [split]
      split
      · next flat => exact ⟨⟨flat,ok.2.2,by omega⟩,rfl⟩
      · next no =>
        have good := raised ok.2.2 no
        refine ⟨⟨(woven s 0 1).mpr good,by rw [total]; omega⟩,?_⟩
        have eq := undo_weave s
        have e := even s
        generalize weave s = w at eq e ⊢
        cases w with
        | nil => rw [← eq]; rfl
        | cons x w =>
          rw [List.length_cons] at e
          rw [join,ite_eq_right (by omega : ¬w.length%2=0),eq]
    | succ x =>
      rw [split,join,ite_eq_left (even _),undo_weave,twice]
      refine ⟨⟨⟨by omega,(woven _ 0 (x+1)).mpr ((exchanged _ _ _).mpr ok.2.2)⟩,?_⟩,rfl⟩
      rw [List.sum_cons,total,mass]
      omega

theorem backward (pos : 0<n) {v : Result} (h : valid n v) :
    stack (n+1) (join v) ∧ split (join v)=v := by
  cases v with
  | inl s =>
    obtain ⟨flat,ok,size⟩ := h
    rw [join,split,ite_eq_left flat]
    exact ⟨⟨rfl,⟨le_rfl,le_rfl,ok⟩,by rw [weight,size]; omega⟩,rfl⟩
  | inr w =>
    obtain ⟨ok,size⟩ := h
    cases w with
    | nil => rw [List.sum_nil] at size; omega
    | cons x w =>
      rw [rise] at ok
      rw [join]
      split
      · next e =>
        have z := weave_undo (a:=0) w e ok.2
        have good : covers x 0 (swap (undo w)) :=
          (exchanged _ _ _).mpr ((woven _ 0 x).mp (by rw [z]; exact ok.2))
        have eq := total (undo w)
        rw [z] at eq
        rw [List.sum_cons] at size
        refine ⟨⟨rfl,⟨Nat.zero_le _,le_rfl,good⟩,by rw [weight,mass]; omega⟩,?_⟩
        cases x with
        | zero => have := ok.1; omega
        | succ x => rw [split,twice,z]
      · next e =>
        have z := weave_undo (a:=0) (x::w) (by rw [List.length_cons]; omega)
          (show rise 1 1 (x::w) from ok)
        have good := (woven (undo (x::w)) 0 1).mp
          (by rw [z]; exact ok)
        have eq := total (undo (x::w))
        rw [z,size] at eq
        have no := unaligned good (by omega)
        rw [split,ite_eq_right no,z]
        exact ⟨⟨rfl,⟨le_rfl,le_rfl,lowered good le_rfl (Nat.zero_le _)⟩,
          by rw [weight,← eq]; omega⟩,rfl⟩

def raw : Pile n ⊕ Comp n → Result
  | .inl s => .inl s.val
  | .inr w => .inr w.val

theorem raw_inj : Function.Injective (raw (n:=n)) := by
  rintro (s|w) (s'|w') h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

theorem raw_valid (v : Pile n ⊕ Comp n) : valid n (raw v) := by
  cases v with
  | inl s => exact s.property
  | inr w => exact w.property

def typed (v : Result) (h : valid n v) : Pile n ⊕ Comp n :=
  match v with
  | .inl s => .inl ⟨s,h⟩
  | .inr w => .inr ⟨w,h⟩

theorem raw_typed (v : Result) (h : valid n v) : raw (typed v h)=v := by
  cases v <;> rfl

def bijection (pos : 0<n) : Pile (n+1) ≃ Pile n ⊕ Comp n where
  toFun s := typed (split s.val) (forward s.property).1
  invFun v := ⟨join (raw v),(backward pos (raw_valid v)).1⟩
  left_inv s := Subtype.ext (by
    change join (raw (typed _ (forward s.property).1))=s.val
    rw [raw_typed,(forward s.property).2])
  right_inv v := raw_inj (by
    change raw (typed (split (join (raw v))) _)=raw v
    rw [raw_typed,(backward pos (raw_valid v)).2])

theorem finite_weight (n : ℕ) : {s : Boards | weight s≤n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : Boards)).subset
    intro s h
    change weight s≤0 at h
    cases s with
    | nil => rfl
    | cons p s =>
      rcases p with ⟨a,b⟩
      rw [weight] at h
      omega
  | succ n ih =>
    have small := (Finset.range (n+1)).finite_toSet
    have cons := ((small.prod small).prod ih).image
      (fun v : (ℕ × ℕ) × Boards => v.1::v.2)
    apply ((Set.finite_singleton ([] : Boards)).union cons).subset
    intro s h
    change weight s≤n+1 at h
    cases s with
    | nil => exact Or.inl rfl
    | cons p s =>
      rcases p with ⟨a,b⟩
      rw [weight] at h
      exact Or.inr ⟨((a,b),s),⟨⟨Finset.mem_range.mpr (by omega : a<n+1),
        Finset.mem_range.mpr (by omega : b<n+1)⟩,show weight s≤n by omega⟩,rfl⟩

instance pile_finite (n : ℕ) : Finite (Pile n) :=
  ((finite_weight n).subset (t:={s | stack n s}) (fun _ h => h.2.2.le)).to_subtype

noncomputable def A (n : ℕ) := Nat.card (Pile n)
noncomputable def B (n : ℕ) := Nat.card (Comp n)

theorem add (pos : 0<n) : A (n+1)=A n+B n := by
  let e := bijection pos
  let : Finite (Comp n) :=
    Finite.of_injective (fun w => e.symm (.inr w)) (e.symm.injective.comp Sum.inr_injective)
  exact (Nat.card_congr e).trans Nat.card_sum

theorem reid (n : ℕ) (hn : 2≤n) : A n-A (n-1)=B (n-1) := by
  have eq := add (n:=n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤n)] at eq
  omega

#print axioms bijection
#print axioms reid
end Stacks
