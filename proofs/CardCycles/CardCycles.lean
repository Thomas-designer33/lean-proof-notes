/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Colored cards, A360360. A color whose last occurrence is as close
  as possible to the top acts on alternate turns. Removing that color
  halves the period, and the process can also be reversed.
-/
module
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace CardCycles

abbrev Deck := List ℕ
variable {x y i r n p : ℕ} {d l : Deck}

/-- Insert the removed color x. Skip up to and including its last copy,
then skip one more card if possible. With no copy left skip just one. -/
def put (x : ℕ) : Deck → Deck
  | [] => [x]
  | a::t => if x ∈ a::t then a :: put x t else a :: x :: t

def move : Deck → Deck
  | [] => []
  | x::t => put x t

/-- One-based last position, zero if absent. -/
def last (x : ℕ) : Deck → ℕ
  | [] => 0
  | a::t => if x ∈ a::t then last x t+1 else 0

@[simp] theorem put_length (x : ℕ) (d : Deck) : (put x d).length = d.length+1 := by
  induction d with
  | nil => rfl
  | cons a t ih => rw [put]; split <;> simp [ih]

@[simp] theorem length_move (d : Deck) : (move d).length = d.length := by
  cases d <;> simp [move]

@[simp] theorem mem_put (x y : ℕ) (d : Deck) : y ∈ put x d ↔ y = x ∨ y ∈ d := by
  induction d with
  | nil => simp [put]
  | cons a t ih =>
    rw [put]
    split <;> simp only [List.mem_cons,ih] <;> tauto

@[simp] theorem mem_move (y : ℕ) (d : Deck) : y ∈ move d ↔ y ∈ d := by
  cases d <;> simp [move]

theorem last_none (h : x ∉ d) : last x d = 0 := by
  cases d with
  | nil => rfl
  | cons a t => rw [last,ite_eq_right h]

theorem last_mem (h : x ∈ y::d) : last x (y::d) = last x d+1 := by
  rw [last,ite_eq_left h]

@[simp] theorem last_top (x : ℕ) (d : Deck) : last x (x::d) = last x d+1 :=
  last_mem (by simp)

/-- In a nonempty deck the insertion index in the tail is the old
one-based last position. Taking too many entries simply takes the tail
in full, so a bottom match sends the top card to the very bottom. -/
theorem rule (x : ℕ) (t : Deck) :
    move (x::t) = t.take (last x (x::t)) ++ x :: t.drop (last x (x::t)) := by
  rw [move,last_top]
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [put]
    split
    next h => rw [last_mem h,List.take_succ_cons,List.drop_succ_cons,ih]; rfl
    next h => rw [last_none h]; rfl

theorem last_pos (h : x ∈ d) : 0 < last x d := by
  cases d with
  | nil => simp at h
  | cons a t => rw [last_mem h]; omega

theorem last_le (x : ℕ) (d : Deck) : last x d ≤ d.length := by
  induction d with
  | nil => exact le_rfl
  | cons a t ih =>
    rw [last,List.length_cons]
    split <;> omega

theorem inside (h : d[i]? = some x) : i < last x d := by
  induction d generalizing i with
  | nil => simp at h
  | cons a d ih =>
    rw [last_mem (List.mem_of_getElem? h)]
    cases i with
    | zero => omega
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      exact Nat.succ_lt_succ (ih h)

/-- The rotated part of the list, expressed by its entries. -/
theorem before (x : ℕ) (d : Deck) (hi : i ≤ last x d) (hd : i < d.length) :
    (put x d)[i]? = d[i]? := by
  induction d generalizing i with
  | nil => simp at hd
  | cons a d ih =>
    rw [put]
    split
    next hm =>
      cases i with
      | zero => rfl
      | succ i =>
        rw [last_mem hm] at hi
        rw [List.length_cons] at hd
        exact ih (by omega) (by omega)
    next hm =>
      rw [last_none hm] at hi
      rw [show i = 0 by omega]
      rfl

theorem after (x : ℕ) (d : Deck) (hi : last x d+1 < i) :
    (put x d)[i]? = d[i-1]? := by
  induction d generalizing i with
  | nil =>
    cases i with
    | zero => omega
    | succ i => simp [put]
  | cons a d ih =>
    have : i = i-2+2 := by omega
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨_,this⟩
    rw [put]
    split
    next hm =>
      rw [last_mem hm] at hi
      simpa using ih (i := j+1) (by omega)
    next => simp

theorem last_put (x : ℕ) (d : Deck) :
    last x (put x d) = min (last x d+2) (d.length+1) := by
  induction d with
  | nil => simp [put,last]
  | cons a d ih =>
    rw [put]
    split
    next hm =>
      rw [last_mem (by simp : x ∈ a :: put x d),ih,last_mem hm,List.length_cons]
      omega
    next hm =>
      rw [last_mem (by simp : x ∈ a :: x :: d),last_top,last_none hm,
        last_none (by simp at hm; exact hm.2 : x ∉ d),List.length_cons]
      omega

theorem last_other (hxy : y ≠ x) (h : last y d ≤ last x d+1) :
    last y (put x d) = last y d := by
  induction d with
  | nil => simp [put,last,hxy]
  | cons a d ih =>
    rw [put]
    split
    next hx =>
      by_cases hy : y ∈ a::d
      · rw [last_mem (by simpa [hxy] using hy : y ∈ a::put x d),last_mem hy]
        rw [last_mem hx,last_mem hy] at h
        rw [ih (by omega)]
      · rw [last_none hy,last_none (by simpa [hxy] using hy : y ∉ a::put x d)]
    next hx =>
      have hy : y ∉ d := by
        intro he
        have hp := last_pos he
        rw [last_mem (by simp [he] : y ∈ a::d),last_none hx] at h
        omega
      simp [last,hy,hxy,last_none hy]

/-- An adjacent pair followed immediately by a different color. -/
def flaw (x : ℕ) : Deck → ℕ
  | a::b::_ => if a = x ∧ b ≠ x then 1 else 0
  | _ => 0

def flaws : Deck → ℕ
  | [] => 0
  | a::t => flaw a t + flaws t

private theorem front_flaw (hm : x ∈ y::d) : flaw y (put x d) ≤ flaw y d := by
  cases d with
  | nil => simp [put,flaw]
  | cons a d =>
    rw [put]
    split
    next h =>
      cases d with
      | nil =>
        simp at h
        subst a
        simp [flaw,put]
      | cons b d =>
        rw [put]
        split <;> simp [flaw]
    next h =>
      have he : x = y := (List.mem_cons.mp hm).resolve_right h
      subst y
      simp [flaw]

theorem flaws_put (x : ℕ) (d : Deck) : flaws (put x d) ≤ flaws d := by
  induction d with
  | nil => simp [put,flaws,flaw]
  | cons a d ih =>
    rw [put]
    split
    next h =>
      rw [flaws,show flaws (a::d) = flaw a d + flaws d by rfl]
      exact Nat.add_le_add (front_flaw h) ih
    next h =>
      have h₁ : a ≠ x := by intro he; simp [he] at h
      have h₂ : x ∉ d := by intro he; simp [he] at h
      have hz : flaw x d = 0 := by
        cases d with
        | nil => rfl
        | cons b d =>
          have hb : b ≠ x := by intro he; simp [he] at h₂
          cases d <;> simp [flaw,hb]
      have hz' : flaw a (x::d) = 0 := by cases d <;> simp [flaw,Ne.symm h₁]
      rw [flaws,show flaws (x::d) = flaw x d + flaws d by rfl,show flaws (a::d) = flaw a d + flaws d by rfl,hz,hz']
      omega

theorem flaws_move (d : Deck) : flaws (move d) ≤ flaws d := by
  cases d with
  | nil => exact le_rfl
  | cons a d => exact (flaws_put a d).trans (Nat.le_add_left _ _)

/-- Delete the entire color x. -/
def cut (x : ℕ) (d : Deck) := d.filter (· != x)

@[simp] theorem cut_nil (x : ℕ) : cut x [] = [] := rfl
@[simp] theorem cut_top (x : ℕ) (d : Deck) : cut x (x::d) = cut x d := by simp [cut]
@[simp] theorem cut_other (h : y ≠ x) (d : Deck) : cut x (y::d) = y::cut x d := by
  simp [cut,h]

private theorem cut_absent (h : x ∉ d) : cut x d = d := by
  induction d with
  | nil => rfl
  | cons a t ih =>
    rw [List.mem_cons,not_or] at h
    rw [cut_other (Ne.symm h.1),ih h.2]

private theorem cut_le (x : ℕ) (d : Deck) : (cut x d).length ≤ d.length :=
  List.length_filter_le _ _

private theorem cut_lt (h : x ∈ d) : (cut x d).length < d.length := by
  induction d with
  | nil => simp at h
  | cons a t ih =>
    by_cases he : a = x
    · subst a
      rw [cut_top,List.length_cons]
      exact Nat.lt_succ_of_le (cut_le x t)
    · rw [cut_other he,List.length_cons,List.length_cons]
      exact Nat.succ_lt_succ (ih ((List.mem_cons.mp h).resolve_left (Ne.symm he)))

private theorem cut_mem (h : y ≠ x) (hy : y ∈ d) : y ∈ cut x d := by
  simp [cut,h,hy]

theorem cut_self (x : ℕ) (d : Deck) : cut x (put x d) = cut x d := by
  induction d with
  | nil => simp [put]
  | cons a d ih =>
    rw [put]
    by_cases he : a = x
    · subst a; simp [ih]
    · split <;> simp [he,ih]

/-- If the last y is deeper than every x, deleting x commutes with inserting y. -/
theorem commute (hxy : y ≠ x) (h : last x d < last y d) :
    cut x (put y d) = put y (cut x d) := by
  induction d with
  | nil => simp [last] at h
  | cons a d ih =>
    have hy : y ∈ a::d := by
      by_contra hn
      rw [last_none hn] at h
      omega
    rw [put,ite_eq_left hy]
    have core : cut x (put y d) = put y (cut x d) := by
      by_cases hx : x ∈ d
      · rw [last_mem hy,last_mem (by simp [hx] : x ∈ a::d)] at h
        exact ih (by omega)
      · rw [cut_absent hx,cut_absent (by simp [hx,Ne.symm hxy] : x ∉ put y d)]
    by_cases he : a = x
    · subst a; simpa only [cut_top] using core
    · have hm : y ∈ a :: cut x d := by
        rw [← cut_other he]
        exact cut_mem hxy hy
      rw [cut_other he,cut_other he,put,ite_eq_left hm,core]

private theorem reconstruct {a b : Deck} (hc : cut x a = cut x b)
    (hm : ∀ i : ℕ, a[i]? = some x ↔ b[i]? = some x) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y t =>
      have h : y ≠ x := by simpa using (hm 0).not.mp (by simp)
      simp [h] at hc
  | cons y t ih =>
    cases b with
    | nil =>
      have h : y ≠ x := by simpa using (hm 0).not.mpr (by simp)
      simp [h] at hc
    | cons z u =>
      have h : y = x ↔ z = x := by simpa using hm 0
      have ht (i : ℕ) : t[i]? = some x ↔ u[i]? = some x := hm (i+1)
      by_cases he : y = x
      · have hz := h.mp he
        rw [he,hz,cut_top,cut_top] at hc
        rw [he,hz,ih hc ht]
      · rw [cut_other he,cut_other (mt h.mpr he),List.cons.injEq] at hc
        rw [hc.1,ih hc.2 ht]

private theorem last_at (h : x ∈ d) : d[last x d-1]? = some x := by
  induction d with
  | nil => simp at h
  | cons a t ih =>
    rw [last_mem h,Nat.add_sub_cancel]
    by_cases ht : x ∈ t
    · have he := last_pos ht
      have hi := ih ht
      rw [show last x t = (last x t-1)+1 by omega,List.getElem?_cons_succ]
      exact hi
    · have ha := (List.mem_cons.mp h).resolve_right ht
      rw [last_none ht,ha]
      rfl

private theorem last_unique (hx : x ∈ d) (hy : y ∈ d) (he : last x d = last y d) :
    x = y := by
  have h := last_at hx
  rw [he,last_at hy] at h
  exact (Option.some.inj h).symm

private theorem monochrome (h : ∀ y ∈ d, y = x) : put x d = x::d := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    have ha := h a (by simp)
    subst a
    rw [put,ite_eq_left (by simp),ih (fun y hy => h y (by simp [hy]))]

def walk (d : Deck) : ℕ → Deck
  | 0 => d
  | t+1 => move (walk d t)

@[simp] theorem walk_zero (d : Deck) : walk d 0 = d := rfl

theorem walk_add (d : Deck) (i j : ℕ) : walk d (i+j) = walk (walk d i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change move (walk d (i+j)) = move (walk (walk d i) j)
    rw [ih]

theorem walk_step (d : Deck) (i : ℕ) : walk d (i+1) = walk (move d) i := by
  rw [add_comm,walk_add]
  rfl

@[simp] theorem walk_length (d : Deck) (i : ℕ) : (walk d i).length = d.length := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walk,length_move,ih]

theorem walk_flaws (d : Deck) (i : ℕ) : flaws (walk d i) ≤ flaws d := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (flaws_move _).trans ih

/-- A cycle has least positive period p. -/
structure Cycle (d : Deck) (p : ℕ) : Prop where
  pos : 0 < p
  back : walk d p = d
  least : ∀ i, 0 < i → i < p → walk d i ≠ d

theorem Cycle.step (c : Cycle d p) : Cycle (move d) p := by
  have hp := c.pos
  refine ⟨hp,?_,?_⟩
  · rw [← walk_step,walk,c.back]
  intro i hi hl he
  apply c.least i hi hl
  calc
    walk d i = walk d (p+i) := by rw [walk_add,c.back]
    _ = walk (walk (move d) i) (p-1) := by
      rw [← walk_step,← walk_add,show i+1+(p-1) = p+i by omega]
    _ = d := by rw [he,← walk_step,Nat.sub_add_cancel hp,c.back]

theorem Cycle.shift (c : Cycle d p) (i : ℕ) : Cycle (walk d i) p := by
  induction i with
  | zero => exact c
  | succ i ih => exact ih.step

theorem Cycle.forbid (c : Cycle (x::x::y::l) p) : y = x := by
  by_contra h
  have hp := c.pos
  have hs := walk_flaws (move (x::x::y::l)) (p-1)
  rw [← walk_step,Nat.sub_add_cancel hp,c.back] at hs
  have he := flaws_put x (x::y::l)
  change flaws (x::x::y::l) ≤ flaws (put x (x::y::l)) at hs
  rw [flaws,flaw,ite_eq_left ⟨rfl,h⟩] at hs
  omega

private theorem pair_forever (c : Cycle (x::x::l) p) (i : ℕ) :
    ∃ t, walk (x::x::l) i = x::x::t := by
  induction i with
  | zero => exact ⟨l,rfl⟩
  | succ i ih =>
    obtain ⟨t,ht⟩ := ih
    have hc := c.shift i
    rw [ht] at hc
    rw [walk,ht,move,put,ite_eq_left (by simp)]
    cases t with
    | nil => exact ⟨[],rfl⟩
    | cons y t =>
      have h := hc.forbid
      subst y
      rw [put,ite_eq_left (by simp)]
      exact ⟨_,rfl⟩

/-- A uniform lower bound on all last positions throughout the orbit. -/
def Floor (d : Deck) (r : ℕ) := ∀ i x, x ∈ walk d i → r ≤ last x (walk d i)

theorem Floor.shift (h : Floor d r) (i : ℕ) : Floor (walk d i) r := by
  intro j x
  rw [← walk_add]
  exact h _ x

theorem Floor.now (h : Floor d r) (hx : x ∈ d) : r ≤ last x d := h 0 x hx

theorem Floor.step (h : Floor d r) : Floor (move d) r := h.shift 1

/-- A color realizing this minimum has to be on top, or it would move
one place up and contradict minimality. -/
theorem Floor.head (h : Floor d r) (hx : x ∈ d) (he : last x d = r) :
    ∃ t, d = x::t := by
  cases d with
  | nil => simp at hx
  | cons a t =>
    by_cases ha : a = x
    · exact ⟨_,by rw [ha]⟩
    have hv := h.now (by simp : a ∈ a::t)
    have hn := h.step.now ((mem_move x _).mpr hx)
    rw [last_mem hx] at he
    rw [last_top] at hv
    rw [move,last_other (Ne.symm ha) (by omega)] at hn
    omega

/-- The first r+1 cards are exactly the next r+1 top colors. -/
theorem Floor.front (h : Floor d r) (hd : r < d.length) (hi : i ≤ r) :
    d[i]? = (walk d i)[0]? := by
  induction i generalizing d with
  | zero => rfl
  | succ i ih =>
    cases d with
    | nil => simp at hd
    | cons a t =>
      have hv := h.now (by simp : a ∈ a::t)
      rw [last_top] at hv
      rw [List.length_cons] at hd
      rw [walk_step,← ih h.step (by rwa [length_move,List.length_cons]) (by omega)]
      exact (before a t (by omega) (by omega)).symm

/-- A state realizing the global minimum, with a card beyond it. -/
structure Anchor (d : Deck) (p r x : ℕ) : Prop where
  cyc : Cycle d p
  bound : Floor d r
  mem : x ∈ d
  eq : last x d = r
  short : r < d.length

theorem Cycle.minimum (c : Cycle d p) (hp : 1 < p) :
    ∃ i r x, Anchor (walk d i) p r x := by
  classical
  have hm : move d ≠ d := c.least 1 (by omega) hp
  have hex : ∃ x, x ∈ d ∧ last x d < d.length := by
    cases d with
    | nil => exact (hm rfl).elim
    | cons a t =>
      by_contra! h
      have ha : a ∈ a::t := by simp
      have he (x : ℕ) (hx : x ∈ a::t) : last x (a::t) = (a::t).length :=
        le_antisymm (last_le _ _) (h _ hx)
      apply hm
      exact monochrome fun y hy => last_unique (by simp [hy] : y ∈ a::t) ha
        ((he y (by simp [hy])).trans (he a ha).symm)
  obtain ⟨a,ha,hl⟩ := hex
  have hex' : ∃ b, ∃ i x, x ∈ walk d i ∧ last x (walk d i) = b :=
    ⟨_,0,a,ha,rfl⟩
  let r := Nat.find hex'
  have h : Floor d r := fun i x hx => Nat.find_min' hex' ⟨i,x,hx,rfl⟩
  obtain ⟨i,x,hx,he⟩ := Nat.find_spec hex'
  exact ⟨i,r,x,c.shift i,h.shift i,hx,he,by rw [walk_length]; exact (h.now ha).trans_lt hl⟩

namespace Anchor

theorem top (A : Anchor d p r x) : ∃ t, d = x::t :=
  A.bound.head A.mem A.eq

theorem zero (A : Anchor d p r x) : d[0]? = some x := by
  obtain ⟨t,rfl⟩ := A.top
  rfl

theorem other (A : Anchor d p r x) : (move d)[0]? ≠ some x := by
  intro h
  have h₁ : 1 ≤ r := A.eq ▸ last_pos A.mem
  have he := A.bound.front A.short h₁
  change d[1]? = (move d)[0]? at he
  rw [h] at he
  obtain ⟨t,rfl⟩ := A.top
  cases t with
  | nil => simp at he
  | cons b t =>
    have hb : b = x := Option.some.inj he
    subst b
    obtain ⟨u,hu⟩ := pair_forever A.cyc r
    have hi := A.bound.front A.short le_rfl
    rw [hu] at hi
    exact (inside (show (x::x::t)[r]? = some x from hi)).ne A.eq.symm

theorem next_last (A : Anchor d p r x) : last x (move d) = r+1 := by
  obtain ⟨t,rfl⟩ := A.top
  have h := A.eq
  have hh := A.short
  rw [List.length_cons] at hh
  rw [last_top] at h
  rw [move,last_put]
  omega

theorem next_top (A : Anchor d p r x) : ∃ y l, move d = y::l ∧ y ≠ x := by
  have hn := A.other
  have hd := A.short
  rw [← length_move d] at hd
  cases e : move d with
  | nil => rw [e] at hd; simp at hd
  | cons y l =>
    rw [e] at hn
    exact ⟨y,l,rfl,fun h => hn (by rw [h]; rfl)⟩

theorem two (A : Anchor d p r x) : Anchor (move (move d)) p r x := by
  refine ⟨A.cyc.step.step,A.bound.step.step,by simpa using A.mem,?_,
    by simpa using A.short⟩
  obtain ⟨y,l,he,hne⟩ := A.next_top
  have hl := A.next_last
  have hm := (mem_move x _).mpr A.mem
  have hb := A.bound.step
  rw [he] at hl hm hb ⊢
  have hy := hb.now (by simp : y ∈ y::l)
  rw [last_mem hm] at hl
  rw [last_top] at hy
  rw [move,last_other (Ne.symm hne) (by omega)]
  omega

theorem even (A : Anchor d p r x) (i : ℕ) : Anchor (walk d (2*i)) p r x := by
  induction i with
  | zero => simpa using A
  | succ i ih =>
    rw [Nat.mul_succ,walk_add]
    exact ih.two

theorem odd (A : Anchor d p r x) (i : ℕ) :
    (walk d (2*i+1))[0]? ≠ some x := (A.even i).other

theorem parity (A : Anchor d p r x) : ∃ q, p = 2*q := by
  have hh := A.cyc.back
  have hm := Nat.mod_add_div p 2
  have ht := Nat.mod_lt p (by omega : 0 < 2)
  refine ⟨p/2,?_⟩
  by_contra hn
  have h := A.odd (p/2)
  rw [show 2*(p/2)+1 = p by omega,hh,A.zero] at h
  contradiction

private theorem splitIndex (i : ℕ) : ∃ j, i = 2*j ∨ i = 2*j+1 := by
  exact ⟨i/2,by omega⟩

/-- The positions of all copies of x are determined by r alone. -/
theorem pattern (A : Anchor d p r x) (i : ℕ) :
    d[i]? = some x ↔ i ≤ r ∧ ∃ j, i = 2*j := by
  by_cases hi : i ≤ r
  · rw [A.bound.front A.short hi]
    constructor
    · intro he
      obtain ⟨j,h|h⟩ := splitIndex i
      · exact ⟨hi,j,h⟩
      · rw [h] at he
        exact (A.odd j he).elim
    · rintro ⟨_,j,rfl⟩
      exact (A.even j).zero
  · constructor
    · intro h
      have := inside h
      rw [A.eq] at this
      omega
    · exact fun h => (hi h.1).elim

private theorem unturned (A : Anchor d p r x) (hi : r < i) :
    (move d)[i]? = d[i]? := by
  obtain ⟨t,rfl⟩ := A.top
  have hv := A.eq
  rw [last_top] at hv
  rw [move,after _ _ (by omega)]
  cases i with
  | zero => omega
  | succ i => simp

/-- Two different colors attaining the minimum on successive turns
force a period of at most two. -/
private theorem both (A : Anchor d p r x) (B : Anchor (move d) p r y) :
    move (move d) = d := by
  apply List.ext_getElem?
  intro i
  rcases le_or_gt i r with hi|hi
  · have H := A.two
    rw [H.bound.front H.short hi,A.bound.front A.short hi]
    obtain ⟨j,rfl|rfl⟩ := splitIndex i
    · rw [(H.even j).zero,(A.even j).zero]
    · rw [walk_step,walk_step d,(B.two.even j).zero,(B.even j).zero]
  · rw [B.unturned hi,A.unturned hi]

theorem deeper (A : Anchor d p r x) (hp : 2 < p) :
    ∃ y t, move d = y::t ∧ y ≠ x ∧ last x t < last y t := by
  obtain ⟨y,t,he,hne⟩ := A.next_top
  refine ⟨y,t,he,hne,?_⟩
  have hy : y ∈ move d := by rw [he]; simp
  have hx := (mem_move x _).mpr A.mem
  have hlow := A.bound.step.now hy
  have h₂ : last y (move d) ≠ r := by
    intro hr
    have B : Anchor (move d) p r y :=
      ⟨A.cyc.step,A.bound.step,hy,hr,by simpa using A.short⟩
    exact A.cyc.least 2 (by omega) hp (A.both B)
  have h₃ : last y (move d) ≠ last x (move d) := fun h =>
    hne (last_unique hy hx h)
  have hh := A.next_last
  have high : last x (move d) < last y (move d) := by omega
  rw [he] at hx high
  rw [last_mem hx,last_top] at high
  omega

theorem skip (A : Anchor d p r x) : cut x (move d) = cut x d := by
  obtain ⟨t,rfl⟩ := A.top
  rw [move,cut_top,cut_self]

theorem reduced (A : Anchor d p r x) (hp : 2 < p) :
    cut x (move (move d)) = move (cut x d) := by
  obtain ⟨y,t,he,hne,hgt⟩ := A.deeper hp
  rw [← A.skip,he,cut_other hne,move,move,commute hne hgt]

theorem project (A : Anchor d p r x) (hp : 2 < p) (i : ℕ) :
    walk (cut x d) i = cut x (walk d (2*i)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk,ih,Nat.mul_succ,walk_add]
    exact ((A.even i).reduced hp).symm

theorem lift_eq (A : Anchor d p r x) {e : Deck} (B : Anchor e p r x)
    (hc : cut x d = cut x e) : d = e := by
  apply reconstruct hc
  intro i
  rw [A.pattern,B.pattern]

/-- This is an equality of least periods, even with inactive colors in the deck. -/
theorem halve (A : Anchor d p r x) (hp : 2 < p) {q : ℕ} (he : p = 2*q) :
    Cycle (cut x d) q := by
  refine ⟨by omega,?_,?_⟩
  · rw [A.project hp,← he,A.cyc.back]
  · intro i hi hj h
    rw [A.project hp] at h
    exact A.cyc.least (2*i) (by omega) (by omega) ((A.even i).lift_eq A h)

end Anchor

/-- Every color that takes a turn has at least two copies. -/
def Repeated (d : Deck) : Prop :=
  ∀ i, ∃ y t, walk d i = y::t ∧ y ∈ t

theorem Repeated.shift (h : Repeated d) (j : ℕ) : Repeated (walk d j) := by
  intro i
  rw [← walk_add]
  exact h _

theorem Anchor.repeated (A : Anchor d p r x) (hp : 2 < p) : Repeated (cut x d) := by
  intro i
  have B := A.even i
  obtain ⟨y,t,he,hne,hgt⟩ := B.deeper hp
  have hy : y ∈ t := by
    by_contra hn
    rw [last_none hn] at hgt
    omega
  rw [A.project hp,← B.skip,he,cut_other hne]
  exact ⟨_,_,rfl,cut_mem hne hy⟩

theorem Anchor.shrink (A : Anchor d p r x) (hd : Repeated d) :
    (cut x d).length + 2 ≤ d.length := by
  obtain ⟨y,t,he,hy⟩ := hd 0
  rw [walk_zero] at he
  obtain ⟨l,rfl⟩ := A.top
  obtain ⟨rfl,rfl⟩ := List.cons.inj he
  rw [cut_top,List.length_cons]
  have := cut_lt hy
  omega

theorem Anchor.base (A : Anchor d p r x) (hd : Repeated d) : 4 ≤ d.length := by
  have h₁ := A.shrink hd
  obtain ⟨y,t,he,hy⟩ := hd 1
  change move d = y::t at he
  have hne : y ≠ x := by
    intro h
    apply A.other
    rw [he,h]
    rfl
  have hc := cut_mem hne hy
  have hp : 0 < (cut x t).length := List.length_pos_of_mem hc
  rw [← A.skip,he,cut_other hne,List.length_cons] at h₁
  omega

/-- A nontrivial cycle with no active singletons pays at least two cards
per doubling, including four cards for a cycle of length two. -/
theorem classify (c : Cycle d p) :
    ∃ k : ℕ, p = 2^k ∧ (0 < k → 2 ≤ d.length) ∧
      (1 < k → 2*k+1 ≤ d.length) ∧ (0 < k → Repeated d → 2*k+2 ≤ d.length) := by
  induction p using Nat.strong_induction_on generalizing d with
  | ind p ih =>
    have hp := c.pos
    by_cases hc : 1 < p
    · obtain ⟨i,r,x,A⟩ := c.minimum hc
      have hn : 2 ≤ d.length := by
        have hx := last_pos A.mem
        rw [A.eq] at hx
        have hh := A.short
        rw [walk_length] at hh
        omega
      by_cases hbig : 2 < p
      · obtain ⟨q,hq⟩ := A.parity
        have B := A.halve hbig hq
        obtain ⟨k,he,_,_,hcost⟩ := ih q (by omega) B
        have hk : 0 < k := by
          by_contra! hl
          rw [show k = 0 by omega,pow_zero] at he
          omega
        have hl := hcost hk (A.repeated hbig)
        refine ⟨k+1,by rw [pow_succ,← he,mul_comm,hq],fun _ => hn,?_,?_⟩
        · intro _
          have h := cut_lt A.mem
          rw [walk_length] at h
          omega
        · intro _ h
          have hs := A.shrink (h.shift i)
          rw [walk_length] at hs
          omega
      · refine ⟨1,by rw [pow_one]; omega,fun _ => hn,by omega,?_⟩
        intro _ h
        have hb := A.base (h.shift i)
        rwa [walk_length] at hb
    · exact ⟨0,by rw [pow_zero]; omega,by omega,by omega,by omega⟩

def maximumPeriod (n : ℕ) := if n = 2 then 2 else 2^((n-1)/2)

theorem upper (c : Cycle d p) : p ≤ maximumPeriod d.length := by
  obtain ⟨k,rfl,h₁,h₂,_⟩ := classify c
  unfold maximumPeriod
  split
  next h =>
    have hl : k ≤ 1 := by omega
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hl
    simpa using this
  next => exact Nat.pow_le_pow_right (by omega) (by omega)

@[simp] theorem walk_mem (x : ℕ) (d : Deck) (i : ℕ) : x ∈ walk d i ↔ x ∈ d := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walk,mem_move,ih]

/-- With fixed positions and a finite palette every trajectory reaches a cycle. -/
theorem eventual (d : Deck) : ∃ j p, Cycle (walk d j) p := by
  classical
  let f (t : ℕ) (i : Fin d.length) : ↥d.toFinset :=
    ⟨(walk d t)[i.val]'(by rw [walk_length]; exact i.isLt),
      List.mem_toFinset.mpr ((walk_mem _ _ _).mp (List.getElem_mem _))⟩
  have h : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases hne.lt_or_gt with hi|hi
    · exact ⟨i,j,hi,he⟩
    · exact ⟨j,i,hi,he.symm⟩
  obtain ⟨i,j,hij,he⟩ := h
  have hh : walk d i = walk d j := by
    apply List.ext_getElem
    · simp
    intro k h₁ _
    rw [walk_length] at h₁
    exact congrArg Subtype.val (congrFun he ⟨k,h₁⟩)
  have hex : ∃ p, 0 < p ∧ walk (walk d i) p = walk d i := by
    refine ⟨j-i,by omega,?_⟩
    rw [← walk_add, Nat.add_sub_of_le hij.le,hh]
  exact ⟨i,Nat.find hex,(Nat.find_spec hex).1,(Nat.find_spec hex).2,
    fun k hk hl he => Nat.find_min hex hl ⟨hk,he⟩⟩

private theorem fresh (d : Deck) : ∃ x, x ∉ d := by
  obtain ⟨x,hx⟩ := Finset.exists_nat_subset_range d.toFinset
  exact ⟨x,fun h => (Nat.lt_irrefl x) (Finset.mem_range.mp (hx (List.mem_toFinset.mpr h)))⟩

/-- A general period-doubling construction. -/
structure Double (d : Deck) (f : Deck → Deck) (x : ℕ) : Prop where
  inj : Function.Injective f
  even : ∀ i, (f (walk d i))[0]? = some x
  odd : ∀ i, (move (f (walk d i)))[0]? ≠ some x
  sim : ∀ i, move (move (f (walk d i))) = f (move (walk d i))

theorem Double.play {f : Deck → Deck} (c : Double d f x) (i : ℕ) :
    walk (f d) (2*i) = f (walk d i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,walk_add,ih]
    exact c.sim i

theorem Double.cycle {f : Deck → Deck} (H : Double d f x) (c : Cycle d p) :
    Cycle (f d) (2*p) := by
  have hp := c.pos
  refine ⟨by omega,by rw [H.play,c.back],?_⟩
  intro i hi hu he
  obtain ⟨j,rfl|rfl⟩ := Anchor.splitIndex i
  · rw [H.play] at he
    exact c.least j (by omega) (by omega) (H.inj he)
  · rw [walk,H.play] at he
    have hh := H.odd j
    rw [he] at hh
    exact hh (H.even 0)

/-- Insert one new singleton on top. -/
theorem single (hx : x ∉ d) (hd : Repeated d) : Double d (List.cons x) x := by
  have hs (i : ℕ) : (move (x::walk d i))[0]? ≠ some x ∧
      move (move (x::walk d i)) = x::move (walk d i) := by
    obtain ⟨a,t,he,ha⟩ := hd i
    have hn : x ∉ walk d i := by simpa using hx
    rw [he] at hn ⊢
    have hne : a ≠ x := by intro h; apply hn; simp [h]
    rw [move,put,ite_eq_right hn]
    exact ⟨by simp [hne],by simp [move,put,ha]⟩
  exact ⟨fun _ _ h => (List.cons.inj h).2,fun _ => rfl,fun i => (hs i).1,fun i => (hs i).2⟩

def spaced (d : Deck) : Prop := ∃ a b t, d = a::b::t ∧ a ∈ t
def Regular (d : Deck) : Prop := ∀ i, spaced (walk d i)

theorem Regular.repeated (hr : Regular d) : Repeated d := by
  intro i
  obtain ⟨a,b,t,he,ha⟩ := hr i
  exact ⟨a,b::t,he,by simp [ha]⟩

/-- Two copies of a fresh color go into positions one and three. -/
def splice (x : ℕ) : Deck → Deck
  | [] => []
  | a::t => x::a::x::t

private theorem splice_inj (x : ℕ) : Function.Injective (splice x) := by
  intro a b
  cases a <;> cases b <;> simp [splice]

private theorem splice_step (hx : x ∉ d) (hs : spaced d) :
    (splice x d)[0]? = some x ∧ (move (splice x d))[0]? ≠ some x ∧
    move (move (splice x d)) = splice x (move d) ∧
    spaced (splice x d) ∧ spaced (move (splice x d)) := by
  obtain ⟨a,b,t,rfl,ha⟩ := hs
  have hne : a ≠ x := by intro h; apply hx; simp [h]
  have hz : x ∉ b::t := by intro h; apply hx; exact List.mem_cons_of_mem _ h
  have e : move (splice x (a::b::t)) = a::x::b::x::t := by
    rw [splice,move,put,ite_eq_left (by simp),put,ite_eq_left (by simp),put,ite_eq_right hz]
  rw [e]
  refine ⟨rfl,by simp [hne],?_,⟨x,a,x::b::t,rfl,by simp⟩,⟨a,x,b::x::t,rfl,by simp [ha]⟩⟩
  simp [move,put,ha,splice]

theorem double_pair (hx : x ∉ d) (hr : Regular d) :
    Double d (splice x) x ∧ Regular (splice x d) := by
  have hs (i : ℕ) := splice_step (by simpa using hx : x ∉ walk d i) (hr i)
  have H : Double d (splice x) x := ⟨splice_inj x,fun i => (hs i).1,
    fun i => (hs i).2.1,fun i => (hs i).2.2.1⟩
  refine ⟨H,?_⟩
  intro i
  obtain ⟨j,rfl|rfl⟩ := Anchor.splitIndex i
  · rw [H.play]
    exact (hs j).2.2.2.1
  · rw [walk,H.play]
    exact (hs j).2.2.2.2

private theorem paired (h : x ≠ y) (hx : x ∉ l) :
    move (x::y::x::y::l) = y::x::y::x::l := by
  simp [move,put,h,hx]

private theorem two_cycle {a b : Deck} (h₁ : move a = b) (h₂ : move b = a) (h : b ≠ a) :
    Cycle a 2 := by
  refine ⟨by omega,show move (move a) = a by rw [h₁,h₂],?_⟩
  intro i hi hl
  rw [show i = 1 by omega]
  change move a ≠ a
  rwa [h₁]

/-- A suffix with none of the two active colors can be arbitrarily long. -/
private theorem seed (h : x ≠ y) (hx : x ∉ l) (hy : y ∉ l) :
    Cycle (x::y::x::y::l) 2 ∧ Regular (x::y::x::y::l) := by
  have hc := two_cycle (paired h hx) (paired h.symm hy) (by simp [h.symm])
  refine ⟨hc,?_⟩
  intro i
  have ht : walk (x::y::x::y::l) i = x::y::x::y::l ∨
      walk (x::y::x::y::l) i = y::x::y::x::l := by
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [walk]
      rcases ih with h₀|h₀
      · exact Or.inr (by rw [h₀,paired h hx])
      · exact Or.inl (by rw [h₀,paired h.symm hy])
  rcases ht with ht|ht <;> rw [ht] <;> exact ⟨_,_,_,rfl,by simp⟩

private theorem colors (l : Deck) : ∃ x y, x ≠ y ∧ x ∉ l ∧ y ∉ l := by
  obtain ⟨y,hy⟩ := fresh l
  obtain ⟨x,hx⟩ := fresh (y::l)
  rw [List.mem_cons,not_or] at hx
  exact ⟨x,y,hx.1,hx.2,hy⟩

private theorem build (k j : ℕ) : ∃ d : Deck,
    d.length = 2*k+4+j ∧ Regular d ∧ Cycle d (2^(k+1)) := by
  induction k with
  | zero =>
    let l := List.replicate j 0
    obtain ⟨x,y,h,hx,hy⟩ := colors l
    obtain ⟨hc,hr⟩ := seed h hx hy
    exact ⟨_,by simp [l]; omega,hr,by simpa using hc⟩
  | succ k ih =>
    obtain ⟨d,hl,hr,hc⟩ := ih
    obtain ⟨x,hx⟩ := fresh d
    obtain ⟨hs,hr'⟩ := double_pair hx hr
    refine ⟨splice x d,?_,hr',?_⟩
    · cases d with
      | nil => simp at hl; omega
      | cons a t =>
        simp only [splice,List.length_cons] at hl ⊢
        omega
    · rw [pow_succ,mul_comm]
      exact hs.cycle hc

def Realizes (n p : ℕ) := ∃ d : Deck, d.length = n ∧ Cycle d p

private theorem fixed (n : ℕ) : Realizes n 1 := by
  let d := List.replicate n 0
  have hh : move d = d := by
    unfold d
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.replicate_succ,move]
      apply monochrome
      intro y hy
      exact (List.mem_replicate.mp hy).2
  exact ⟨d,by simp [d],by omega,hh,by intro i hi hl; omega⟩

private theorem swap (hn : 2 ≤ n) : Realizes n 2 := by
  let l := List.replicate (n-2) 0
  obtain ⟨x,y,h,hx,hy⟩ := colors l
  have h₁ : move (x::y::l) = y::x::l := by simp [move,put,h,hx]
  have h₂ : move (y::x::l) = x::y::l := by simp [move,put,h.symm,hy]
  exact ⟨_,by simp [l]; omega,two_cycle h₁ h₂ (by simp [h.symm])⟩

theorem realizable {k : ℕ} (h₁ : 0 < k → 2 ≤ n) (h₂ : 1 < k → 2*k+1 ≤ n) :
    Realizes n (2^k) := by
  by_cases hk : 1 < k
  · obtain ⟨d,hl,hr,hc⟩ := build (k-2) (n-(2*k+1))
    obtain ⟨x,hx⟩ := fresh d
    have H := (single hx hr.repeated).cycle hc
    rw [mul_comm,← pow_succ,show k-2+1+1 = k by omega] at H
    exact ⟨_,by rw [List.length_cons]; omega,H⟩
  · rcases (show k = 0 ∨ k = 1 by omega) with he|he
    · rw [he,pow_zero]; exact fixed n
    · rw [he,pow_one]; exact swap (h₁ (by omega))

/-- All possible periods, including the exceptional deck length two. -/
theorem spectrum (n p : ℕ) :
    Realizes n p ↔ ∃ k : ℕ, p = 2^k ∧ (0 < k → 2 ≤ n) ∧ (1 < k → 2*k+1 ≤ n) := by
  constructor
  · rintro ⟨d,rfl,c⟩
    obtain ⟨k,he,h₁,h₂,_⟩ := classify c
    exact ⟨k,he,h₁,h₂⟩
  · rintro ⟨k,rfl,h₁,h₂⟩
    exact realizable h₁ h₂

theorem maximum (n : ℕ) :
    Realizes n (maximumPeriod n) ∧
      ∀ (d : Deck) (j p : ℕ), d.length = n → Cycle (walk d j) p → p ≤ maximumPeriod n := by
  constructor
  · unfold maximumPeriod
    split
    · exact swap (by omega)
    · exact realizable (by omega) (by omega)
  · intro d j p hd hc
    simpa only [walk_length,hd] using upper hc

/-- Each initial deck determines just one eventual least period. -/
theorem unique_period (d : Deck) : ∃! p, ∃ i, Cycle (walk d i) p := by
  obtain ⟨i,p,hp⟩ := eventual d
  refine ⟨p,⟨i,hp⟩,?_⟩
  rintro q ⟨j,hq⟩
  have hi := hp.shift j
  have hj := hq.shift i
  rw [← walk_add] at hi
  rw [← walk_add,add_comm j i] at hj
  rcases lt_trichotomy q p with h|h|h
  · exact (hi.least q hj.pos h hj.back).elim
  · exact h
  · exact (hj.least p hi.pos h hi.back).elim

#print axioms rule
#print axioms unique_period
#print axioms eventual
#print axioms Anchor.halve
#print axioms classify
#print axioms Double.cycle
#print axioms spectrum
#print axioms maximum

end CardCycles
end
