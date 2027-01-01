/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A352833 (second conjecture) and A300788.
  Two encodings of the same pair of weakly decreasing lists:
  remove a rectangle from an ordinary partition, or remove a staircase
  from a strict partition and separate odd and even entries.
-/
module
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace StaircaseBalance
open List

abbrev Rows := List ℕ
abbrev Weak (l : Rows) := l.Pairwise (· ≥ ·)
abbrev Pos (l : Rows) := ∀ x ∈ l, 0 < x
abbrev Strict (l : Rows) := l.Pairwise (· > ·)

/-- A fixed point uses positions starting at 1. -/
def Hit (l : Rows) := ∃ p q : Rows, l = p ++ (p.length+1)::q

/-- Odd-position even parts minus even-position even parts. -/
def balance : Rows → ℤ
  | [] => 0
  | x :: xs => (if x%2=0 then 1 else 0) - balance xs

abbrev Ordinary (n b : ℕ) :=
  {l : Rows // Weak l ∧ Pos l ∧ l.sum = n ∧ (Hit l ↔ b=1)}

abbrev Balanced (t : ℕ) :=
  {l : Rows // Strict l ∧ Pos l ∧ balance l = 0 ∧ l.sum = t}

/-- Two weak rows of lengths d+b and d, where b is 0 or 1.
Zeros are retained. -/
structure Code (n b : ℕ) where
  a : Rows
  c : Rows
  wa : Weak a
  wc : Weak c
  len : a.length = c.length + b
  wt : n = (c.length+1)*a.length + a.sum + c.sum

variable {l p q a c : Rows} {n t b : ℕ}

/-! The lower part of the ordinary partition is given by column heights. -/

def cols : Rows → Rows
  | [] => []
  | x :: xs => ((cols xs).map (·+1)) ++ replicate (x-xs.headD 0) 1

theorem cols_info (h : Weak a) :
    Weak (cols a) ∧ Pos (cols a) ∧ (∀ y ∈ cols a, y ≤ a.length) ∧
    (cols a).length = a.headD 0 ∧ (cols a).sum = a.sum := by
  induction a with
  | nil => simp [cols,Weak,Pos]
  | cons x xs ih =>
    obtain ⟨hx,hw⟩ := pairwise_cons.mp h
    obtain ⟨hu,hp,hm,hl,hs⟩ := ih hw
    have hh : xs.headD 0 ≤ x := by
      cases xs with
      | nil => simp
      | cons y ys => exact hx y (by simp)
    have hsum (ys : Rows) : (ys.map (·+1)).sum = ys.sum + ys.length := by
      induction ys with
      | nil => simp
      | cons z zs ih => simp only [map_cons,sum_cons,length_cons,ih]; omega
    rw [cols]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [Weak,pairwise_append]
      refine ⟨?_,?_,?_⟩
      · rw [pairwise_map]
        exact hu.imp (by intro i j hij; omega)
      · exact pairwise_replicate.mpr (Or.inr le_rfl)
      · intro i hi j hj
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hi
        have := (mem_replicate.mp hj).2
        omega
    · intro y hy
      rcases mem_append.mp hy with hy|hy
      · obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
        omega
      · have := (mem_replicate.mp hy).2
        omega
    · intro y hy
      rw [length_cons]
      rcases mem_append.mp hy with hy|hy
      · obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
        exact Nat.succ_le_succ (hm z hz)
      · have := (mem_replicate.mp hy).2
        omega
    · simp only [length_append,length_map,length_replicate,hl,headD_cons]
      omega
    · simp only [sum_append,hsum,hs,hl,sum_replicate,smul_eq_mul,mul_one,sum_cons]
      omega


private def shave (l : Rows) := (l.filter (fun x => 1 < x)).map (·-1)

private theorem shave_eq (xs : Rows) (hp : Pos xs) (k : ℕ) :
    shave (xs.map (·+1) ++ replicate k 1) = xs := by
  induction xs with
  | nil => simp [shave]
  | cons x xs ih =>
    have hx : 0 < x := hp x (by simp)
    have hp' : Pos xs := fun i hi => hp i (mem_cons_of_mem _ hi)
    simpa [shave,hx] using congrArg (List.cons x) (ih hp')

theorem cols_inj (ha : Weak a) (hc : Weak c) (hl : a.length = c.length)
    (he : cols a = cols c) : a = c := by
  induction a generalizing c with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases c with
    | nil => simp at hl
    | cons y ys =>
      have h₁ := (cols_info ha).2.2.2.1
      have h₂ := (cols_info hc).2.2.2.1
      rw [he,headD_cons] at h₁
      rw [headD_cons] at h₂
      have hx := (pairwise_cons.mp ha).2
      have hy := (pairwise_cons.mp hc).2
      have ht := congrArg shave he
      rw [cols,cols,shave_eq _ (cols_info hx).2.1,shave_eq _ (cols_info hy).2.1] at ht
      rw [ih hx hy (by simpa using hl) ht,h₁.symm,h₂]

private theorem split_ones (hw : Weak l) (hp : Pos l) :
    ∃ ys : Rows, ∃ k : ℕ, Weak ys ∧ Pos ys ∧ l = ys.map (·+1) ++ replicate k 1 := by
  induction l with
  | nil => exact ⟨[],0,by simp [Weak,Pos]⟩
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := pairwise_cons.mp hw
    obtain ⟨ys,k,hy,hp',he⟩ := ih hxs (fun j hj => hp j (mem_cons_of_mem _ hj))
    have he' (z : ℕ) (hz : z ∈ ys) : z+1 ≤ x := by
      apply hx
      rw [he]
      exact mem_append_left _ (mem_map_of_mem hz)
    by_cases ht : 1 < x
    · refine ⟨(x-1)::ys,k,pairwise_cons.mpr ⟨fun z hz => ?_,hy⟩,?_,?_⟩
      · have := he' z hz
        omega
      · intro i hi
        rcases mem_cons.mp hi with rfl|h
        · omega
        exact hp' i h
      · simp [Nat.sub_add_cancel ht.le,he]
    · have ho : x = 1 := by have := hp x (by simp); omega
      have hy0 : ys = [] := by
        by_contra hem
        obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil ys hem
        have := he' z hz
        have := hp' z hz
        omega
      exact ⟨[],k+1,by simp [Weak,Pos,ho,he,hy0,replicate_succ]⟩

theorem cols_onto (d : ℕ) (hw : Weak l) (hp : Pos l) (hb : ∀ y ∈ l, y ≤ d) :
    ∃ a : Rows, Weak a ∧ a.length = d ∧ cols a = l := by
  induction d generalizing l with
  | zero =>
    cases l with
    | nil => exact ⟨[],by simp [Weak,cols]⟩
    | cons x xs => exact False.elim ((hp x (by simp)).not_ge (hb x (by simp)))
  | succ d ih =>
    obtain ⟨ys,k,hy,hp',he⟩ := split_ones hw hp
    have hb' : ∀ y ∈ ys, y ≤ d := by
      intro y hy'
      apply Nat.le_of_succ_le_succ
      apply hb
      rw [he]
      exact mem_append_left _ (mem_map_of_mem hy')
    obtain ⟨xs,hx,hl,hc⟩ := ih hy hp' hb'
    have hhead := (cols_info hx).2.2.2.1
    rw [hc] at hhead
    refine ⟨(ys.length+k)::xs,pairwise_cons.mpr ⟨?_,hx⟩,by simp [hl],?_⟩
    · intro y hy'
      rw [hhead]
      cases xs with
      | nil => simp at hy'
      | cons z zs =>
        rw [headD_cons]
        rcases mem_cons.mp hy' with rfl|h'
        · omega
        · have := (pairwise_cons.mp hx).1 y h'
          omega
    · rw [cols,hc,← hhead,Nat.add_sub_cancel_left,← he]

/-! Cut just above the first row that does not reach past its index. -/

def Cut (p q : Rows) :=
  (∀ x ∈ p, p.length < x) ∧ (∀ y ∈ q, y ≤ p.length+1)

private theorem move (p q : Rows) (hw : Weak (p++q))
    (hu : ∀ x ∈ p, p.length < x) :
    ∃ r s : Rows, p++q = r++s ∧ Cut r s := by
  induction q generalizing p with
  | nil => exact ⟨p,[],rfl,hu,by simp⟩
  | cons y ys ih =>
    obtain ⟨_,hys,hxy⟩ := pairwise_append.mp hw
    rcases le_or_gt y (p.length+1) with hy|hy
    · refine ⟨p,y::ys,rfl,hu,?_⟩
      intro z hz
      rcases mem_cons.mp hz with rfl|hz
      · exact hy
      exact le_trans ((pairwise_cons.mp hys).1 z hz) hy
    · rw [← singleton_append,← append_assoc] at hw ⊢
      apply ih _ hw
      intro x hx
      rw [length_append,length_singleton]
      rcases mem_append.mp hx with hx|hx
      · exact lt_of_lt_of_le hy (hxy x hx y (by simp))
      · rwa [mem_singleton.mp hx]

theorem cut_exists (h : Weak l) : ∃ p q : Rows, l = p++q ∧ Cut p q :=
  move [] l h (by simp)

private theorem no_extra {r s v : Rows}
    (hc : Cut p q) (hr : Cut r s) (h : r = p++v) (h' : q = v++s) : r = p := by
  cases v with
  | nil => simpa using h
  | cons x xs =>
    have hx := hc.2 x (by rw [h']; simp)
    have hy := hr.1 x (by rw [h]; simp)
    rw [h,length_append,length_cons] at hy
    omega

theorem cut_unique {r s : Rows} (hc : Cut p q) (hr : Cut r s)
    (he : p++q = r++s) : p = r ∧ q = s := by
  have hp : p = r := by
    rcases append_eq_append_iff.mp he with ⟨v,h,h'⟩|⟨v,h,h'⟩
    · exact (no_extra hc hr h h').symm
    · exact no_extra hr hc h h'
  exact append_inj he (congrArg length hp)

theorem fixed_cut (hw : Weak (p ++ (p.length+1)::q)) : Cut p ((p.length+1)::q) := by
  obtain ⟨_,ht,hb⟩ := pairwise_append.mp hw
  constructor
  · exact fun y hy => hb y hy _ (by simp)
  · intro y hy
    rcases mem_cons.mp hy with rfl|hy
    · exact le_rfl
    exact (pairwise_cons.mp ht).1 y hy

theorem cut_hit (hc : Cut p q) (hw : Weak (p++q)) :
    Hit (p++q) ↔ ∃ s, q = (p.length+1)::s := by
  constructor
  · rintro ⟨r,s,he⟩
    rw [he] at hw
    obtain ⟨rfl,rfl⟩ := cut_unique hc (fixed_cut hw) he
    exact ⟨s,rfl⟩
  · rintro ⟨s,rfl⟩
    exact ⟨p,s,rfl⟩

def top (c : Rows) := c.map (· + (c.length+1))

def bottom (d b : ℕ) (a : Rows) := replicate b (d+1) ++ cols a

theorem top_len (c : Rows) : (top c).length = c.length := length_map _

theorem top_large (c : Rows) : ∀ x ∈ top c, c.length < x := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
  omega

private theorem low_small (x : Code n b) (hb : b ≤ 1) :
    ∀ y ∈ bottom x.c.length b x.a, y ≤ x.c.length+1 := by
  intro y hy
  rcases mem_append.mp hy with h|h
  · exact le_of_eq (mem_replicate.mp h).2
  · have := (cols_info x.wa).2.2.1 y h
    rw [x.len] at this
    omega

theorem basic_cut (x : Code n b) (hb : b ≤ 1) :
    Cut (top x.c) (bottom x.c.length b x.a) := by
  unfold Cut
  rw [top_len]
  exact ⟨top_large _,low_small x hb⟩

theorem ordinary_weight (ha : Weak a) (hl : a.length = c.length + b) :
    (top c ++ bottom c.length b a).sum = (c.length+1)*a.length + a.sum + c.sum := by
  have sum_shift (l : Rows) (k : ℕ) : (l.map (·+k)).sum = l.sum + l.length*k := by
    induction l with
    | nil => simp
    | cons y ys ih =>
      rw [map_cons,sum_cons,ih,sum_cons,length_cons]
      ring
  rw [top,bottom,sum_append,sum_append,sum_shift,sum_replicate,smul_eq_mul,
    (cols_info ha).2.2.2.2,hl]
  ring

theorem ordinary_weak (x : Code n b) (hb : b ≤ 1) :
    Weak (top x.c ++ bottom x.c.length b x.a) := by
  apply pairwise_append.mpr
  refine ⟨?_,?_,fun i hi j hj => le_trans (low_small x hb j hj) (top_large x.c i hi)⟩
  · rw [top,pairwise_map]
    exact x.wc.imp (by intro i j hij; omega)
  · apply pairwise_append.mpr
    refine ⟨pairwise_replicate.mpr (Or.inr le_rfl),(cols_info x.wa).1,?_⟩
    intro i hi j hj
    rw [(mem_replicate.mp hi).2]
    exact low_small x hb _ (mem_append_right _ hj)

def ordinary (hb : b ≤ 1) (x : Code n b) : Ordinary n b := by
  refine ⟨top x.c ++ bottom x.c.length b x.a,ordinary_weak x hb,?_,
    (ordinary_weight x.wa x.len).trans x.wt.symm,?_⟩
  · intro i hi
    rcases mem_append.mp hi with h|h
    · exact lt_of_le_of_lt (Nat.zero_le _) (top_large x.c _ h)
    rcases mem_append.mp h with h|h
    · rw [(mem_replicate.mp h).2]
      omega
    exact (cols_info x.wa).2.1 _ h
  · rw [cut_hit (basic_cut x hb) (ordinary_weak x hb),top_len]
    constructor
    · rintro ⟨s,he⟩
      by_contra hn
      have hz : b = 0 := by omega
      have hh : x.c.length+1 ∈ cols x.a := by
        simp only [bottom,hz,replicate_zero,nil_append] at he
        rw [he]
        simp
      have := (cols_info x.wa).2.2.1 _ hh
      rw [x.len] at this
      omega
    · intro hb'
      exact ⟨cols x.a,by simp [bottom,hb']⟩

theorem code_eq {x y : Code n b} (ha : x.a = y.a) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  congr

theorem ordinary_inj (hb : b ≤ 1) : Function.Injective (ordinary (n:=n) hb) := by
  intro x y he
  obtain ⟨hc,ha⟩ := cut_unique (basic_cut x hb) (basic_cut y hb) (congrArg Subtype.val he)
  have hl := congrArg length hc
  rw [top_len,top_len] at hl
  unfold top at hc
  rw [hl] at hc
  unfold bottom at ha
  rw [hl] at ha
  refine code_eq (cols_inj x.wa y.wa (by rw [x.len,y.len,hl]) (append_cancel_left ha)) ?_
  exact map_injective_iff.mpr (fun i j hij => by omega) hc

private theorem tail_split (hb : b ≤ 1) (hc : Cut p q) (hw : Weak q) (hp : Pos q)
    (hh : (∃ s, q = (p.length+1)::s) ↔ b = 1) :
    ∃ s : Rows, q = replicate b (p.length+1) ++ s ∧
      Weak s ∧ Pos s ∧ ∀ y ∈ s, y ≤ p.length + b := by
  by_cases ht : b = 1
  · obtain ⟨s,rfl⟩ := hh.mpr ht
    refine ⟨s,by simp [ht],(pairwise_cons.mp hw).2,
      fun y hy => hp y (mem_cons_of_mem _ hy),?_⟩
    intro y hy
    rw [ht]
    exact hc.2 y (mem_cons_of_mem _ hy)
  · have hz : b = 0 := by omega
    refine ⟨q,by simp [hz],hw,hp,?_⟩
    intro y hy
    cases q with
    | nil => simp at hy
    | cons x xs =>
      have hn : x ≠ p.length+1 := by
        rintro rfl
        exact ht (hh.mp ⟨xs,rfl⟩)
      have hu := hc.2 x (by simp)
      rcases mem_cons.mp hy with rfl|hy
      · omega
      · have := (pairwise_cons.mp hw).1 y hy
        omega

private theorem extract_top (hw : Weak p) (hc : Cut p q) :
    ∃ c : Rows, Weak c ∧ top c = p := by
  refine ⟨p.map (·-(p.length+1)),?_,?_⟩
  · rw [Weak,pairwise_map]
    exact hw.imp (by intro x y h; omega)
  · rw [top,length_map,map_map]
    exact map_congr_left (fun x hx => Nat.sub_add_cancel (hc.1 x hx)) |>.trans (map_id p)

theorem ordinary_onto (hb : b ≤ 1) : Function.Surjective (ordinary (n:=n) hb) := by
  rintro ⟨l,hw,hp,hs,hh⟩
  obtain ⟨p,q,rfl,hc⟩ := cut_exists hw
  rw [cut_hit hc hw] at hh
  obtain ⟨hw₁,hw₂,_⟩ := pairwise_append.mp hw
  obtain ⟨s,he,hw',hp',hu⟩ :=
    tail_split hb hc hw₂ (fun y hy => hp y (mem_append_right _ hy)) hh
  obtain ⟨a,ha,hl,he'⟩ := cols_onto _ hw' hp' hu
  obtain ⟨c,hc',ht⟩ := extract_top hw₁ hc
  have hd : p.length = c.length := by rw [← ht,top_len]
  have hlen : a.length = c.length + b := hl.trans (by rw [hd])
  have hall : top c ++ bottom c.length b a = p++q := by
    rw [ht,bottom,he,he',hd]
  have hwt := (ordinary_weight ha hlen).symm
  rw [hall,hs] at hwt
  exact ⟨⟨a,c,ha,hc',hlen,hwt.symm⟩,Subtype.ext hall⟩

/-! Staircase removal and the parity condition. -/

def rise : Rows → Rows
  | [] => []
  | x :: xs => (x+xs.length+1) :: rise xs

theorem rise_len (l : Rows) : (rise l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [rise,ih]

theorem rise_weight (l : Rows) :
    2*(rise l).sum = 2*l.sum + l.length*(l.length+1) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [rise,sum_cons,sum_cons,length_cons]
    nlinarith

theorem rise_pos (l : Rows) : Pos (rise l) := by
  induction l with
  | nil => simp [rise,Pos]
  | cons x xs ih =>
    intro i hi
    rw [rise] at hi
    rcases mem_cons.mp hi with rfl|hi
    · omega
    exact ih i hi

theorem rise_bound (l : Rows) (k : ℕ) (hw : Weak l) :
    (∀ y ∈ rise l, y ≤ l.length+k) ↔ ∀ y ∈ l, y ≤ k := by
  induction l with
  | nil => simp [rise]
  | cons x xs ih =>
    simp only [rise,length_cons,forall_mem_cons]
    constructor
    · rintro ⟨hx,_⟩
      exact ⟨by omega,fun j hj => by have := (pairwise_cons.mp hw).1 j hj; omega⟩
    · rintro ⟨hx,hxs⟩
      have ht := (ih (pairwise_cons.mp hw).2).mpr hxs
      exact ⟨by omega,fun j hj => by have := ht j hj; omega⟩

theorem rise_strict (hw : Weak l) : Strict (rise l) := by
  induction l with
  | nil => simp [rise,Strict]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := pairwise_cons.mp hw
    rw [rise]
    apply pairwise_cons.mpr
    exact ⟨fun i hi => by have := (rise_bound xs x ht).mpr hx i hi; omega,ih ht⟩

theorem rise_inj : Function.Injective rise := by
  intro a
  induction a with
  | nil =>
    intro b he
    have h := congrArg length he
    exact (length_eq_zero_iff.mp (by simpa [rise_len] using h.symm)).symm
  | cons x xs ih =>
    rintro (_|⟨y,ys⟩) h
    · simp [rise] at h
    · rw [rise,rise,cons.injEq] at h
      have h' := ih h.2
      rw [h'] at h ⊢
      rw [show x = y by omega]

theorem rise_onto (hw : Strict l) (hp : Pos l) : ∃ a, Weak a ∧ rise a = l := by
  induction l with
  | nil => exact ⟨[],by simp [Weak,rise]⟩
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := pairwise_cons.mp hw
    obtain ⟨ys,hy,rfl⟩ := ih ht (fun z hz => hp z (mem_cons_of_mem _ hz))
    have hl : ys.length < x := by
      cases ys with
      | nil => exact hp x (by simp)
      | cons y ys =>
        have hz := hx (y+ys.length+1) (by simp [rise])
        rw [length_cons]
        omega
    refine ⟨(x-(ys.length+1))::ys,pairwise_cons.mpr ⟨?_,hy⟩,?_⟩
    · apply (rise_bound ys _ hy).mp
      intro y hy'
      have := hx y hy'
      omega
    · rw [rise,add_assoc,Nat.sub_add_cancel hl]


def ev (x : ℕ) : Bool := x%2 == 0

def left (l : Rows) := (l.filter ev).map (·/2)
def right (l : Rows) := (l.filter (!ev ·)).map (·/2)

theorem split_len (l : Rows) : (left l).length + (right l).length = l.length := by
  simpa [left,right] using (filter_append_perm ev l).length_eq

/-- The odd entries of the residual list count the imbalances.
The sign changes with the parity of the number of rows. -/
theorem parity (l : Rows) :
    2*balance (rise l) = if l.length%2=0 then (l.length : ℤ)-2*(right l).length
    else 2*((right l).length : ℤ)+1-l.length := by
  induction l with
  | nil => simp [rise,balance,right]
  | cons x xs ih =>
    rw [rise,balance,length_cons]
    by_cases h : x%2=0
    · have h' : right (x::xs) = right xs := by simp [right,ev,h]
      rw [h']
      push_cast
      split_ifs at * <;> omega
    · have h' : right (x::xs) = (x/2)::right xs := by simp [right,ev,h]
      rw [h',length_cons]
      push_cast
      split_ifs at * <;> omega

theorem balance_iff (l : Rows) :
    balance (rise l) = 0 ↔ (left l).length = (right l).length + l.length%2 := by
  have h := parity l
  have hs := split_len l
  split_ifs at h <;> omega

def mix (a c : Rows) := a.map (2*·) ++ c.map (fun i => 2*i+1)

def order (l : Rows) := l.mergeSort (fun i j => i ≥ j)

theorem ordered (l : Rows) : Weak (order l) := by
  have h := pairwise_mergeSort (le:=fun i j : ℕ => i ≥ j)
    (by simp; intro i j k hij hjk; omega)
    (by simp; intro i j; omega) l
  simpa [Weak,order] using h

theorem order_perm (l : Rows) : order l ~ l := mergeSort_perm _ _

theorem pair_equal {a c : Rows} (ha : Weak a) (hc : Weak c) (hp : a ~ c) : a = c :=
  hp.eq_of_pairwise (fun i j _ _ hij hji => by omega) ha hc

theorem left_weak (hw : Weak l) : Weak (left l) := by
  rw [left,Weak,pairwise_map]
  exact (hw.filter ev).imp (by intro i j h; omega)

theorem right_weak (hw : Weak l) : Weak (right l) := by
  rw [right,Weak,pairwise_map]
  exact (hw.filter (!ev ·)).imp (by intro i j h; omega)

theorem unpack (l : Rows) : mix (left l) (right l) ~ l := by
  have hl : (left l).map (2*·) = l.filter ev := by
    rw [left,map_map]
    refine (map_congr_left ?_).trans (map_id _)
    intro i hi
    have h := (mem_filter.mp hi).2
    simp [ev] at h
    simp only [Function.comp_apply,id]
    omega
  have hr : (right l).map (fun i => 2*i+1) = l.filter (!ev ·) := by
    rw [right,map_map]
    refine (map_congr_left ?_).trans (map_id _)
    intro i hi
    have h := (mem_filter.mp hi).2
    simp [ev] at h
    simp only [Function.comp_apply,id]
    omega
  rw [mix,hl,hr]
  exact filter_append_perm _ _

def weave (a c : Rows) := order (mix a c)

theorem unweave (ha : Weak a) (hc : Weak c) :
    left (weave a c) = a ∧ right (weave a c) = c := by
  have hp := order_perm (mix a c)
  have hl (u v : Rows) : left (mix u v) = u := by
    unfold mix left
    rw [filter_append,map_append]
    have hz : ((v.map (fun i => 2*i+1)).filter ev) = [] := by
      simp [ev]
    rw [hz,map_nil,append_nil]
    induction u with
    | nil => rfl
    | cons x xs ih => simp [ev] at ih ⊢; exact ih
  have hr (u v : Rows) : right (mix u v) = v := by
    unfold mix right
    rw [filter_append,map_append]
    have hz : ((u.map (2*·)).filter (!ev ·)) = [] := by
      simp [ev]
    rw [hz,map_nil,nil_append]
    induction v with
    | nil => rfl
    | cons x xs ih =>
      have h : (2*x+1)/2 = x := by omega
      simp [ev,h] at ih ⊢
      exact ih
  constructor
  · apply pair_equal (left_weak (ordered _)) ha
    have := (hp.filter ev).map (·/2)
    change left (weave a c) ~ left (mix a c) at this
    rwa [hl] at this
  · apply pair_equal (right_weak (ordered _)) hc
    have := (hp.filter (!ev ·)).map (·/2)
    change right (weave a c) ~ right (mix a c) at this
    rwa [hr] at this

theorem weave_len (a c : Rows) : (weave a c).length = a.length + c.length := by
  rw [weave,(order_perm _).length_eq,mix,length_append,length_map,length_map]

theorem weave_sum (a c : Rows) : (weave a c).sum = 2*a.sum + 2*c.sum + c.length := by
  have h (l : Rows) (k : ℕ) : (l.map (fun i => 2*i+k)).sum = 2*l.sum + l.length*k := by
    induction l with
    | nil => simp
    | cons x xs ih => rw [map_cons,sum_cons,ih,sum_cons,length_cons]; ring
  have hz : (a.map (2*·)).sum = 2*a.sum := by simpa using h a 0
  rw [weave,(order_perm _).sum_eq,mix,sum_append,hz,h]
  ring

def stairs (a c : Rows) := rise (weave a c)

theorem stair_weight (hb : b ≤ 1) (hl : a.length = c.length+b) :
    (stairs a c).sum + b = 2*((c.length+1)*a.length + a.sum + c.sum) := by
  have h := rise_weight (weave a c)
  rw [weave_len,weave_sum,hl] at h
  rw [stairs,hl]
  have he : b*b=b := by nlinarith
  nlinarith

theorem stair_bal (x : Code n b) (hb : b ≤ 1) : balance (stairs x.a x.c) = 0 := by
  obtain ⟨hl,hr⟩ := unweave x.wa x.wc
  rw [stairs,balance_iff,hl,hr,weave_len,x.len]
  omega

theorem stair_inj {x y : Code n b} (he : stairs x.a x.c = stairs y.a y.c) : x = y := by
  have h := rise_inj he
  obtain ⟨hx,hx'⟩ := unweave x.wa x.wc
  rw [h,(unweave y.wa y.wc).1] at hx
  rw [h,(unweave y.wa y.wc).2] at hx'
  exact code_eq hx.symm hx'.symm

def strictMap (hb : b ≤ 1) (ht : t+b = 2*n) (x : Code n b) : Balanced t := by
  refine ⟨stairs x.a x.c,rise_strict (ordered _),rise_pos _,stair_bal x hb,?_⟩
  have h := stair_weight hb x.len
  rw [← x.wt] at h
  omega

theorem strict_onto (hb : b ≤ 1) (ht : t+b = 2*n) :
    Function.Surjective (strictMap hb ht) := by
  rintro ⟨l,hw,hp,hs,hwgt⟩
  obtain ⟨w,hweak,rfl⟩ := rise_onto hw hp
  have he : weave (left w) (right w) = w :=
    pair_equal (ordered _) hweak ((order_perm _).trans (unpack _))
  have hl := (balance_iff w).mp hs
  have h := stair_weight (by omega : w.length%2 ≤ 1) hl
  rw [stairs,he,hwgt] at h
  have hb' : w.length%2=b := by omega
  rw [hb'] at hl h
  exact ⟨⟨left w,right w,left_weak hweak,right_weak hweak,hl,by omega⟩,
    Subtype.ext (congrArg rise he)⟩

noncomputable def equiv (hb : b ≤ 1) (ht : t+b = 2*n) : Ordinary n b ≃ Balanced t :=
  (Equiv.ofBijective (ordinary hb) ⟨ordinary_inj hb,ordinary_onto hb⟩).symm.trans
    (Equiv.ofBijective (strictMap hb ht)
      ⟨fun _ _ he => stair_inj (congrArg Subtype.val he),strict_onto hb ht⟩)

private theorem finite_rows (P : Rows → Prop) (h : ∀ l, P l → Weak l ∧ Pos l ∧ l.sum = n) :
    Finite {l // P l} := by
  let f : {l // P l} → Nat.Partition n := fun x =>
    ⟨x.val,(fun {i} hi => (h _ x.property).2.1 i (by simpa using hi)),
      by simpa using (h _ x.property).2.2⟩
  apply Finite.of_injective f
  intro x y he
  have hh : (↑x.val : Multiset ℕ) = ↑y.val := congrArg Nat.Partition.parts he
  exact Subtype.ext (pair_equal (h _ x.property).1 (h _ y.property).1 (Multiset.coe_eq_coe.mp hh))

instance : Finite (Ordinary n b) :=
  finite_rows (n:=n) _ fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩

instance : Finite (Balanced t) :=
  finite_rows (n:=t) _ fun _ h => ⟨h.1.imp (by intro i j h; exact h.le),h.2.1,h.2.2.2⟩

theorem without_fixed (n : ℕ) :
    Nat.card (Ordinary n 0) = Nat.card (Balanced (2*n)) :=
  Nat.card_congr (equiv (by omega) (by omega))

theorem with_fixed (n : ℕ) :
    Nat.card (Ordinary (n+1) 1) = Nat.card (Balanced (2*n+1)) :=
  Nat.card_congr (equiv (by omega) (by omega))

theorem extra_zero : Nat.card (Ordinary 0 1) = 0 := by
  have hem : IsEmpty (Ordinary 0 1) := by
    constructor
    rintro ⟨l,_,_,hs,hh⟩
    obtain ⟨p,q,rfl⟩ := hh.mpr rfl
    rw [sum_append,sum_cons] at hs
    omega
  exact Nat.card_of_isEmpty

/-! A refinement by the cut and by a finite box. -/

def Frame (l : Rows) (b d k : ℕ) :=
  (∃ p q : Rows, l = p++q ∧ Cut p q ∧ p.length = d) ∧
  l.length ≤ d+b+k ∧ ∀ y ∈ l, y ≤ d+1+k

def Cap (l : Rows) (b d k : ℕ) :=
  l.length = 2*d+b ∧ ∀ y ∈ l, y ≤ (2*d+b)+(2*k+1)

private theorem head_bound (ha : Weak a) (k : ℕ) :
    a.headD 0 ≤ k ↔ ∀ x ∈ a, x ≤ k := by
  cases a with
  | nil => simp
  | cons x xs =>
    simp only [headD_cons,forall_mem_cons]
    exact ⟨fun h => ⟨h,fun y hy => le_trans ((pairwise_cons.mp ha).1 y hy) h⟩,And.left⟩

private theorem weave_bound (a c : Rows) (k : ℕ) :
    (∀ y ∈ weave a c, y ≤ 2*k+1) ↔
      (∀ x ∈ a, x ≤ k) ∧ (∀ x ∈ c, x ≤ k) := by
  unfold weave
  simp only [(order_perm (mix a c)).mem_iff]
  simp only [mix,forall_mem_append,forall_mem_map]
  constructor
  · rintro ⟨he,ho⟩
    constructor
    · intro x hx
      have := he x hx
      omega
    · intro x hx
      have := ho x hx
      omega
  · rintro ⟨he,ho⟩
    exact ⟨fun x hx => by have := he x hx; omega,fun x hx => by have := ho x hx; omega⟩

theorem cap_iff (x : Code n b) (d k : ℕ) :
    Cap (stairs x.a x.c) b d k ↔
    x.c.length = d ∧ (∀ y ∈ x.a, y ≤ k) ∧ (∀ y ∈ x.c, y ≤ k) := by
  have hl : (weave x.a x.c).length = 2*x.c.length + b := by
    rw [weave_len,x.len]
    omega
  rw [Cap,stairs,rise_len,hl]
  constructor
  · rintro ⟨he,hu⟩
    rw [← he,← hl] at hu
    exact ⟨by omega,(weave_bound _ _ _).mp ((rise_bound _ _ (ordered _)).mp hu)⟩
  · rintro ⟨rfl,h⟩
    rw [← hl]
    exact ⟨rfl,(rise_bound _ _ (ordered _)).mpr ((weave_bound _ _ _).mpr h)⟩


theorem frame_iff (x : Code n b) (hb : b ≤ 1) (d k : ℕ) :
    Frame (top x.c ++ bottom x.c.length b x.a) b d k ↔
    x.c.length = d ∧ (∀ y ∈ x.a, y ≤ k) ∧ (∀ y ∈ x.c, y ≤ k) := by
  have hl : (top x.c ++ bottom x.c.length b x.a).length =
      x.c.length + b + x.a.headD 0 := by
    rw [length_append,top_len,bottom,length_append,length_replicate,
      (cols_info x.wa).2.2.2.1,add_assoc]
  rw [Frame,hl,← head_bound x.wa k]
  constructor
  · rintro ⟨⟨p,q,he,hc,rfl⟩,hlen,hu⟩
    have ht := (cut_unique (basic_cut x hb) hc he).1
    have hd : x.c.length = p.length := by rw [← ht,top_len]
    refine ⟨hd,by omega,?_⟩
    intro y hy
    have hi := hu (y+(x.c.length+1)) (mem_append_left _ (mem_map_of_mem hy))
    omega
  · rintro ⟨rfl,hh,hc⟩
    refine ⟨⟨_,_,rfl,basic_cut x hb,top_len _⟩,by omega,?_⟩
    intro y hy
    rcases mem_append.mp hy with h|h
    · obtain ⟨z,hz,rfl⟩ := mem_map.mp h
      have := hc z hz
      omega
    · have := low_small x hb y h
      omega

theorem equiv_code (hb : b ≤ 1) (ht : t+b=2*n) (x : Code n b) :
    equiv hb ht (ordinary hb x) = strictMap hb ht x := by
  let e := Equiv.ofBijective (ordinary (n:=n) hb) ⟨ordinary_inj hb,ordinary_onto hb⟩
  change strictMap hb ht (e.symm (e x)) = _
  rw [e.symm_apply_apply]

/-- Keeping the cut index d and bounding the ordinary diagram on both sides
correspond to fixing the length and bounding the largest strict part. -/
theorem boxed (hb : b ≤ 1) (ht : t+b=2*n) (d k : ℕ) :
    Nat.card {l : Ordinary n b // Frame l.val b d k} =
    Nat.card {l : Balanced t // Cap l.val b d k} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (equiv hb ht)
  intro y
  obtain ⟨x,rfl⟩ := ordinary_onto hb y
  rw [equiv_code]
  exact (frame_iff x hb d k).trans (cap_iff x d k).symm

#print axioms cols_onto
#print axioms cut_unique
#print axioms ordinary_inj
#print axioms ordinary_onto
#print axioms balance_iff
#print axioms strict_onto
#print axioms equiv
#print axioms without_fixed
#print axioms with_fixed
#print axioms extra_zero
#print axioms boxed

/-- A decreasing list can have only one fixed position. -/
theorem fixed_unique {r s : Rows} (hw : Weak l)
    (hp : l = p ++ (p.length+1)::q) (hr : l = r ++ (r.length+1)::s) :
    p.length = r.length := by
  have h₁ := fixed_cut (p:=p) (q:=q) (hp ▸ hw)
  have h₂ := fixed_cut (p:=r) (q:=s) (hr ▸ hw)
  exact congrArg length (cut_unique h₁ h₂ (hp.symm.trans hr)).1

/-- Read the rows in the order [one fixed point, no fixed point],
starting at row zero. -/
noncomputable def reversed (j : ℕ) := Nat.card (Ordinary (j/2) (1-j%2))

/-- The reversed stream has one leading zero before A300788. -/
theorem A352833 : reversed 0 = 0 ∧ ∀ t : ℕ, reversed (t+1) = Nat.card (Balanced t) := by
  refine ⟨extra_zero,fun t => ?_⟩
  unfold reversed
  exact Nat.card_congr (equiv (by omega) (by omega))

#print axioms fixed_unique
#print axioms A352833

end StaircaseBalance
end
