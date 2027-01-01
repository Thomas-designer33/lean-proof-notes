/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Cycles in a chain of triangles, OEIS A339136.
  Label a triangle edge by its opposite vertex and a longitudinal edge by its row.
  All cycle tests concern undirected edge sets, without a starting vertex.
-/
module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.Sum.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace PrismCycles

open Finset

abbrev R := Fin 3
abbrev S := Finset R
abbrev Tile := S × S
abbrev Strip := List Tile

variable {A B E U V : S} {a b x : R} {n : ℕ} {w u v : Strip}

def bit (A : S) (x : R) := if x ∈ A then 1 else 0

theorem bit_le (A : S) (x : R) : bit A x ≤ 1 := by
  unfold bit; split <;> omega

theorem sum_bit (A : S) : ∑ x, bit A x = A.card := by
  simp [bit]

theorem all_rows : (univ : S).card = 3 := by simp [R]

theorem at_most (A : S) : A.card ≤ 3 := all_rows ▸ card_le_univ A

theorem bit_le_card (A : S) (x : R) : bit A x ≤ A.card := by
  unfold bit
  split
  · exact card_pos.mpr ⟨_,by assumption⟩
  · exact Nat.zero_le _

/-- In a triangle all selected edges except the one labelled x touch x. -/
def deg (A E B : S) (x : R) := bit A x + (E.card - bit E x) + bit B x

def Local (A E B : S) := ∀ x, deg A E B x = 0 ∨ deg A E B x = 2

theorem flip (h : Local A E B) : Local B E A := by
  intro x
  have hx := h x
  unfold deg at *
  omega

theorem handshake (A E B : S) : ∑ x, deg A E B x = A.card + 2*E.card + B.card := by
  have he : ∑ x, (deg A E B x + bit E x) = ∑ x, (bit A x + E.card + bit B x) := by
    apply sum_congr rfl
    intro x _
    have := bit_le_card E x
    unfold deg
    omega
  simp only [sum_add_distrib,sum_bit,sum_const,all_rows,nsmul_eq_mul] at he
  omega

theorem mass (h : Local A E B) :
    A.card + 2*E.card + B.card = 2 * (univ.filter fun x => deg A E B x = 2).card := by
  rw [← handshake]
  calc
    _ = ∑ x, if deg A E B x = 2 then 2 else 0 := by
      apply sum_congr rfl
      intro x _
      rcases h x with hx | hx <;> simp [hx]
    _ = _ := by rw [← Finset.sum_filter,sum_const]; simp [mul_comm]

def pair (a : R) : S := univ.erase a

@[simp] theorem mem_pair : x ∈ pair a ↔ x ≠ a := by simp [pair]

@[simp] theorem pair_card (a : R) : (pair a).card = 2 := by
  rw [pair,card_erase_of_mem (mem_univ _),all_rows]

theorem pair_ne (a : R) : pair a ≠ ∅ :=
  ne_empty_of_mem (Classical.choose_spec (card_pos.mp (by rw [pair_card]; omega : 0 < (pair a).card)))

theorem pair_inj (h : pair a = pair b) : a = b := by
  by_contra hn
  have : a ∈ pair b := mem_pair.mpr hn
  rw [← h] at this
  simp at this

def Cut (A : S) := A = ∅ ∨ ∃ a, A = pair a

theorem cut_of_even (he : A.card % 2 = 0) : Cut A := by
  by_cases h : A = ∅
  · exact .inl h
  have hc := at_most A
  have := card_pos.mpr (ne_empty_iff_nonempty.mp h)
  have ht : A.card = 2 := by omega
  have hs : (univ \ A).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),all_rows,ht]
  obtain ⟨a,ha⟩ := card_eq_one.mp hs
  refine .inr ⟨a,?_⟩
  ext x
  have hv := show x ∈ univ \ A ↔ x ∈ ({a} : S) by rw [ha]
  simp at hv ⊢
  exact (not_iff_comm.mp hv).symm

theorem passes (h : Local A E B) (ha : Cut A) : Cut B := by
  apply cut_of_even
  have hev : A.card % 2 = 0 := by
    rcases ha with rfl | ⟨a,rfl⟩ <;> simp
  have := mass h
  omega


theorem meet (a b : R) (h : a ≠ b) : (pair a ∩ pair b).card = 1 := by
  have hu : pair a ∪ pair b = univ := by
    ext x
    simp only [mem_union,mem_pair,mem_univ,iff_true]
    exact or_iff_not_imp_left.mpr fun h' => (not_not.mp h') ▸ h
  have hi := card_inter_add_card_union (pair a) (pair b)
  rw [hu,all_rows,pair_card,pair_card] at hi
  omega

@[simp] theorem bit_empty (x : R) : bit ∅ x = 0 := by simp [bit]

theorem idle : Local ∅ E ∅ ↔ E = ∅ ∨ E = univ := by
  constructor
  · intro h
    by_cases h0 : E = ∅
    · exact .inl h0
    right
    obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp h0
    apply eq_univ_of_forall
    intro y
    by_contra hy
    have hd := h x
    have he := h y
    have := card_pos.mpr ⟨x,hx⟩
    rw [show deg ∅ E ∅ x = E.card-1 by simp [deg,bit,hx]] at hd
    rw [show deg ∅ E ∅ y = E.card by simp [deg,bit,hy]] at he
    omega
  · rintro (rfl|rfl) x <;> simp [deg,bit,R]

theorem end_options (b : R) :
    Local ∅ E (pair b) ↔ E = {b} ∨ E = pair b := by
  constructor
  · intro h
    have hi : ∀ x : R, x ≠ b → E.card = bit E x + 1 := by
      intro x hx
      have := h x
      rw [show deg ∅ E (pair b) x = 0 + (E.card - bit E x) + 1 by simp [deg,bit,hx]] at this
      omega
    obtain ⟨y,hy⟩ := ne_empty_iff_nonempty.mp (pair_ne b)
    have := hi y (mem_pair.mp hy)
    have hy' := bit_le E y
    have hb := h b
    simp [deg,bit_empty,show bit (pair b) b = 0 by simp [bit]] at hb
    have hbb := bit_le E b
    by_cases he : E.card = 1
    · left
      ext x
      rw [mem_singleton]
      by_cases hx : x = b
      · subst x
        have hbe : bit E b = 1 := by omega
        simpa [bit] using hbe
      · have hz := hi x hx
        have : bit E x = 0 := by omega
        simpa [bit,hx] using this
    · right
      ext x
      rw [mem_pair]
      by_cases hx : x = b
      · subst x
        have : bit E b = 0 := by omega
        simpa [bit] using this
      · have hz := hi x hx
        have : bit E x = 1 := by omega
        simpa [bit,hx] using this
  · rintro (rfl|rfl) x <;> by_cases hx : x = b <;> simp [deg,bit,hx]

def middle (a b : R) : S := if a = b then ∅ else pair a ∩ pair b

theorem middle_card (a b : R) : (middle a b).card = if a = b then 0 else 1 := by
  unfold middle
  split
  · exact card_empty
  · exact meet _ _ (by assumption)

theorem internal (a b : R) :
    Local (pair a) E (pair b) ↔ E = middle a b := by
  constructor
  · intro h
    have h0 := h a
    have h1 : ∀ x, x ≠ a → x ≠ b → E.card = bit E x := by
      intro x ha hb
      have ht := h x
      have := bit_le_card E x
      simp [deg,bit,ha,hb] at ht
      simp only [bit] at *
      omega
    obtain ⟨x,hxa,hxb⟩ : ∃ x : R, x ≠ a ∧ x ≠ b := by
      have ht : 0 < (pair a ∩ pair b).card := by
        by_cases hab : a = b
        · simp [hab]
        · rw [meet a b hab]; omega
      obtain ⟨x,hx⟩ := card_pos.mp ht
      exact ⟨x,by simpa using hx⟩
    have he := h1 x hxa hxb
    have hx := bit_le E x
    by_cases hab : a = b
    · subst b
      rw [middle,ite_eq_left rfl,← card_eq_zero]
      have ht : E.card = 0 ∨ E.card = 1 := by omega
      rcases ht with ht|ht
      · exact ht
      have hxe : x ∈ E := by
        have : bit E x = 1 := by omega
        simpa [bit] using this
      have hh : E = {x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hxe)
        (by simpa using ht.le) |>.symm
      simp [hh,deg,bit,Ne.symm hxa] at h0
    · have he1 : E.card = 1 := by
        have hbit : bit (pair b) a = 1 := by simp [bit,hab]
        have hbit' : bit (pair a) a = 0 := by simp [bit]
        unfold deg at h0
        omega
      have hxe : x ∈ E := by
        have : bit E x = 1 := by omega
        simpa [bit] using this
      have hxM : x ∈ middle a b := by simp [middle,hab,hxa,hxb]
      have hxE : {x} = E := eq_of_subset_of_card_le (singleton_subset_iff.mpr hxe) (by simp [he1])
      have hxV : {x} = middle a b := eq_of_subset_of_card_le (singleton_subset_iff.mpr hxM)
        (by simp [middle_card,hab])
      exact hxE.symm.trans hxV
  · rintro rfl x
    by_cases hab : a = b
    · subst b
      by_cases hx : x = a <;> simp [middle,deg,bit,hx]
    · have hc := meet a b hab
      by_cases ha : x = a
      · subst x; simp [deg,middle,bit,hab,hc]
      by_cases hb : x = b
      · subst x; simp [deg,middle,bit,hab,hc,Ne.symm hab]
      simp [deg,middle,bit,hab,hc,ha,hb]

/- Test connectedness by ruling out a split of the selected edges into
two nonempty degree-0-or-2 families. Such families cannot share a vertex. -/

def Valid : S → Strip → Prop
  | A, [] => A = ∅
  | A, (E,B)::w => Local A E B ∧ Valid B w

def Blank : Strip → Prop
  | [] => True
  | (E,B)::w => E = ∅ ∧ B = ∅ ∧ Blank w

def Split (A U V : S) := Disjoint U V ∧ A = U ∪ V

inductive Join : Strip → Strip → Strip → Prop where
  | nil : Join [] [] []
  | cons {E B F D G H : S} {w u v : Strip} :
    Split E F G → Split B D H → Join w u v →
      Join ((E,B)::w) ((F,D)::u) ((G,H)::v)

def One (A : S) (w : Strip) :=
  ∀ u v, Join w u v → Valid A u → Valid ∅ v → Blank v

def Cycle (w : Strip) :=
  Valid ∅ w ∧ ¬ Blank w ∧
    ∀ u v, Join w u v → Valid ∅ u → Valid ∅ v → Blank u ∨ Blank v

theorem Split.card (h : Split A U V) : A.card = U.card + V.card :=
  h.2 ▸ card_union_of_disjoint h.1

theorem Split.symm (h : Split A U V) : Split A V U :=
  ⟨h.1.symm,h.2.trans (union_comm ..)⟩

theorem Split.zero (h : Split ∅ U V) : U = ∅ ∧ V = ∅ := by
  have := h.card
  rw [card_empty] at this
  exact ⟨card_eq_zero.mp (by omega),card_eq_zero.mp (by omega)⟩

theorem Split.left (h : Split A U ∅) : A = U := by simpa using h.2

theorem split_empty (A : S) : Split A A ∅ := by simp [Split]

theorem Join.symm (h : Join w u v) : Join w v u := by
  induction h with
  | nil => exact .nil
  | cons he hb _ ih => exact .cons he.symm hb.symm ih

theorem Join.empty (w : Strip) : Join w w (List.replicate w.length (∅,∅)) := by
  induction w with
  | nil => exact .nil
  | cons t w ih =>
    rcases t with ⟨E,B⟩
    rw [List.length_cons,List.replicate_succ]
    exact .cons (split_empty _) (split_empty _) ih

theorem Join.blank (h : Join w u v) (hb : Blank w) : Blank u ∧ Blank v := by
  induction h with
  | nil => exact ⟨True.intro,True.intro⟩
  | cons he hd _ ih =>
    rw [Blank] at hb
    have hh := (hb.1 ▸ he : Split ∅ _ _).zero
    have ht := (hb.2.1 ▸ hd : Split ∅ _ _).zero
    exact ⟨⟨hh.1,ht.1,(ih hb.2.2).1⟩,⟨hh.2,ht.2,(ih hb.2.2).2⟩⟩

theorem empty_blank (n : ℕ) : Blank (List.replicate n (∅,∅)) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => rw [List.replicate_succ]; exact ⟨rfl,rfl,ih⟩

theorem blank_valid (h : Blank w) : Valid ∅ w := by
  induction w with
  | nil => exact rfl
  | cons t w ih =>
    rcases t with ⟨E,B⟩
    obtain ⟨rfl,rfl,hw⟩ := h
    exact ⟨idle.mpr (.inl rfl),ih hw⟩

theorem blank_eq (h : Blank w) : w = List.replicate w.length (∅,∅) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rcases t with ⟨E,B⟩
    obtain ⟨rfl,rfl,hw⟩ := h
    rw [List.length_cons,List.replicate_succ]
    exact congrArg _ (ih hw)

theorem one_empty (h : Valid ∅ w) : One ∅ w ↔ Blank w := by
  exact ⟨fun ho => ho _ _ (Join.empty w).symm (blank_valid (empty_blank _)) h,
    fun hb _ _ hj _ _ => (hj.blank hb).2⟩

/-- A nonempty layer of either color occupies at least two vertices. -/
theorem light (h : Local A E B) (ha : Cut A) (hl : A.card + 2*E.card + B.card < 4) :
    A = ∅ ∧ E = ∅ ∧ B = ∅ := by
  have hb := passes h ha
  rcases ha with rfl|⟨a,rfl⟩ <;> rcases hb with rfl|⟨b,rfl⟩
  · refine ⟨rfl,?_,rfl⟩
    rcases idle.mp h with hh|hh
    · exact hh
    · rw [hh,all_rows] at hl; omega
  · rcases (end_options b).mp h with hh|hh <;> simp [hh] at hl
  · rcases (end_options a).mp (flip h) with hh|hh <;> simp [hh] at hl
  · simp at hl; omega

/-- Two colors cannot both occupy two vertices in the same triangle. -/
theorem monopolize {F D G H : S} (he : Split E F G) (hb : Split B D H)
    (h : Local A E B) (ha : Cut A) (hu : Local A F D) (hv : Local ∅ G H)
    (hu' : ¬ (A = ∅ ∧ F = ∅ ∧ D = ∅)) : G = ∅ ∧ H = ∅ ∧ E = F ∧ B = D := by
  have hlo := mt (light hu ha) hu'
  have ht := at_most (univ.filter fun x => deg A E B x = 2)
  have hm := mass h
  rw [he.card,hb.card] at hm
  obtain ⟨_,rfl,rfl⟩ := light hv (.inl rfl) (by rw [card_empty]; omega)
  exact ⟨rfl,rfl,he.left,hb.left⟩

theorem one_step (h : Local (pair a) E B) :
    One (pair a) ((E,B)::w) ↔ One B w := by
  constructor
  · intro hon u v hj hu hv
    have hh := hon _ _ (.cons (split_empty E) (split_empty B) hj)
      ⟨h,hu⟩ ⟨idle.mpr (.inl rfl),hv⟩
    exact hh.2.2
  · intro hon u v hj hu hv
    cases hj with
    | cons he hb ht =>
      rw [Valid] at hu hv
      obtain ⟨rfl,rfl,rfl,rfl⟩ := monopolize he hb h (.inr ⟨a,rfl⟩) hu.1 hv.1
        (fun hh => pair_ne _ hh.1)
      exact ⟨rfl,rfl,hon _ _ ht hu.2 hv.2⟩

theorem skip : Cycle ((∅,∅)::w) ↔ Cycle w := by
  constructor
  · rintro ⟨⟨_,hw⟩,hn,hc⟩
    refine ⟨hw,fun h => hn ⟨rfl,rfl,h⟩,?_⟩
    intro u v hj hu hv
    exact (hc _ _ (.cons (split_empty _) (split_empty _) hj)
      ⟨idle.mpr (.inl rfl),hu⟩ ⟨idle.mpr (.inl rfl),hv⟩).imp
      (fun h => h.2.2) (fun h => h.2.2)
  · rintro ⟨hw,hn,hc⟩
    refine ⟨⟨idle.mpr (.inl rfl),hw⟩,fun h => hn h.2.2,?_⟩
    intro u v hj hu hv
    cases hj with
    | cons he hb ht =>
      obtain ⟨rfl,rfl⟩ := he.zero
      obtain ⟨rfl,rfl⟩ := hb.zero
      exact (hc _ _ ht hu.2 hv.2).imp (fun h => ⟨rfl,rfl,h⟩) (fun h => ⟨rfl,rfl,h⟩)

/-- The first occupied layer forces a unique color until the crossing disappears. -/
theorem start (hn : ¬ (E = ∅ ∧ B = ∅)) :
    Cycle ((E,B)::w) ↔ Local ∅ E B ∧ Valid B w ∧ One B w := by
  constructor
  · rintro ⟨⟨h,hw⟩,_,hc⟩
    refine ⟨h,hw,?_⟩
    intro u v hj hu hv
    have hh := hc _ _ (.cons (split_empty E) (split_empty B) hj)
      ⟨h,hu⟩ ⟨idle.mpr (.inl rfl),hv⟩
    exact (hh.resolve_left (fun h => hn ⟨h.1,h.2.1⟩)).2.2
  · rintro ⟨h,hw,hon⟩
    refine ⟨⟨h,hw⟩,fun ht => hn ⟨ht.1,ht.2.1⟩,?_⟩
    intro u v hj hu hv
    cases hj with
    | @cons _ _ F D G H _ _ _ he hb ht =>
      rw [Valid] at hu hv
      by_cases hem : F = ∅ ∧ D = ∅
      · obtain ⟨rfl,rfl⟩ := hem
        obtain rfl := he.symm.left
        obtain rfl := hb.symm.left
        exact .inl ⟨rfl,rfl,hon _ _ ht.symm hv.2 hu.2⟩
      · obtain ⟨rfl,rfl,rfl,rfl⟩ := monopolize he hb h (.inl rfl) hu.1 hv.1
          (fun hh => hem hh.2)
        exact .inr ⟨rfl,rfl,hon _ _ ht hu.2 hv.2⟩

def Path (a : R) (w : Strip) := Valid (pair a) w ∧ One (pair a) w

def cap (a : R) (d : Bool) := if d then pair a else ({a} : S)

theorem cap_iff (a : R) : Local ∅ E (pair a) ↔ ∃ d, E = cap a d := by
  rw [end_options]
  constructor
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨d,rfl⟩
    unfold cap
    split
    · exact .inr rfl
    · exact .inl rfl

theorem cap_inj (a : R) {d e : Bool} (h : cap a d = cap a e) : d = e := by
  have hn (f : Bool) : a ∉ cap a f ↔ f = true := by
    unfold cap; split <;> simp_all
  apply Bool.eq_iff_iff.mpr
  rw [← hn,← hn,h]

theorem path_cons : Path a ((E,B)::w) ↔
    (B = ∅ ∧ (∃ d, E = cap a d) ∧ Blank w) ∨
    ∃ b, B = pair b ∧ E = middle a b ∧ Path b w := by
  constructor
  · rintro ⟨⟨h,hw⟩,hon⟩
    have ho := (one_step h).mp hon
    rcases passes h (.inr ⟨a,rfl⟩) with rfl | ⟨b,rfl⟩
    · exact .inl ⟨rfl,(cap_iff a).mp (flip h),(one_empty hw).mp ho⟩
    · exact .inr ⟨b,rfl,(internal _ _).mp h,hw,ho⟩
  · rintro (⟨rfl,he,hb⟩|⟨b,rfl,he,hw,ho⟩)
    · have h := flip ((cap_iff a).mpr he)
      exact ⟨⟨h,blank_valid hb⟩,(one_step h).mpr ((one_empty (blank_valid hb)).mpr hb)⟩
    · have h := (internal _ _).mpr he
      exact ⟨⟨h,hw⟩,(one_step h).mpr ho⟩

theorem cycle_cons : Cycle ((E,B)::w) ↔
    (B = ∅ ∧ E = ∅ ∧ Cycle w) ∨ (B = ∅ ∧ E = univ ∧ Blank w) ∨
    ∃ b, B = pair b ∧ (∃ d, E = cap b d) ∧ Path b w := by
  constructor
  · intro hc
    have h := hc.1.1
    rcases passes h (.inl rfl) with rfl|⟨b,rfl⟩
    · rcases idle.mp h with rfl|rfl
      · exact .inl ⟨rfl,rfl,skip.mp hc⟩
      have hn : ¬ ((univ : S) = ∅ ∧ (∅ : S) = ∅) := by simp [R]
      obtain ⟨_,hw,ho⟩ := (start hn).mp hc
      exact .inr (.inl ⟨rfl,rfl,(one_empty hw).mp ho⟩)
    · exact .inr (.inr ⟨b,rfl,(cap_iff _).mp h,
        ((start (fun h => pair_ne b h.2)).mp hc).2⟩)
  · rintro (⟨rfl,rfl,hc⟩|⟨rfl,rfl,hb⟩|⟨b,rfl,he,hp⟩)
    · exact skip.mpr hc
    · exact (start (by simp [R])).mpr
        ⟨idle.mpr (.inr rfl),blank_valid hb,(one_empty (blank_valid hb)).mpr hb⟩
    · exact (start (fun h => pair_ne b h.2)).mpr ⟨(cap_iff _).mpr he,hp⟩

/-- Finite edge sets are coded by a list of (triangle edges, right cut). -/
def Paths (n : ℕ) (a : R) := {w : Strip // w.length = n ∧ Path a w}
def Cycles (n : ℕ) := {w : Strip // w.length = n ∧ Cycle w}

def nextPath (n : ℕ) (a : R) : Bool ⊕ (Σ b, Paths n b) → Paths (n+1) a
  | .inl d => ⟨(cap a d,∅)::List.replicate n (∅,∅),by simp,
      path_cons.mpr (.inl ⟨rfl,⟨d,rfl⟩,empty_blank n⟩)⟩
  | .inr ⟨b,p⟩ => ⟨(middle a b,pair b)::p.val,by simp [p.property.1],
      path_cons.mpr (.inr ⟨b,rfl,rfl,p.property.2⟩)⟩

private theorem injective_sum {α β γ : Type} (f : α ⊕ β → γ)
    (hl : Function.Injective (fun x => f (.inl x)))
    (hr : Function.Injective (fun x => f (.inr x)))
    (hd : ∀ x y, f (.inl x) ≠ f (.inr y)) : Function.Injective f := by
  have he : Sum.elim (fun x => f (.inl x)) (fun x => f (.inr x)) = f := by
    funext x; cases x <;> rfl
  exact he ▸ hl.sumElim hr hd

theorem nextPath_bij (n : ℕ) (a : R) : Function.Bijective (nextPath n a) := by
  constructor
  · apply injective_sum
    · intro d e h
      have he := congrArg Subtype.val h
      simp only [nextPath,List.cons.injEq,Prod.mk.injEq] at he
      exact cap_inj _ he.1.1
    · rintro ⟨b,p⟩ ⟨c,q⟩ h
      have he := congrArg Subtype.val h
      simp only [nextPath,List.cons.injEq,Prod.mk.injEq] at he
      obtain rfl := pair_inj he.1.2
      obtain rfl := Subtype.ext he.2
      rfl
    · rintro d ⟨b,p⟩ h
      have he := congrArg Subtype.val h
      simp only [nextPath,List.cons.injEq,Prod.mk.injEq] at he
      exact pair_ne b he.1.2.symm
  · rintro ⟨w,hw,hp⟩
    cases w with
    | nil => simp at hw
    | cons t w =>
      rcases t with ⟨E,B⟩
      have ht : w.length = n := Nat.succ.inj hw
      rcases path_cons.mp hp with ⟨rfl,⟨d,rfl⟩,hb⟩|⟨b,rfl,rfl,hb⟩
      · refine ⟨.inl d,Subtype.ext ?_⟩
        simp only [nextPath]
        rw [← ht,← blank_eq hb]
      · exact ⟨.inr ⟨b,⟨w,ht,hb⟩⟩,rfl⟩

def nextCycle (n : ℕ) :
    Cycles n ⊕ Unit ⊕ (Bool × (Σ b, Paths n b)) → Cycles (n+1)
  | .inl c => ⟨(∅,∅)::c.val,by simp [c.property.1],skip.mpr c.property.2⟩
  | .inr (.inl _) => ⟨(univ,∅)::List.replicate n (∅,∅),by simp,
      cycle_cons.mpr (.inr (.inl ⟨rfl,rfl,empty_blank n⟩))⟩
  | .inr (.inr ⟨d,b,p⟩) => ⟨(cap b d,pair b)::p.val,by simp [p.property.1],
      cycle_cons.mpr (.inr (.inr ⟨b,rfl,⟨d,rfl⟩,p.property.2⟩))⟩

theorem nextCycle_bij (n : ℕ) : Function.Bijective (nextCycle n) := by
  constructor
  · apply injective_sum
    · intro p q h
      have he := congrArg Subtype.val h
      simp only [nextCycle,List.cons.injEq] at he
      exact Subtype.ext he.2
    · apply injective_sum
      · exact Function.injective_of_subsingleton _
      · rintro ⟨d,b,p⟩ ⟨e,c,q⟩ h
        have he := congrArg Subtype.val h
        simp only [nextCycle,List.cons.injEq,Prod.mk.injEq] at he
        obtain rfl := pair_inj he.1.2
        obtain rfl := cap_inj _ he.1.1
        obtain rfl := Subtype.ext he.2
        rfl
      · rintro _ ⟨d,b,p⟩ h
        have he := congrArg Subtype.val h
        simp only [nextCycle,List.cons.injEq,Prod.mk.injEq] at he
        exact pair_ne b he.1.2.symm
    · rintro p (u|⟨d,b,q⟩) h <;> have he := congrArg Subtype.val h <;>
        simp only [nextCycle,List.cons.injEq,Prod.mk.injEq] at he
      · exact univ_nonempty.ne_empty he.1.1.symm
      · exact pair_ne b he.1.2.symm
  · rintro ⟨w,hw,hp⟩
    cases w with
    | nil => simp at hw
    | cons t w =>
      rcases t with ⟨E,B⟩
      have ht : w.length = n := Nat.succ.inj hw
      rcases cycle_cons.mp hp with ⟨rfl,rfl,hc⟩|⟨rfl,rfl,hb⟩|⟨b,rfl,⟨d,rfl⟩,hb⟩
      · exact ⟨.inl ⟨w,ht,hc⟩,rfl⟩
      · refine ⟨.inr (.inl ()),Subtype.ext ?_⟩
        simp only [nextCycle]
        rw [← ht,← blank_eq hb]
      · exact ⟨.inr (.inr ⟨d,b,⟨w,ht,hb⟩⟩),rfl⟩

instance (a : R) : IsEmpty (Paths 0 a) where
  false := by
    rintro ⟨w,hw,hp⟩
    obtain rfl := List.length_eq_zero_iff.mp hw
    exact pair_ne a hp.1

instance : IsEmpty (Cycles 0) where
  false := by
    rintro ⟨w,hw,hp⟩
    obtain rfl := List.length_eq_zero_iff.mp hw
    exact hp.2.1 True.intro

instance paths_finite (n : ℕ) (a : R) : Finite (Paths n a) := by
  induction n generalizing a with
  | zero => infer_instance
  | succ n ih =>
    let : ∀ b, Finite (Paths n b) := ih
    exact Finite.of_surjective _ (nextPath_bij n a).2

instance cycles_finite (n : ℕ) : Finite (Cycles n) := by
  induction n with
  | zero => infer_instance
  | succ n ih => exact Finite.of_surjective _ (nextCycle_bij n).2

theorem path_count (n : ℕ) (a : R) : Nat.card (Paths n a) + 1 = 3^n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [← Nat.card_congr (Equiv.ofBijective _ (nextPath_bij n a)),Nat.card_sum,Nat.card_sigma]
    have hs : ∀ b : R, Nat.card (Paths n b) = 3^n-1 := fun b => by have := ih b; omega
    have he : 0 < 3^n := Nat.pow_pos (by omega)
    simp only [hs,sum_const,all_rows,nsmul_eq_mul,Nat.cast_id,show Nat.card Bool = 2 by simp,pow_succ]
    omega

noncomputable def count (n : ℕ) := Nat.card (Cycles n)

theorem step (n : ℕ) : count (n+1) + 5 = count n + 6*3^n := by
  rw [count,count,← Nat.card_congr (Equiv.ofBijective _ (nextCycle_bij n)),
    Nat.card_sum,Nat.card_sum,Nat.card_prod,Nat.card_sigma]
  have hs : ∀ b : R, Nat.card (Paths n b) = 3^n-1 := fun b => by have := path_count n b; omega
  have he : 0 < 3^n := Nat.pow_pos (by omega)
  simp only [hs,sum_const,all_rows,nsmul_eq_mul,Nat.cast_id,show Nat.card Bool = 2 by simp,show Nat.card Unit = 1 by simp]
  omega

theorem closed_form (n : ℕ) : count n + 5*n + 3 = 3^(n+1) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have := step n
    rw [pow_succ] at ih
    rw [pow_succ,pow_succ]
    omega

open PowerSeries

noncomputable def series (f : ℕ → ℚ) := PowerSeries.mk f
noncomputable def G := series fun n => (count n : ℚ)

theorem diff (f g : ℕ → ℚ) (c : ℚ) (h : ∀ n, f (n+1) = c*f n + g n) :
    (1-C c*X)*series f = C (f 0) + X * series g := by
  ext k
  rw [sub_mul,one_mul,map_sub,mul_assoc,coeff_C_mul,map_add,series,coeff_mk]
  cases k with
  | zero => rw [coeff_zero_X_mul,coeff_zero_X_mul,coeff_zero_C,mul_zero,sub_zero,add_zero]
  | succ k =>
    rw [coeff_succ_X_mul,coeff_mk,coeff_succ_X_mul,series,coeff_mk,coeff_C,ite_eq_right (by omega),
      zero_add,h,add_sub_cancel_left]

noncomputable def geometric (c : ℚ) := series (fun n => c^n)

theorem geometric_id (c : ℚ) : (1-C c*X)*geometric c = 1 := by
  have he : series (fun _ => 0) = 0 := by ext k; rw [series,coeff_mk,map_zero]
  rw [geometric,diff (g := fun _ => 0) _ _ (fun n => by rw [pow_succ,mul_comm,add_zero]),
    he,pow_zero,map_one,mul_zero,add_zero]

theorem G_step : (1-X)*G = X*(6*geometric 3-5*geometric 1) := by
  have he : series (fun n => 6*3^n-5) = 6*geometric 3-5*geometric 1 := by
    ext k
    rw [show (6 : PowerSeries ℚ) = C 6 by rw [map_ofNat],show (5 : PowerSeries ℚ) = C 5 by rw [map_ofNat],
      map_sub,coeff_C_mul,coeff_C_mul,geometric,geometric,series,series,series,coeff_mk,
      coeff_mk,coeff_mk,one_pow,mul_one]
  have hz : count 0 = 0 := by simp [count]
  have hd : ∀ n, (count (n+1) : ℚ) = 1*(count n : ℚ) + (6*3^n-5) := by
    intro n
    have hh : (count (n+1) : ℚ) + 5 = count n + 6*3^n := by exact_mod_cast step n
    linarith
  simpa only [G,map_one,one_mul,hz,Nat.cast_zero,map_zero,zero_add,he]
    using diff (fun n => (count n : ℚ)) (fun n => 6*3^n-5) 1 hd

/-- The empirical generating function in OEIS A339136, with denominator cleared. -/
theorem A339136 :
    (1-X)^2*(1-3*X)*G = X*(1+9*X) := by
  have h3 : (1-3*X)*geometric 3 = 1 := by simpa only [map_ofNat] using geometric_id 3
  have h1 : (1-X)*geometric 1 = 1 := by simpa using geometric_id 1
  calc
    _ = (1-X)*(1-3*X)*((1-X)*G) := by ring
    _ = X*(6*(1-X)*((1-3*X)*geometric 3)-5*(1-3*X)*((1-X)*geometric 1)) := by
      rw [G_step]; ring
    _ = _ := by rw [h3,h1]; ring

#print axioms handshake
#print axioms cycle_cons
#print axioms path_cons
#print axioms nextPath_bij
#print axioms nextCycle_bij
#print axioms closed_form
#print axioms A339136

end PrismCycles
end
