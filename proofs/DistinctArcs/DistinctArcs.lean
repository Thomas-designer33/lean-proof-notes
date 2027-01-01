/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A361529 of Peter Kildeager. Noncrossing partitions with distinct
  block sizes, encoded by writing the size of a block at its vertices.
  Zero separates consecutive partitions of a forest.
-/
module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.Module.End
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace DistinctArcs
noncomputable section
open List

/-- No positive block straddles a zero separator. Two distinct positive
    labels must never alternate at four strictly increasing positions. -/
def Planar (l : List ℕ) : Prop :=
  (∀ a : ℕ, a ≠ 0 → ¬ [a,0,a] <+ l) ∧
  ∀ a c : ℕ, a ≠ 0 → c ≠ 0 → a ≠ c → ¬ [a,c,a,c] <+ l

/-- Positive labels are block sizes. Each size in S occurs exactly as
    many times as its value, and every other positive size is absent. -/
def Profile (S : Finset ℕ) (l : List ℕ) : Prop :=
  ∀ a : ℕ, a ≠ 0 → l.count a = if a ∈ S then a else 0

def Valid (S : Finset ℕ) (r : ℕ) (l : List ℕ) :=
  Planar l ∧ Profile S l ∧ l.count 0 = r

abbrev Forest (S : Finset ℕ) (r : ℕ) := {l : List ℕ // Valid S r l}

variable {a b c r n k : ℕ} {S : Finset ℕ} {l : List ℕ}

def mark (b a : ℕ) := if a = b then 0 else a

theorem mark_eq (ha : mark b c = a) (h : a ≠ 0) : c = a ∧ a ≠ b := by
  unfold mark at ha
  split at ha <;> omega


theorem mark_zero (b : ℕ) : mark b 0 = 0 := by unfold mark; split <;> rfl
theorem mark_self (b : ℕ) : mark b b = 0 := by simp [mark]

theorem unmarked {s : List ℕ} (h : s <+ l.map (mark b)) (h0 : 0 ∉ s) : s <+ l := by
  obtain ⟨v,hv,rfl⟩ := sublist_map_iff.mp h
  have eq : v.map (mark b) = v := by
    refine (map_congr_left (g := id) ?_).trans (map_id v)
    intro i hi
    by_cases he : i = b
    · exact False.elim (h0 (mem_map.mpr ⟨i,hi,by rw [he,mark_self]⟩))
    · exact ite_eq_right he
  rwa [eq]

theorem split_gap (ha : a ≠ 0) (h : [a,0,a] <+ l.map (mark b)) :
    a ≠ b ∧ ([a,0,a] <+ l ∨ [a,b,a] <+ l) := by
  obtain ⟨v,hv,he⟩ := sublist_map_iff.mp h
  obtain ⟨i,v,rfl,hi,hv'⟩ := map_eq_cons_iff.mp he.symm
  obtain ⟨j,v,rfl,hj,hv'⟩ := map_eq_cons_iff.mp hv'
  obtain ⟨k,v,rfl,hk,hv'⟩ := map_eq_cons_iff.mp hv'
  have vi := mark_eq hi ha
  have vk := mark_eq hk ha
  have vn : v = [] := map_eq_nil_iff.mp hv'
  rw [vi.1,vk.1,vn] at hv
  refine ⟨vi.2,?_⟩
  by_cases he : j = b
  · right; rwa [he] at hv
  · have h0 : j = 0 := (ite_eq_right he).symm.trans hj
    left; rwa [h0] at hv

/-- Removing the first block makes its remaining vertices separators.
    The old separators all come later, so the operation is reversible. -/
theorem peel_planar (hb : b ≠ 0) :
    Planar (b::l) ↔ Planar (l.map (mark b)) ∧ ¬ [0,b] <+ l := by
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,fun hx => h.1 b hb (hx.cons_cons b)⟩
    · intro a ha hs
      obtain ⟨hne,hx|hx⟩ := split_gap ha hs
      · exact h.1 a ha (hx.cons b)
      · exact h.2 b a hb ha hne.symm (hx.cons_cons b)
    · intro a c ha hc hne hx
      exact h.2 a c ha hc hne ((unmarked hx (by simp [ha.symm,hc.symm])).cons b)
  · rintro ⟨h,ho⟩
    have guard (a : ℕ) (ha : a ≠ 0) (hne : a ≠ b) : ¬ [a,b,a] <+ l := by
      intro hx
      exact h.1 a ha (by simpa [mark,hne] using hx.map (mark b))
    constructor
    · intro a ha hs
      by_cases he : a = b
      · subst a
        exact ho (cons_sublist_cons.mp hs)
      · have ht := (cons_sublist_cons'.mp hs).resolve_right (fun e => he e.1)
        apply h.1 a ha
        simpa only [map_cons,map_nil,mark_zero,show mark b a = a from ite_eq_right he]
          using ht.map (mark b)
    · intro a c ha hc hne hs
      by_cases he : a = b
      · subst a
        exact guard c hc hne.symm (cons_sublist_cons.mp hs)
      have ht := (cons_sublist_cons'.mp hs).resolve_right (fun e => he e.1)
      by_cases hf : c = b
      · subst c
        exact guard a ha he ((show [a,b,a] <+ [a,b,a,b] by simp).trans ht)
      · apply h.2 a c ha hc hne
        simpa [mark,he,hf] using ht.map (mark b)

theorem zero_head : Planar (0::l) ↔ Planar l := by
  constructor
  · intro h
    exact ⟨fun a ha h' => h.1 _ ha (h'.cons _),
      fun a c ha hc hne h' => h.2 _ _ ha hc hne (h'.cons _)⟩
  · intro h
    exact ⟨fun a ha h' => h.1 _ ha ((cons_sublist_cons'.mp h').resolve_right
        (fun e => ha e.1)),
      fun a c ha hc hne h' => h.2 _ _ ha hc hne ((cons_sublist_cons'.mp h').resolve_right
        (fun e => ha e.1))⟩

/-- Recolor the first k zero separators. -/
def paint (b : ℕ) : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _+1, [] => []
  | k+1, a::l => if a = 0 then b :: paint b k l else a :: paint b (k+1) l

theorem mark_absent (h : b ∉ l) : l.map (mark b) = l := by
  refine (map_congr_left (g := id) ?_).trans (map_id l)
  intro i hi
  exact ite_eq_right (show i ≠ b by rintro rfl; contradiction)

theorem paint_spec (hb : b ≠ 0) (hl : b ∉ l) (hk : k ≤ l.count 0) :
    (paint b k l).map (mark b) = l ∧ (paint b k l).count b = k ∧
    ¬ [0,b] <+ paint b k l := by
  induction l generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    simp [paint]
  | cons a l ih =>
    have ha : b ≠ a := fun he => hl (mem_cons.mpr (.inl he))
    have hb' : b ∉ l := fun he => hl (mem_cons.mpr (.inr he))
    cases k with
    | zero =>
      exact ⟨mark_absent hl,count_eq_zero_of_not_mem hl,
        fun h => hl (h.subset (by simp))⟩
    | succ k =>
      rw [paint]
      split
      · subst a
        obtain ⟨h1,h2,h3⟩ := ih hb' (k := k) (by simpa using hk)
        rw [map_cons,h1,mark_self,count_cons,cons_sublist_cons']
        simp [h2,h3,hb.symm]
      · rename_i ha0
        obtain ⟨h1,h2,h3⟩ := ih hb' (k := k+1) (by simpa [count_cons,ha0] using hk)
        rw [map_cons,h1,count_cons,cons_sublist_cons']
        simp [mark,ha.symm,h2,h3,Ne.symm ha0]

theorem paint_mark (hb : b ≠ 0) (hl : ¬ [0,b] <+ l) :
    paint b (l.count b) (l.map (mark b)) = l := by
  induction l with
  | nil => simp [paint]
  | cons a l ih =>
    rw [cons_sublist_cons',singleton_sublist] at hl
    have h := ih (fun h => hl (Or.inl h))
    by_cases he : a = b
    · subst a
      simp only [count_cons_self,map_cons,mark_self,paint,ite_true,h]
    by_cases ha : a = 0
    · subst a
      have hm : b ∉ 0 :: l := by simp [hb,show b ∉ l from fun h => hl (.inr ⟨rfl,h⟩)]
      rw [mark_absent hm,count_eq_zero_of_not_mem hm,paint]
    · rw [count_cons,map_cons,show mark b a = a from ite_eq_right he]
      simp only [beq_iff_eq,ite_eq_right he,add_zero]
      generalize l.count b = k at h ⊢
      cases k <;> simp [paint,ha] at h ⊢ <;> exact h

theorem mark_counts (hb : b ≠ 0) (l : List ℕ) :
    (l.map (mark b)).count 0 = l.count 0 + l.count b ∧
    (l.map (mark b)).count b = 0 ∧
    ∀ a : ℕ, a ≠ 0 → a ≠ b → (l.map (mark b)).count a = l.count a := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    rw [map_cons]
    by_cases he : i = b
    · subst i
      rw [mark_self]
      refine ⟨by simp [h1,hb,add_assoc],by simp [h2,hb.symm],?_⟩
      intro a ha he
      simp [ha.symm,he.symm,h3 a ha he]
    · rw [show mark b i = i from ite_eq_right he]
      refine ⟨?_,by simp [he,h2],?_⟩
      · simp only [count_cons,beq_iff_eq,ite_eq_right he,h1]; omega
      · intro a ha he
        rw [count_cons,count_cons,h3 a ha he]

theorem consume (hb : b ≠ 0) :
    Valid S r (b::l) ↔ b ∈ S ∧ l.count b = b-1 ∧ ¬ [0,b] <+ l ∧
      Valid (S.erase b) (r+b-1) (l.map (mark b)) := by
  obtain ⟨h0,he,hc⟩ := mark_counts hb l
  have hZ : (b::l).count 0 = l.count 0 := by simp [hb]
  constructor
  · rintro ⟨hp,hs,hr⟩
    have hx := hs b hb
    rw [count_cons_self] at hx
    have hmem : b ∈ S := by split at hx <;> first | assumption | omega
    rw [ite_eq_left hmem] at hx
    obtain ⟨h1,h2⟩ := (peel_planar hb).mp hp
    refine ⟨hmem,by omega,h2,h1,?_,by omega⟩
    intro a ha
    by_cases h : a = b
    · subst a; simpa using he
    · rw [hc a ha h]
      simpa [Finset.mem_erase,h,Ne.symm h] using hs a ha
  · rintro ⟨hmem,hn,ho,hp,hs,hr⟩
    refine ⟨(peel_planar hb).mpr ⟨hp,ho⟩,?_,by omega⟩
    intro a ha
    by_cases h : a = b
    · subst a
      rw [count_cons_self,ite_eq_left hmem]
      omega
    · have hx := hs a ha
      rw [hc a ha h] at hx
      simpa [Finset.mem_erase,h,Ne.symm h] using hx

theorem skip : Valid S (r+1) (0::l) ↔ Valid S r l := by
  have hP : Profile S (0::l) ↔ Profile S l := by
    constructor <;> intro h a ha <;> simpa [ha.symm] using h a ha
  simp only [Valid,zero_head,hP,count_cons_self,Nat.add_right_cancel_iff]

theorem cannot_empty (hs : S.Nonempty) (h : Valid S r []) (h0 : 0 ∉ S) : False := by
  obtain ⟨b,hb⟩ := hs
  have hb' : b ≠ 0 := by rintro rfl; contradiction
  have := h.2.1 b hb'
  simp [hb,hb'.symm] at this

abbrev Branch (S : Finset ℕ) (r : ℕ) :=
  Σ b : S, Forest (S.erase b.val) (r+b.val-1)

theorem positive (h0 : 0 ∉ S) (b : S) : b.val ≠ 0 :=
  fun h => h0 (h ▸ b.property)

theorem fresh (b : S) (y : Forest (S.erase b.val) (r+b.val-1)) (hb : b.val ≠ 0) :
    b.val ∉ y.val := by
  have h := y.property.2.1 b.val hb
  intro hm
  have hc := count_pos_iff.mpr hm
  simp at h
  omega

def glue (h0 : 0 ∉ S) (y : Branch S r) : Forest S r := by
  obtain ⟨b,y⟩ := y
  have hb := positive h0 b
  have hc := y.property.2.2
  have hs := paint_spec hb (fresh b y hb) (k := b.val-1) (by omega)
  exact ⟨b.val :: paint b.val (b.val-1) y.val,
    (consume hb).mpr ⟨b.property,hs.2.1,hs.2.2,by rw [hs.1]; exact y.property⟩⟩

theorem glue_injective (h0 : 0 ∉ S) : Function.Injective (glue (r := r) h0) := by
  rintro ⟨b,y⟩ ⟨c,z⟩ h
  have he := congrArg Subtype.val h
  change b.val :: paint b.val (b.val-1) y.val = c.val :: paint c.val (c.val-1) z.val at he
  obtain ⟨h1,h2⟩ := List.cons.inj he
  have : b = c := Subtype.ext h1
  subst c
  have hb := positive h0 b
  have hx := congrArg (List.map (mark b.val)) h2
  rw [(paint_spec hb (fresh b y hb) (by rw [y.property.2.2];omega)).1,
      (paint_spec hb (fresh b z hb) (by rw [z.property.2.2];omega)).1] at hx
  have : y = z := Subtype.ext hx
  subst z
  rfl

theorem glue_preimage (h0 : 0 ∉ S) (hb : b ≠ 0) (hl : Valid S r (b::l)) :
    ∃ y : Branch S r, glue h0 y = ⟨b::l,hl⟩ := by
  obtain ⟨hmem,hc,ho,hv⟩ := (consume hb).mp hl
  refine ⟨⟨⟨b,hmem⟩,⟨l.map (mark b),hv⟩⟩,?_⟩
  apply Subtype.ext
  change b :: paint b (b-1) (l.map (mark b)) = b::l
  rw [← hc,paint_mark hb ho]

def prefixZero (y : Forest S r) : Forest S (r+1) := ⟨0::y.val,skip.mpr y.property⟩

theorem separate (h0 : 0 ∉ S) (x : Forest S r) (y : Branch S (r+1)) :
    prefixZero x ≠ glue h0 y := by
  obtain ⟨b,y⟩ := y
  intro h
  have he := congrArg Subtype.val h
  change 0::x.val = b.val :: paint b.val (b.val-1) y.val at he
  exact positive h0 b (List.cons.inj he).1.symm

def singleEquiv (h0 : 0 ∉ S) (hs : S.Nonempty) : Branch S 0 ≃ Forest S 0 :=
  Equiv.ofBijective (glue h0) ⟨glue_injective h0, by
    rintro ⟨_|⟨b,l⟩,hl⟩
    · exact (cannot_empty hs hl h0).elim
    · have hb : b ≠ 0 := by
        intro h
        subst b
        have := hl.2.2
        simp at this
      exact glue_preimage h0 hb hl⟩

def moreEquiv (h0 : 0 ∉ S) (r : ℕ) :
    Forest S r ⊕ Branch S (r+1) ≃ Forest S (r+1) :=
  Equiv.ofBijective (Sum.elim prefixZero (glue h0)) (by
    constructor
    · rintro (x|x) (y|y) h
      · have he : 0::x.val = 0::y.val := congrArg Subtype.val h
        exact congrArg Sum.inl (Subtype.ext (List.cons.inj he).2)
      · exact (separate h0 x y h).elim
      · exact (separate h0 y x h.symm).elim
      · exact congrArg Sum.inr (glue_injective h0 h)
    · rintro ⟨_|⟨b,l⟩,hl⟩
      · have := hl.2.2
        simp at this
      · by_cases hb : b = 0
        · subst b
          exact ⟨Sum.inl ⟨l,skip.mp hl⟩,rfl⟩
        · obtain ⟨y,he⟩ := glue_preimage h0 hb hl
          exact ⟨Sum.inr y,he⟩)

def size (S : Finset ℕ) := ∑ b ∈ S, b
def G (S : Finset ℕ) (r : ℕ) := Nat.card (Forest S r)

theorem empty_only (x : Forest ∅ r) : x.val = List.replicate r 0 := by
  have h : ∀ b ∈ x.val, b = 0 := by
    intro b hb
    by_contra h
    have he := x.property.2.1 b h
    have hp := count_pos_iff.mpr hb
    simp at he
    omega
  have he := eq_replicate_of_mem h
  have hc := x.property.2.2
  rw [he] at hc
  simp at hc
  rwa [hc] at he

def blanks (r : ℕ) : Forest ∅ r := by
  have h : Valid ∅ r (List.replicate r 0) := by
    induction r with
    | zero => simp [Valid,Planar,Profile]
    | succ r ih => rw [replicate_succ]; exact skip.mpr ih
  exact ⟨_,h⟩

instance (r : ℕ) : Unique (Forest ∅ r) where
  default := blanks r
  uniq x := Subtype.ext (empty_only x)

theorem forest_finite (h0 : 0 ∉ S) (r : ℕ) : Finite (Forest S r) := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|hs
    · subst S; infer_instance
    have branch (t : ℕ) : Finite (Branch S t) := by
      have (b : S) : Finite (Forest (S.erase b.val) (t+b.val-1)) :=
        ih _ (Finset.erase_ssubset b.property) (by simp [h0]) _
      infer_instance
    induction r with
    | zero =>
      have := branch 0
      exact Finite.of_equiv _ (singleEquiv h0 hs)
    | succ r ih =>
      have := branch (r+1)
      exact Finite.of_equiv _ (moreEquiv h0 r)

theorem empty_count (r : ℕ) : G ∅ r = 1 := Nat.card_unique

theorem branch_count (h0 : 0 ∉ S) (r : ℕ) : Nat.card (Branch S r) =
    ∑ b ∈ S, G (S.erase b) (r+b-1) := by
  have (b : S) : Finite (Forest (S.erase b.val) (r+b.val-1)) :=
    forest_finite (by simp [h0]) _
  unfold Branch G
  rw [Nat.card_sigma]
  exact Finset.sum_attach S (fun b => Nat.card (Forest (S.erase b) (r+b-1)))

theorem first_count (h0 : 0 ∉ S) (hs : S.Nonempty) :
    G S 0 = ∑ b ∈ S, G (S.erase b) (0+b-1) :=
  (Nat.card_congr (singleEquiv h0 hs).symm).trans (branch_count h0 0)

theorem next_count (h0 : 0 ∉ S) (r : ℕ) :
    G S (r+1) = G S r + ∑ b ∈ S, G (S.erase b) (r+1+b-1) := by
  have := forest_finite h0 r
  have (b : S) : Finite (Forest (S.erase b.val) (r+1+b.val-1)) :=
    forest_finite (by simp [h0]) _
  unfold G
  rw [Nat.card_congr (moreEquiv h0 r).symm,Nat.card_sum,branch_count h0]
  rfl


theorem size_lower (h0 : 0 ∉ S) : S.card ≤ size S := by
  have h : (∑ _ ∈ S, 1 : ℕ) ≤ ∑ b ∈ S, b :=
    Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (fun he => h0 (he ▸ hi))
  simpa [size] using h

theorem erase_size (hb : b ∈ S) : size (S.erase b) + b = size S :=
  Finset.sum_erase_add S (fun i => i) hb

def form (S : Finset ℕ) (r : ℕ) : ℕ :=
  if S.card = 0 then 1 else (r+1)*(r+size S).descFactorial (S.card-1)

/-- Splitting off a block of size b increases the number of free
    gaps by b-1. This keeps the sum of the two parameters constant
    across all choices of the first block. -/
theorem sum_form (h0 : 0 ∉ S) (hs : S.Nonempty) (r : ℕ) :
    (∑ b ∈ S, form (S.erase b) (r+b-1)) =
    if S.card = 1 then 1 else (S.card*r+size S)*(r+size S-1).descFactorial (S.card-2) := by
  have hc := Finset.card_pos.mpr hs
  by_cases h1 : S.card = 1
  · have ht (b : ℕ) (hb : b ∈ S) : form (S.erase b) (r+b-1) = 1 := by
      simp [form,Finset.card_erase_of_mem hb,h1]
    rw [Finset.sum_congr rfl ht,ite_eq_left h1]
    simp [h1]
  rw [ite_eq_right h1]
  let d := (r+size S-1).descFactorial (S.card-2)
  have ht (b : ℕ) (hb : b ∈ S) : form (S.erase b) (r+b-1) = (r+b)*d := by
    have hp : b ≠ 0 := by rintro rfl; contradiction
    have he := erase_size hb
    unfold form d
    rw [Finset.card_erase_of_mem hb,ite_eq_right (by omega),show r+b-1+1 = r+b by omega,
      show r+b-1+size (S.erase b) = r+size S-1 by omega,Nat.sub_sub]
  rw [Finset.sum_congr rfl ht,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const]
  simp [size,d]

theorem form_first (h0 : 0 ∉ S) (hs : S.Nonempty) :
    form S 0 = ∑ b ∈ S, form (S.erase b) (0+b-1) := by
  have hc := Finset.card_pos.mpr hs
  have hn := size_lower h0
  rw [sum_form h0 hs,form,ite_eq_right hc.ne']
  by_cases h : S.card = 1
  · simp [h]
  · rw [ite_eq_right h]
    simp only [zero_add,one_mul,mul_zero]
    rw [show S.card-1 = S.card-2+1 by omega]
    have he := Nat.succ_descFactorial_succ (size S-1) (S.card-2)
    rw [show size S-1+1 = size S by omega] at he
    exact he

theorem form_next (h0 : 0 ∉ S) (hs : S.Nonempty) (r : ℕ) :
    form S (r+1) = form S r + ∑ b ∈ S, form (S.erase b) (r+1+b-1) := by
  have hc := Finset.card_pos.mpr hs
  have hn := size_lower h0
  rw [sum_form h0 hs]
  unfold form
  simp only [ite_eq_right hc.ne']
  by_cases h : S.card = 1
  · simp [h]
  rw [ite_eq_right h,show r+1+size S = r+size S+1 by omega,Nat.add_sub_cancel,
    show S.card-1 = S.card-2+1 by omega,Nat.succ_descFactorial_succ,Nat.descFactorial_succ]
  have he : r+size S-(S.card-2)+S.card = r+size S+2 := by omega
  have eq : (r+1+1)*(r+size S+1) =
      (r+1)*(r+size S-(S.card-2))+(S.card*(r+1)+size S) := by
    nlinarith only [he,congrArg (fun t => r*t) he]
  rw [← mul_assoc,← mul_assoc,← add_mul,eq]

/-- Kreweras's formula for distinct block sizes, extended to ordered
    forests. The parameter r counts the separators, so there are r+1
    components, some of which may be empty. -/
theorem forest_formula (h0 : 0 ∉ S) (r : ℕ) : G S r = form S r := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|hs
    · subst S; simp [empty_count,form]
    have hstep (b : ℕ) (hb : b ∈ S) (i : ℕ) :
        G (S.erase b) i = form (S.erase b) i :=
      ih _ (Finset.erase_ssubset hb) (by simp [h0]) _
    induction r with
    | zero =>
      rw [first_count h0 hs,form_first h0 hs]
      exact Finset.sum_congr rfl (fun b hb => hstep b hb _)
    | succ r hr =>
      rw [next_count h0,form_next h0 hs,hr]
      exact congrArg _ (Finset.sum_congr rfl (fun b hb => hstep b hb _))

theorem kreweras (h0 : 0 ∉ S) : G S 0 = (size S).descFactorial (S.card-1) := by
  rw [forest_formula h0,form]
  split
  · rename_i h
    simp [h]
  · simp

/-- The set S is recoverable from the word. The length is exactly the
    sum of the labels, counted once per block. -/
theorem canonical (h0 : 0 ∉ S) (h : Valid S 0 l) :
    l.toFinset = S ∧ l.length = size S := by
  have hs : l.toFinset = S := by
    ext b
    rw [List.mem_toFinset,← count_pos_iff]
    by_cases hb : b = 0
    · subst b; simp [h.2.2,h0]
    · rw [h.2.1 b hb]
      by_cases he : b ∈ S
      · simp [he,Nat.pos_of_ne_zero hb]
      · simp [he]
  refine ⟨hs,?_⟩
  rw [← List.sum_toFinset_count_eq_length,hs]
  apply Finset.sum_congr rfl
  intro b hb
  exact (h.2.1 b (fun he => h0 (he ▸ hb))).trans (ite_eq_left hb)

/-- Profiles are finite because every block size lies between 1 and n. -/
theorem profiles_finite (n : ℕ) :
    Set.Finite {S : Finset ℕ | 0 ∉ S ∧ size S = n} := by
  apply (Set.finite_Iic (Finset.range (n+1))).subset
  intro S hs
  change S ⊆ Finset.range (n+1)
  intro b hb
  rw [Finset.mem_range]
  have := erase_size hb
  have : size S = n := hs.2
  omega

def profiles (n : ℕ) := (profiles_finite n).toFinset
theorem mem_profiles : S ∈ profiles n ↔ 0 ∉ S ∧ size S = n := Set.Finite.mem_toFinset _

/-- Each partition has a unique profile, and each block bears its
    own size as its label. -/
abbrev NC (n : ℕ) := Σ s : ↥(profiles n), Forest s.val 0
def A (n : ℕ) := Nat.card (NC n)

def sizes (n k : ℕ) := (profiles n).filter (fun s => s.card = k)
def D (n k : ℕ) := (sizes n k).card

theorem mem_sizes : S ∈ sizes n k ↔ (0 ∉ S ∧ size S = n) ∧ S.card = k := by
  simp only [sizes,Finset.mem_filter,mem_profiles]

theorem expansion (n t : ℕ) (ht : n ≤ t) :
    A n = ∑ k ∈ Finset.range (t+1), D n k * n.descFactorial (k-1) := by
  have h0 (s : ↥(profiles n)) : 0 ∉ s.val := (mem_profiles.mp s.property).1
  have (s : ↥(profiles n)) : Finite (Forest s.val 0) := forest_finite (h0 s) _
  have hmap : Set.MapsTo (fun s : Finset ℕ => s.card) ↑(profiles n) ↑(Finset.range (t+1)) := by
    intro S hs
    obtain ⟨h1,h2⟩ := mem_profiles.mp hs
    have := size_lower h1
    exact Finset.mem_range.mpr (show S.card < t+1 by omega)
  unfold A NC
  rw [Nat.card_sigma]
  calc
    _ = ∑ S ∈ profiles n, G S 0 := Finset.sum_attach _ (fun S => G S 0)
    _ = ∑ k ∈ Finset.range (t+1), ∑ S ∈ sizes n k, G S 0 :=
        (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h (S : Finset ℕ) (hs : S ∈ sizes n k) : G S 0 = n.descFactorial (k-1) := by
        obtain ⟨⟨h1,h2⟩,h3⟩ := mem_sizes.mp hs
        rw [kreweras h1,h2,h3]
      rw [Finset.sum_congr rfl h,Finset.sum_const,smul_eq_mul]
      rfl


def bump (S : Finset ℕ) := S.image Nat.succ

theorem bump_inj : Function.Injective bump := Finset.image_injective Nat.succ_injective

theorem bump_properties (S : Finset ℕ) :
    0 ∉ bump S ∧ (bump S).card = S.card ∧ size (bump S) = size S + S.card := by
  refine ⟨by simp [bump],Finset.card_image_of_injective _ Nat.succ_injective,?_⟩
  unfold size bump
  rw [Finset.sum_image Nat.succ_injective.injOn]
  simp [Nat.succ_eq_add_one,Finset.sum_add_distrib]

/-- Subtract one from each part. A zero either appears once or is absent. -/
theorem split_sizes (n k : ℕ) :
    sizes (n+(k+1)) (k+1) =
      ((sizes n (k+1)) ∪ (sizes n k).image (insert 0)).image bump := by
  ext S
  constructor
  · intro hs
    obtain ⟨⟨h0,hN⟩,hK⟩ := mem_sizes.mp hs
    let V := S.image Nat.pred
    have hv : bump V = S := by
      unfold V bump
      rw [Finset.image_image]
      have he : ∀ b ∈ S, (Nat.succ ∘ Nat.pred) b = id b := by
        intro b hb
        exact Nat.succ_pred (fun h => h0 (h ▸ hb))
      rw [Finset.image_congr he, Finset.image_id]
    have hp := bump_properties V
    rw [hv] at hp
    have hvc : V.card = k+1 := by omega
    have hvn : size V = n := by omega
    refine Finset.mem_image.mpr ⟨V,Finset.mem_union.mpr ?_,hv⟩
    by_cases hz : 0 ∈ V
    · right
      refine Finset.mem_image.mpr ⟨V.erase 0,mem_sizes.mpr ?_,Finset.insert_erase hz⟩
      have := erase_size hz
      exact ⟨⟨by simp,by omega⟩,by rw [Finset.card_erase_of_mem hz,hvc,Nat.add_sub_cancel]⟩
    · left
      exact mem_sizes.mpr ⟨⟨hz,hvn⟩,hvc⟩
  · intro hs
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨h0,hc,hb⟩ := bump_properties V
    have hv : size V = n ∧ V.card = k+1 := by
      rcases Finset.mem_union.mp hV with hv|hv
      · obtain ⟨⟨_,h1⟩,h2⟩ := mem_sizes.mp hv
        exact ⟨h1,h2⟩
      · obtain ⟨W,hw,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨⟨hn,h1⟩,h2⟩ := mem_sizes.mp hw
        refine ⟨?_,by rw [Finset.card_insert_of_notMem hn,h2]⟩
        unfold size at h1 ⊢
        rw [Finset.sum_insert hn,zero_add,h1]
    exact mem_sizes.mpr ⟨⟨h0,by omega⟩,by omega⟩

theorem D_step (n k : ℕ) : D (n+(k+1)) (k+1) = D n (k+1) + D n k := by
  have disj : Disjoint (sizes n (k+1)) ((sizes n k).image (insert 0)) := by
    refine Finset.disjoint_left.mpr ?_
    intro T ht he
    obtain ⟨W,_,rfl⟩ := Finset.mem_image.mp he
    exact (mem_sizes.mp ht).1.1 (Finset.mem_insert_self 0 W)
  have hinj : Set.InjOn (insert 0 : Finset ℕ → Finset ℕ) (sizes n k) := by
    intro U hu V hv he
    have h0 := (mem_sizes.mp hu).1.1
    have h1 := (mem_sizes.mp hv).1.1
    simpa [h0,h1] using congrArg (fun t : Finset ℕ => t.erase 0) he
  unfold D
  rw [split_sizes,Finset.card_image_of_injective _ bump_inj,
    Finset.card_union_of_disjoint disj,Finset.card_image_of_injOn hinj]


/-- There is no partition of a positive total into zero parts. -/
theorem D_zero (n : ℕ) : D (n+1) 0 = 0 := by
  unfold D
  rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  intro S hS
  obtain ⟨⟨_,h⟩,hc⟩ := mem_sizes.mp hS
  rw [Finset.card_eq_zero.mp hc] at h
  simp [size] at h

variable {p L : ℕ}
abbrev Seq (p : ℕ) := ℕ → ZMod p
abbrev Op (p : ℕ) := AddMonoid.End (Seq p)

/-- Translate a sequence to the left by L positions. -/
def shift (p L : ℕ) : Op p where
  toFun f n := f (n+L)
  map_zero' := rfl
  map_add' _ _ := rfl

def diff (p L : ℕ) : Op p := shift p L - 1

def parts (p k : ℕ) : Seq p := fun n => D (n+1) k

theorem difference_step (p k : ℕ) :
    diff p (k+1) (parts p (k+1)) = parts p k := by
  funext n
  change (D (n+(k+1)+1) (k+1) : ZMod p) - D (n+1) (k+1) = D (n+1) k
  rw [show n+(k+1)+1 = n+1+(k+1) by omega,D_step,Nat.cast_add,add_sub_cancel_left]

theorem diffs_commute (p i j : ℕ) : Commute (diff p i) (diff p j) := by
  change diff p i * diff p j = diff p j * diff p i
  apply AddMonoidHom.ext
  intro f
  funext n
  change (f (n+i+j) - f (n+i)) - (f (n+j) - f n) =
    (f (n+j+i) - f (n+j)) - (f (n+i) - f n)
  rw [show n+i+j = n+j+i by omega]
  ring

theorem diff_mul {f : Seq p} {d : ℕ} (h : diff p d f = 0) (hd : d ∣ L) :
    diff p L f = 0 := by
  have he (n : ℕ) : f (n+d) = f n := sub_eq_zero.mp (congrFun h n)
  obtain ⟨k,rfl⟩ := hd
  funext n
  change f (n+d*k) - f n = 0
  apply sub_eq_zero.mpr
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,he,ih]

/-- Each additional distinct part raises the degree of finite
    differencing by at most one. -/
theorem annihilate (p L k : ℕ) (hL : ∀ d : ℕ, 1 ≤ d → d ≤ k → d ∣ L) :
    (diff p L ^ k) (parts p k) = 0 := by
  induction k with
  | zero =>
    rw [pow_zero]
    change parts p 0 = 0
    funext n
    simp [parts,D_zero]
  | succ k ih =>
    rw [pow_succ']
    change diff p L ((diff p L ^ k) (parts p (k+1))) = 0
    apply diff_mul (d := k+1) _ (hL _ (by omega) le_rfl)
    have hc := ((diffs_commute p (k+1) L).pow_right k).eq
    change (diff p (k+1) * diff p L ^ k) (parts p (k+1)) = 0
    rw [hc]
    change (diff p L ^ k) (diff p (k+1) (parts p (k+1))) = 0
    rw [difference_step]
    exact ih (fun d hd h => hL d hd (by omega))

theorem shift_power (p L k : ℕ) (f : Seq p) (n : ℕ) :
    (shift p L ^ k) f n = f (n+k*L) := by
  induction k generalizing n with
  | zero => rw [pow_zero,Nat.zero_mul,Nat.add_zero]; rfl
  | succ k ih =>
    rw [pow_succ']
    change (shift p L ^ k) f (n+L) = _
    rw [ih,Nat.succ_mul,show n+L+k*L = n+(k*L+L) by omega]

/-- In characteristic p, p equal finite differences are one
    difference over p times the distance. -/
theorem diff_prime (hp : p.Prime) (L : ℕ) :
    diff p L ^ p = diff p (p*L) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : Nontrivial (Op p) := by
    refine ⟨0,1,fun he => ?_⟩
    exact (zero_ne_one : (0 : ZMod p) ≠ 1) (congrArg (fun u : Op p => u (fun _ => 1) 0) he)
  have hc : CharP (Op p) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    apply AddMonoidHom.ext
    intro f
    funext n
    change (p • f) n = 0
    rw [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  unfold diff
  rw [sub_pow_char_of_commute p (Commute.one_right _),one_pow]
  congr 1
  apply AddMonoidHom.ext
  intro f
  funext n
  exact shift_power p L p f n

theorem D_period (hp : p.Prime) (hL : ∀ d : ℕ, 1 ≤ d → d ≤ p → d ∣ L)
    (hk : k ≤ p) (hn : 0 < n) :
    (D (n+p*L) k : ZMod p) = D n k := by
  have hz := annihilate p L k fun d hd he => hL d hd (he.trans hk)
  have h : (diff p L ^ p) (parts p k) = 0 := by
    rw [show diff p L ^ p = diff p L ^ (p-k+k) by rw [Nat.sub_add_cancel hk],pow_add]
    change (diff p L ^ (p-k)) ((diff p L ^ k) (parts p k)) = 0
    rw [hz,map_zero]
  rw [diff_prime hp] at h
  have hh := congrFun h (n-1)
  change (D (n-1+p*L+1) k : ZMod p) - D (n-1+1) k = 0 at hh
  rw [show n-1+p*L+1 = n+p*L by omega, Nat.sub_add_cancel hn] at hh
  exact sub_eq_zero.mp hh

theorem df_succ (p n k : ℕ) :
    (n.descFactorial (k+1) : ZMod p) = (n-k : ZMod p) * n.descFactorial k := by
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  rcases le_or_gt k n with h|h
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h,Nat.cast_zero,mul_zero,mul_zero]

theorem df_period (p n k L : ℕ) :
    ((n+p*L).descFactorial k : ZMod p) = n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [df_succ,df_succ,ih,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]

theorem residue (hp : 0 < p) (n : ℕ) :
    (A n : ZMod p) = ∑ k ∈ Finset.range (p+1),
      (D n k : ZMod p) * n.descFactorial (k-1) := by
  rw [expansion n (n+p) (by omega),Nat.cast_sum]
  simp only [Nat.cast_mul]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro k _ hk
  simp only [Finset.mem_range] at hk
  have hd := (Nat.dvd_factorial hp (show p ≤ k-1 by omega)).trans
    (Nat.factorial_dvd_descFactorial n (k-1))
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,mul_zero]

theorem singleton_count (hn : 0 < n) : D n 1 = 1 := by
  have h : sizes n 1 = {{n}} := by
    ext S
    rw [mem_sizes,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_,he⟩,hc⟩
      obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp hc
      simp [size] at he
      rw [he]
    · rintro rfl
      simp [size,hn.ne]
  rw [D,h,Finset.card_singleton]

theorem empty_partition : A 0 = 1 := by
  have h : sizes 0 0 = {∅} := by
    ext S
    simp only [mem_sizes,Finset.card_eq_zero,Finset.mem_singleton]
    exact ⟨fun h => h.2,by rintro rfl; simp [size]⟩
  rw [expansion 0 0 le_rfl]
  simp [D,h]

theorem multiple (hn : p ∣ n) : (A n : ZMod p) = 1 := by
  rcases n with _|n
  · simp [empty_partition]
  rw [expansion (n+1) (n+1) le_rfl,Nat.cast_sum,Finset.sum_eq_single 1]
  · simp [singleton_count (Nat.succ_pos n)]
  · intro k _ hk
    rw [Nat.cast_mul]
    by_cases h0 : k = 0
    · rw [h0,D_zero,Nat.cast_zero,zero_mul]
    · rw [show k-1 = k-2+1 by omega,Nat.succ_descFactorial_succ,Nat.cast_mul,
        (ZMod.natCast_eq_zero_iff _ _).mpr hn,zero_mul,mul_zero]
  · simp

/-- General prime period: take any common multiple of 1,...,p. -/
theorem period (hp : p.Prime) (hL : ∀ d : ℕ, 1 ≤ d → d ≤ p → d ∣ L) (n : ℕ) :
    A (n+p*L) ≡ A n [MOD p] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  by_cases hn : n = 0
  · subst n
    rw [zero_add,multiple (dvd_mul_right _ _),empty_partition,Nat.cast_one]
  rw [residue hp.pos,residue hp.pos]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [D_period hp hL hk' (by omega : 0 < n),df_period]

theorem factorial_period (hp : p.Prime) (n : ℕ) :
    A (n+p*p.factorial) ≡ A n [MOD p] :=
  period hp (fun _ hd he => Nat.dvd_factorial hd he) n

/-- Both observations in OEIS A361529. -/
theorem kildeager (n : ℕ) :
    A (n+4) ≡ A n [MOD 2] ∧ A (n+18) ≡ A n [MOD 3] :=
  ⟨factorial_period Nat.prime_two n,factorial_period Nat.prime_three n⟩

#print axioms canonical
#print axioms peel_planar
#print axioms forest_finite
#print axioms singleEquiv
#print axioms moreEquiv
#print axioms forest_formula
#print axioms kreweras
#print axioms expansion
#print axioms D_step
#print axioms annihilate
#print axioms diff_prime
#print axioms D_period
#print axioms residue
#print axioms multiple
#print axioms period
#print axioms kildeager

end
end DistinctArcs
end
