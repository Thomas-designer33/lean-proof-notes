/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Start and end distributions of complete paths on a two-row ladder.
  A213478 (index correction), A214119 and the two-row part of A213106.
  Lists start at the terminal vertex, as in LadderPaths.
-/
module
public import LadderPaths
import all LadderPaths
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace LadderEndpoints
open LadderPaths Nat Finset
noncomputable section

variable {x n m : ℕ} {b c r : Bool} {s t : Bits} {u v : V} {p : Walk}

def patterns (m : ℕ) := pack m Sparse
def fixed (m : ℕ) := pack m fun s => Jam s ∧ Sparse s
def allWords (n : ℕ) :=
  ((List.finite_length_le Bool n).subset
    (show {s : Bits | s.length ≤ n ∧ Jam s ∧ Sparse s} ⊆ _ from fun _ h => h.1)).toFinset

theorem patterns_mem : s ∈ patterns m ↔ s.length = m ∧ Sparse s := by
  simp [patterns,pack]

theorem fixed_mem : s ∈ fixed m ↔ s.length = m ∧ Jam s ∧ Sparse s := by
  simp [fixed,pack]

theorem all_mem : s ∈ allWords n ↔ s.length ≤ n ∧ Jam s ∧ Sparse s := by
  simp [allWords]

theorem patterns_step (m : ℕ) :
    (patterns (m+2)).card = (patterns m).card + (patterns (m+1)).card := by
  have h : patterns (m+2) = (patterns m).image (fun s => true::false::s) ∪
      (patterns (m+1)).image (List.cons false) := by
    ext s
    rw [patterns_mem,mem_union,mem_image,mem_image]
    obtain _|⟨a,s⟩ := s
    · simp
    cases a with
    | false => simp [Sparse,patterns_mem]
    | true =>
      obtain _|⟨b,s⟩ := s
      · simp
      simp [Sparse,Free,patterns_mem]
      constructor
      · rintro ⟨hl,rfl,ht⟩; exact ⟨⟨hl,ht⟩,rfl⟩
      · rintro ⟨⟨hl,ht⟩,rfl⟩; exact ⟨hl,rfl,ht⟩
  rw [h]
  exact add_head (List.cons_injective.comp List.cons_injective) List.cons_injective (by simp)

theorem patterns_count (m : ℕ) : (patterns m).card = fib (m+2) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    have h : patterns 0 = {[]} := by ext s; cases s <;> simp [patterns_mem,Sparse]
    simp [h,fib_add_two]
  | one =>
    have h : patterns 1 = (univ : Finset Bool).image (fun a => [a]) := by
      ext s
      rw [patterns_mem,mem_image]
      obtain _|⟨a,_|⟨b,t⟩⟩ := s
      · simp
      · simp [show Sparse [a] from by cases a <;> exact (by simp [Sparse,Free])]
      · simp
    rw [h,Finset.card_image_of_injective _ (by intro a b hh; simpa using hh)]
    simp [fib_add_two]
  | more m ih ih' =>
    rw [patterns_step,ih,ih',fib_add_two (n := m+2)]

/-- Remove the first bit. The missing bit has to be the complement of the second. -/
theorem fixed_count (m : ℕ) : (fixed (m+2)).card = fib (m+3) := by
  rw [← patterns_count (m+1)]
  apply card_bij' (fun s _ => s.tail) (fun s _ => (!(s.headD false))::s)
  · intro s hs
    obtain ⟨hl,_,ht⟩ := fixed_mem.mp hs
    obtain _|⟨a,s⟩ := s
    · simp at hl
    refine patterns_mem.mpr ⟨by simpa using hl,?_⟩
    cases a
    · exact ht
    · exact ht.2
  · intro s hs
    obtain ⟨hl,ht⟩ := patterns_mem.mp hs
    obtain _|⟨a,s⟩ := s
    · simp at hl
    refine fixed_mem.mpr ⟨by rw [List.length_cons,hl],?_,?_⟩
    · simp [Jam]
    · cases a
      · exact ⟨rfl,ht⟩
      · exact ht
  · intro s hs
    obtain ⟨hl,hj,ht⟩ := fixed_mem.mp hs
    obtain _|⟨a,_|⟨b,s⟩⟩ := s <;> simp at hl
    have h : a ≠ b := by
      rintro rfl
      rw [Jam,or_self] at hj
      subst a
      have hf : true = false := ht.1
      contradiction
    simp [Bool.eq_not_of_ne h]
  · intro s _; rfl

theorem fixed_one : fixed 1 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro s hs
  obtain ⟨hl,hj,_⟩ := fixed_mem.mp hs
  have := (jam_size hj).1
  omega

theorem all_step (n : ℕ) :
    (allWords (n+1)).card = (allWords n).card + (fixed (n+1)).card := by
  have hh : allWords (n+1) = allWords n ∪ fixed (n+1) := by
    ext s
    rw [all_mem,mem_union,all_mem,fixed_mem]
    rw [show s.length ≤ n+1 ↔ s.length ≤ n ∨ s.length=n+1 by omega,or_and_right]
  rw [hh,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro s hs ht
  have := (all_mem.mp hs).1
  have := (fixed_mem.mp ht).1
  omega

theorem all_count (hn : 1 ≤ n) : (allWords n).card + 3 = fib (n+3) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have hh : allWords 1 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s hs
      obtain ⟨hl,hj,_⟩ := all_mem.mp hs
      have := (jam_size hj).1
      omega
    simp [hh,fib_add_two]
  | succ n hn ih =>
    obtain _|n := n
    · omega
    rw [all_step,fixed_count,fib_add_two (n := n+3),← ih]
    omega


/-- Completeness rules out walks of fewer than three vertices. -/
theorem three (hn : 2 ≤ n) (h : Complete n p) : 3 ≤ p.length := by
  obtain _|⟨⟨x,b⟩,_|⟨⟨y,c⟩,_|⟨u,p⟩⟩⟩ := p
  · exact (h.2.2 (0,false) (by simp; omega) True.intro).elim
  · have hx : x < n := h.2.1 (x,b) (by simp)
    exact (h.2.2 (x,!b) hx ⟨by simp [Adj],by simp,True.intro⟩).elim
  · have hx : x < n := h.2.1 (x,b) (by simp)
    have ha : (x = y ∧ b ≠ c) ∨ ((x+1=y ∨ y+1=x) ∧ b=c) := h.1.1
    rcases ha with ⟨rfl,hb⟩|⟨ha,rfl⟩
    · let z := if x=0 then 1 else x-1
      have hz : z < n ∧ (z+1=x ∨ x+1=z) := by unfold z; split <;> omega
      apply False.elim (h.2.2 (z,b) hz.1 _)
      exact ⟨.inr ⟨hz.2,rfl⟩,by simp only [List.forall_mem_singleton,apart_iff]; exact
        ⟨by omega,fun _ => hb⟩,h.1⟩
    · apply False.elim (h.2.2 (x,!b) hx _)
      refine ⟨by simp [Adj],?_,h.1⟩
      simp only [List.forall_mem_singleton,apart_iff]
      exact ⟨by omega,fun _ => by simp⟩
  · simp

def parityRow (b : Bool) : Bits → Bool
  | [] => b
  | false::s => parityRow b s
  | true::s => parityRow (!b) s

theorem parity_neg (b : Bool) (s : Bits) : parityRow (!b) s = !(parityRow b s) := by
  induction s generalizing b with
  | nil => rfl
  | cons a s ih => cases a <;> rw [parityRow,parityRow,ih]

theorem parity_twice (b : Bool) (s : Bits) : parityRow (parityRow b s) s = b := by
  induction s generalizing b with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | false => exact ih b
    | true => rw [parityRow,parityRow,parity_neg,ih,Bool.not_not]

theorem last_row (x : ℕ) (b : Bool) (hs : s ≠ []) :
    (run x b s).getLast? = some (x+s.length-1,parityRow b s) := by
  induction s generalizing x b with
  | nil => contradiction
  | cons a s ih =>
    have key (c : Bool) :
        ((x,c)::run (x+1) c s).getLast? = some (x+s.length,parityRow c s) := by
      by_cases hh : s = []
      · subst s; simp [run,parityRow]
      have hne : run (x+1) c s ≠ [] := List.ne_nil_of_mem (run_head hh)
      rw [List.getLast?_cons_of_ne_nil hne,ih _ _ hh,show x+1+s.length-1=x+s.length by omega]
    cases a with
    | false => simp only [run,key,parityRow,List.length_cons,Nat.add_succ,Nat.succ_sub_one]
    | true => simp only [run,List.getLast?_cons_cons,key,parityRow,List.length_cons,Nat.add_succ,
        Nat.succ_sub_one]

def place (n : ℕ) (r b : Bool) (s : Bits) := mirror n r (run 0 b s)

theorem as_code (hs : s ∈ allWords n) : s ∈ codes n (s.length + s.count true) := by
  obtain ⟨hl,hj,hsp⟩ := all_mem.mp hs
  exact code_mem.mpr ⟨hl,hsp,hj,rfl⟩

theorem place_complete (hs : s ∈ allWords n) (r b : Bool) : Complete n (place n r b s) :=
  reverse_col (coded (as_code hs) b).1 r

theorem side (hs : s ∈ allWords n) (r b : Bool) :
    Up (place n r b s) ↔ r = false := by
  have := jam_size (all_mem.mp hs).2.1
  exact detects (by omega) (as_code hs) b r

theorem place_inj {q : Bool} (hs : s ∈ allWords n) (ht : t ∈ allWords n)
    (h : place n r b s = place n q c t) : r = q ∧ b = c ∧ s = t := by
  have hr : r = q := by
    have hf : r = false ↔ q = false := by rw [← side hs r b,h,side ht q c]
    exact Bool.eq_iff_iff.mpr (by simpa using not_congr hf)
  subst q
  unfold place at h
  have he := congrArg (mirror n r) h
  rw [mirror_inv (coded (as_code hs) b).1.2.1,
    mirror_inv (coded (as_code ht) c).1.2.1] at he
  exact ⟨rfl,run_row (all_mem.mp hs).2.1 he⟩

theorem place_surj (hn : 2 ≤ n) (hc : Complete n p) :
    ∃ r b s, s ∈ allWords n ∧ place n r b s = p := by
  have hk := three hn hc
  obtain ⟨⟨r,b,⟨s,hs⟩⟩,he⟩ := (encoding hn hk).2 ⟨p,hc,rfl⟩
  obtain ⟨hl,ht,hj,_⟩ := code_mem.mp hs
  exact ⟨r,b,s,all_mem.mpr ⟨hl,hj,ht⟩,congrArg Subtype.val he⟩

theorem end_vertex (hs : s ∈ allWords n) (r b : Bool) :
    (place n r b s).head? = some (if r then n-1 else 0,b) := by
  have hh : (run 0 b s).head? = some (0,b) := by
    have := (jam_size (all_mem.mp hs).2.1).1
    obtain _|⟨a,s⟩ := s
    · simp at this
    · cases a <;> rfl
  unfold place mirror
  split <;> simp [hh,reflect]

theorem start_vertex (hs : s ∈ allWords n) (r b : Bool) :
    (place n r b s).getLast? = some (if r then n-s.length else s.length-1,parityRow b s) := by
  have hm := (jam_size (all_mem.mp hs).2.1).1
  have hne : s ≠ [] := by intro h; simp [h] at hm
  unfold place mirror
  split
  · rw [List.getLast?_map,last_row _ _ hne]
    simp only [Option.map_some,reflect,Option.some.injEq,Prod.mk.injEq]
    exact ⟨by omega,True.intro⟩
  · rw [last_row _ _ hne,zero_add]

def walks (n : ℕ) :=
  ((univ : Finset Bool) ×ˢ ((univ : Finset Bool) ×ˢ allWords n)).image
    (fun z => place n z.1 z.2.1 z.2.2)

theorem walks_mem (hn : 2 ≤ n) : p ∈ walks n ↔ Complete n p := by
  simp only [walks,mem_image,mem_product,mem_univ,true_and,Prod.exists]
  exact ⟨fun ⟨r,b,s,hs,he⟩ => he ▸ place_complete hs r b,place_surj hn⟩

theorem walks_count (n : ℕ) : (walks n).card = 4*(allWords n).card := by
  rw [walks,Finset.card_image_of_injOn]
  · rw [card_product,card_product]
    simp; omega
  · rintro ⟨r,b,s⟩ hs ⟨q,c,t⟩ ht hh
    have h : s ∈ allWords n := (mem_product.mp (mem_product.mp hs).2).2
    have h' : t ∈ allWords n := (mem_product.mp (mem_product.mp ht).2).2
    obtain ⟨rfl,rfl,rfl⟩ := place_inj h h' hh
    rfl

/-- Columns are zero-based internally. -/
def ends (n x : ℕ) (b : Bool) :=
  ((walks n).filter fun p => p.head? = some (x,b)).card

def starts (n x : ℕ) (b : Bool) :=
  ((walks n).filter fun p => p.getLast? = some (x,b)).card

def half (n : ℕ) := (walks n).card / 2

theorem end_count (hn : 2 ≤ n) (r b : Bool) :
    ends n (if r then n-1 else 0) b = (allWords n).card := by
  unfold ends
  symm
  apply card_bij (fun s _ => place n r b s)
  · exact fun _ hs => mem_filter.mpr ⟨(walks_mem hn).mpr (place_complete hs r b),end_vertex hs r b⟩
  · exact fun _ hs _ ht he => (place_inj hs ht he).2.2
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨q,c,s,hs,rfl⟩ := place_surj hn ((walks_mem hn).mp hp)
    rw [end_vertex hs,Option.some.injEq,Prod.mk.injEq] at he
    obtain ⟨hq,rfl⟩ := he
    have hr : q = r := by
      have hf (u : Bool) : (if u then n-1 else 0) = n-1 ↔ u = true := by
        split <;> simp_all; omega
      exact Bool.eq_iff_iff.mpr (by rw [← hf,hq,hf])
    subst q
    exact ⟨s,hs,rfl⟩

theorem end_interior (hn : 2 ≤ n) (hx : 0 < x) (hr : x < n-1) (b : Bool) :
    ends n x b = 0 := by
  rw [ends,Finset.card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨r,c,s,hs,rfl⟩ := place_surj hn ((walks_mem hn).mp hp)
  rw [end_vertex hs,Option.some.injEq,Prod.mk.injEq] at he
  split at he <;> omega

/-- Using one-based column k, including the reflected half of the rectangle. -/
theorem A214119 (hn : 2 ≤ n) (hk : 1 ≤ x) (hx : x ≤ n) (b : Bool) :
    ends n (x-1) b = if x = 1 ∨ x = n then fib (n+3) - 3 else 0 := by
  have hh := all_count (show 1 ≤ n by omega)
  split
  · next h =>
    rcases h with rfl|rfl
    · exact (end_count hn false b).trans (by omega)
    · exact (end_count hn true b).trans (by omega)
  · exact end_interior hn (by omega) (by omega) b

theorem total_formula (hn : 2 ≤ n) : half n + 6 = 2 * fib (n+3) := by
  rw [half,walks_count]
  have := all_count (show 1 ≤ n by omega)
  omega

theorem A213106_two (hn : 3 ≤ n) : half n = half (n-1) + 2 * fib (n+1) := by
  have := total_formula (show 2 ≤ n by omega)
  have hh := total_formula (show 2 ≤ n-1 by omega)
  rw [show n-1+3=n+2 by omega] at hh
  have he : fib (n+3) = fib (n+1) + fib (n+2) := fib_add_two
  omega

/-- For a prescribed starting row the end row is forced by the code. -/
def family (n m : ℕ) (r b : Bool) :=
  (fixed m).image (fun s => place n r (parityRow b s) s)

theorem included (hm : m ≤ n) (hs : s ∈ fixed m) : s ∈ allWords n := by
  obtain ⟨hl,hj,hp⟩ := fixed_mem.mp hs
  exact all_mem.mpr ⟨hl.trans_le hm,hj,hp⟩

theorem family_card (hm : m ≤ n) (r b : Bool) :
    (family n m r b).card = (fixed m).card := by
  rw [family,Finset.card_image_of_injOn]
  exact fun _ hs _ ht he => (place_inj (included hm hs) (included hm ht) he).2.2

theorem family_start (hn : 2 ≤ n) (hm : m ≤ n) (hp : p ∈ family n m r b) :
    p ∈ walks n ∧ p.getLast? = some (if r then n-m else m-1,b) := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
  have ht := included hm hs
  refine ⟨(walks_mem hn).mpr (place_complete ht _ _),?_⟩
  rw [start_vertex ht,parity_twice,(fixed_mem.mp hs).1]

theorem starts_split (hn : 2 ≤ n) (hx : x < n) (b : Bool) :
    starts n x b = (fixed (x+1)).card + (fixed (n-x)).card := by
  have he : (walks n).filter (fun p => p.getLast? = some (x,b)) =
      family n (x+1) false b ∪ family n (n-x) true b := by
    ext p
    rw [mem_filter,mem_union]
    constructor
    · rintro ⟨hp,hv⟩
      obtain ⟨r,c,s,hs,rfl⟩ := place_surj hn ((walks_mem hn).mp hp)
      obtain ⟨hl,hj,ht⟩ := all_mem.mp hs
      have := jam_size hj
      rw [start_vertex hs,Option.some.injEq,Prod.mk.injEq] at hv
      obtain ⟨hc,rfl⟩ := hv
      cases r with
      | false =>
        simp at hc
        exact .inl (mem_image.mpr ⟨s,fixed_mem.mpr ⟨by omega,hj,ht⟩,by rw [parity_twice]⟩)
      | true =>
        simp at hc
        exact .inr (mem_image.mpr ⟨s,fixed_mem.mpr ⟨by omega,hj,ht⟩,by rw [parity_twice]⟩)
    · rintro (hp|hp)
      · exact family_start hn hx hp
      · have hh := family_start hn (Nat.sub_le n x) hp
        simpa [Nat.sub_sub_self hx.le] using hh
  rw [starts,he,card_union_of_disjoint,family_card hx,family_card (Nat.sub_le n x)]
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
  obtain ⟨t,ht,he'⟩ := mem_image.mp hq
  have hc := (place_inj (included (Nat.sub_le n x) ht) (included hx hs) he').1
  contradiction

/-- Half-board formula in the one-based indexing of the printed table. -/
theorem A213478 (hn : 2 ≤ n) (hx : 1 ≤ x) (hh : x ≤ (n+1)/2) (b : Bool) :
    starts n (x-1) b =
      if x = 1 then fib (n+1) else fib (n-x+2) + fib (x+1) := by
  rw [starts_split hn (by omega),Nat.sub_add_cancel hx]
  have right : (fixed (n-(x-1))).card = fib (n-x+2) := by
    have h : 2 ≤ n-(x-1) := by omega
    rw [show n-(x-1)=(n-x-1)+2 by omega,fixed_count,show n-x-1+3=n-x+2 by omega]
  rw [right]
  split
  · next he =>
    subst x
    rw [fixed_one,Finset.card_empty,zero_add,show n-1+2=n+1 by omega]
  · rw [show (fixed x).card = fib (x+1) by
        rw [show x=x-2+2 by omega,fixed_count],add_comm]

/-- The printed positive-index branch overcounts the first column by one. -/
theorem first_correction (hn : 2 ≤ n) (b : Bool) :
    fib (n-1+2) + fib (1+1) = starts n 0 b + 1 := by
  have he := A213478 hn (x := 1) (by omega) (by omega) b
  simp [show n-1+2=n+1 by omega,he]

/-- Reading its first branch as zero-based would still overcount. -/
theorem zero_correction (hn : 2 ≤ n) (b : Bool) :
    starts n 0 b < fib (n+2) := by
  have he := A213478 hn (x := 1) (by omega) (by omega) b
  have hp : 0 < fib n := fib_pos.mpr (by omega)
  simp only [Nat.sub_self,ite_true] at he
  rw [he,fib_add_two]
  omega

#print axioms fixed_count
#print axioms three
#print axioms walks_mem
#print axioms A214119
#print axioms A213106_two
#print axioms starts_split
#print axioms A213478
#print axioms first_correction
#print axioms zero_correction

end
end LadderEndpoints
end
