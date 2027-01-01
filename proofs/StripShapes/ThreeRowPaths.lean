/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Directed induced paths with a blocked terminal in a three-row grid.
  A213106, the second recurrence. The two outside rows are indexed by ±1.
-/
module
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace ThreeRowPaths
noncomputable section
open Finset

abbrev V := ℤ × ℤ
abbrev Board := Finset V
abbrev Path := List V

variable {x r y s : ℤ} {n m a b : ℕ} {u v : V} {F : Board} {p : Path}

def Adj (u v : V) : Prop :=
  (u.1 = v.1 ∧ (v.2 = u.2+1 ∨ v.2 = u.2-1)) ∨
  (u.2 = v.2 ∧ (v.1 = u.1+1 ∨ v.1 = u.1-1))

instance (u v : V) : Decidable (Adj u v) := by unfold Adj; infer_instance

def Apart (u v : V) := u ≠ v ∧ ¬Adj u v

instance (u v : V) : Decidable (Apart u v) := by unfold Apart; infer_instance

/-- Free vertices after leaving u. The new head need no longer be free. -/
def dropAt (F : Board) (u : V) := F.filter (Apart u)

@[simp] theorem mem_drop : v ∈ dropAt F u ↔ v ∈ F ∧ Apart u v := mem_filter

/-- All continuations are recorded in forward order, omitting the current vertex.
The empty continuation can be taken precisely when there is no legal move. -/
def Plays (F : Board) (u : V) : Path → Prop
  | [] => ∀ v ∈ F, ¬Adj u v
  | v::p => v ∈ F ∧ Adj u v ∧ Plays (dropAt F u) v p

def Induced (F : Board) (u : V) : Path → Prop
  | [] => True
  | v::p => v ∈ F ∧ Adj u v ∧ (∀ w ∈ p, Apart u w) ∧ Induced F v p

theorem induce_drop : Induced (dropAt F v) u p ↔ (∀ z ∈ p, Apart v z) ∧ Induced F u p := by
  induction p generalizing u with
  | nil => simp [Induced]
  | cons w p ih =>
    simp only [Induced,mem_drop,ih,List.forall_mem_cons]
    tauto

theorem plays_iff : Plays F u p ↔ Induced F u p ∧ ∀ z, ¬Induced F u (p ++ [z]) := by
  induction p generalizing F u with
  | nil =>
    simp only [Plays,List.nil_append,Induced,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true,true_and]
    simp
  | cons w p ih =>
    simp only [Plays,ih,List.cons_append,
      show ∀ q, Induced F u (w::q) ↔ w ∈ F ∧ Adj u w ∧ Induced (dropAt F u) w q from
        fun q => by rw [Induced,induce_drop]]
    grind

def paths (F : Board) (u : V) : Set Path := {p | Plays F u p}
def count (F : Board) (u : V) := (paths F u).ncard

theorem smaller (hv : v ∈ F) (h : Adj u v) : dropAt F u ⊂ F := by
  refine ⟨filter_subset ..,fun hh => ?_⟩
  exact (mem_drop.mp (hh hv)).2.2 h

theorem paths_finite (F : Board) (u : V) : (paths F u).Finite := by
  induction F using Finset.strongInductionOn generalizing u with
  | _ F ih =>
    let G := F.filter (Adj u)
    have hf : (⋃ v ∈ (G : Set V), List.cons v '' paths (dropAt F u) v).Finite :=
      G.finite_toSet.biUnion fun v hv =>
        (ih _ (smaller (mem_filter.mp hv).1 (mem_filter.mp hv).2) v).image _
    apply (hf.insert []).subset
    rintro (_|⟨v,p⟩) hp
    · exact Set.mem_insert _ _
    · change Plays F u (v::p) at hp
      exact Or.inr (Set.mem_biUnion (mem_filter.mpr ⟨hp.1,hp.2.1⟩)
        ⟨p,hp.2.2,rfl⟩)

theorem count_pos (F : Board) (u : V) : 0 < count F u := by
  apply (Set.ncard_pos (paths_finite F u)).mpr
  change ∃ p, Plays F u p
  induction F using Finset.strongInductionOn generalizing u with
  | _ F ih =>
    by_cases h : ∃ v ∈ F, Adj u v
    · obtain ⟨v,hv,hu⟩ := h
      obtain ⟨p,hp⟩ := ih _ (smaller hv hu) v
      exact ⟨v::p,hv,hu,hp⟩
    · exact ⟨[],fun v hv hu => h ⟨v,hv,hu⟩⟩



/-- Take one step if available. We use this only for candidate neighbors. -/
def take (F : Board) (u v : V) : ℕ :=
  if v ∈ F then count (dropAt F u) v else 0

def branch (F : Board) (u v : V) : Set Path :=
  {p | ∃ q, p = v::q ∧ v ∈ F ∧ Plays (dropAt F u) v q}

theorem branch_card (F : Board) (u v : V) :
    (branch F u v).Finite ∧ (branch F u v).ncard = take F u v := by
  by_cases hv : v ∈ F
  · have he : branch F u v = List.cons v '' paths (dropAt F u) v := by
      ext l
      simp only [branch,Set.mem_ofPred_eq,hv,true_and,Set.mem_image,paths]
      exact exists_congr fun q => and_comm.trans (and_congr_right' eq_comm)
    rw [he,take,ite_eq_left hv,Set.ncard_image_of_injective _ List.cons_injective]
    exact ⟨(paths_finite ..).image _,rfl⟩
  · simp [branch,hv,take]

theorem plus_count {S T : Set Path} {a b : ℕ}
    (ha : S.Finite ∧ S.ncard = a) (hb : T.Finite ∧ T.ncard = b) (h : Disjoint S T) :
    (S ∪ T).Finite ∧ (S ∪ T).ncard = a+b :=
  ⟨ha.1.union hb.1, by rw [Set.ncard_union_eq h ha.1 hb.1,ha.2,hb.2]⟩

theorem adj_split : Adj (x,r) (y,s) ↔
    (y,s) = (x+1,r) ∨ (y,s) = (x-1,r) ∨ (y,s) = (x,r+1) ∨ (y,s) = (x,r-1) := by
  simp only [Adj,Prod.mk.injEq]
  omega

theorem step (F : Board) (x r : ℤ) :
    count F (x,r) = max 1
      ((take F (x,r) (x+1,r) + take F (x,r) (x-1,r)) +
       (take F (x,r) (x,r+1) + take F (x,r) (x,r-1))) := by
  let u := (x,r)
  let S := (branch F u (x+1,r) ∪ branch F u (x-1,r)) ∪
    (branch F u (x,r+1) ∪ branch F u (x,r-1))
  have hh : ∀ p, p ∈ S ↔ p ∈ paths F u ∧ p ≠ [] := by
    rintro (_|⟨⟨y,s⟩,p⟩)
    · simp [S,branch]
    · simp only [S,u,Set.mem_union,branch,Set.mem_ofPred_eq,List.cons.injEq,paths,
        Plays,adj_split,ne_eq,List.cons_ne_nil,not_false_eq_true,and_true]
      grind
  have hc := plus_count
    (plus_count (branch_card F u (x+1,r)) (branch_card F u (x-1,r))
      (by simp only [Set.disjoint_left,branch,Set.mem_ofPred_eq]; grind))
    (plus_count (branch_card F u (x,r+1)) (branch_card F u (x,r-1))
      (by simp only [Set.disjoint_left,branch,Set.mem_ofPred_eq]; grind))
    (by simp only [Set.disjoint_left,Set.mem_union,branch,Set.mem_ofPred_eq]; grind)
  rw [← hc.2]
  change count F u = max 1 S.ncard
  by_cases hn : [] ∈ paths F u
  · change ∀ v ∈ F, ¬Adj u v at hn
    have hs : paths F u = {[]} := by
      ext l
      cases l with
      | nil => exact iff_of_true hn rfl
      | cons v p =>
        simp only [paths,Set.mem_ofPred_eq,Plays,Set.mem_singleton_iff,List.cons_ne_nil,iff_false]
        exact fun h => hn v h.1 h.2.1
    have hem : S = ∅ := by ext; simp [hh,hs]
    simp [count,hs,hem]
  · have he : S = paths F u := by
      ext l
      rw [hh,and_iff_left_iff_imp]
      exact fun hl e => hn (e ▸ hl)
    rw [he,max_eq_right (count_pos F u)]
    rfl


/-! Cutting behind a closed column. -/

def cut (x : ℤ) (F : Board) := F.filter (·.1 < x)

@[simp] theorem mem_cut : u ∈ cut x F ↔ u ∈ F ∧ u.1 < x := mem_filter

theorem cut_drop (x : ℤ) (F : Board) (u : V) :
    cut x (dropAt F u) = dropAt (cut x F) u := by
  ext
  simp only [mem_cut,mem_drop]
  tauto

theorem isolated (hu : u.1 < x) (hf : ∀ s, (x,s) ∉ F) :
    Plays (cut x F) u p ↔ Plays F u p := by
  induction p generalizing F u with
  | nil =>
    rw [Plays,Plays]
    refine ⟨fun h v hv ha => h v (mem_cut.mpr ⟨hv,?_⟩) ha,
      fun h v hv => h v (mem_cut.mp hv).1⟩
    have hne : v.1 ≠ x := fun he => hf v.2 (he ▸ hv : (x,v.2) ∈ F)
    unfold Adj at ha
    omega
  | cons v p ih =>
    rw [Plays,Plays,mem_cut,← cut_drop]
    have hlt (hv : v ∈ F) (ha : Adj u v) : v.1 < x := by
      have hne : v.1 ≠ x := fun he => hf v.2 (he ▸ hv : (x,v.2) ∈ F)
      unfold Adj at ha
      omega
    have hg : ∀ s, (x,s) ∉ dropAt F u := fun s h => hf s (mem_drop.mp h).1
    exact ⟨fun h => ⟨h.1.1,h.2.1,(ih h.1.2 hg).mp h.2.2⟩,fun h =>
      ⟨⟨h.1,hlt h.1 h.2.1⟩,h.2.1,(ih (hlt h.1 h.2.1) hg).mpr h.2.2⟩⟩

theorem count_cut (hu : u.1 < x) (hf : ∀ s, (x,s) ∉ F) :
    count F u = count (cut x F) u := by
  have h : paths (cut x F) u = paths F u := Set.ext fun _ => isolated hu hf
  rw [count,count,h]

def Rim (r : ℤ) := r = 1 ∨ r = -1
def Narrow (F : Board) (x : ℤ) := ∀ s, (x,s) ∈ F → -1 ≤ s ∧ s ≤ 1
def Fresh (F : Board) (x : ℤ) (m : ℕ) := ∀ y s, x < y →
    ((y,s) ∈ F ↔ y ≤ x + (m:ℤ) ∧ -1 ≤ s ∧ s ≤ 1)

theorem Rim.neg (hr : Rim r) : Rim (-r) := by unfold Rim at *; omega

theorem Narrow.drop (h : Narrow F x) (u : V) : Narrow (dropAt F u) x :=
  fun s hs => h s (mem_drop.mp hs).1

theorem zero_take (h : v ∉ F) (u : V) : take F u v = 0 := by simp [take,h]
theorem take_eq (h : v ∈ F) (u : V) : take F u v = count (dropAt F u) v := by simp [take,h]

theorem rim_step (h : Narrow F x) (hr : Rim r) :
    count F (x,r) = max 1 (take F (x,r) (x+1,r) + take F (x,r) (x-1,r) +
      take F (x,r) (x,0)) := by
  rw [step]
  have hout : (x,r+r) ∉ F := fun he => by have := h _ he; unfold Rim at hr; omega
  rcases hr with rfl|rfl
  · rw [zero_take hout,show (1:ℤ)-1 = 0 by omega,zero_add]
  · rw [show (-1:ℤ)-1 = -1 + -1 by omega,zero_take hout,show (-1:ℤ)+1 = 0 by omega,add_zero]

theorem mid_step (F : Board) (x : ℤ) (hr : Rim r) :
    count F (x,0) = max 1 ((take F (x,0) (x+1,0) + take F (x,0) (x-1,0)) +
      (take F (x,0) (x,r) + take F (x,0) (x,-r))) := by
  rw [step]
  rcases hr with rfl|rfl
  · simp
  · simp [add_comm]


/-- The number of ways to enter the opposite rail behind the present column.
Everything strictly to the left is allowed to have an arbitrary shape. -/
def port (F : Board) (x r : ℤ) :=
  if (x-1,r) ∈ F then count ((cut x F).erase (x-1,r)) (x-1,r) else 0

theorem port_zero (h : (x-1,r) ∉ F) : port F x r = 0 := by simp [port,h]

theorem just_left (F : Board) (x r : ℤ) :
    count (cut x F) (x,r) = max 1 (port F x r) := by
  have he : dropAt (cut x F) (x,r) = (cut x F).erase (x-1,r) := by
    ext ⟨y,s⟩
    simp only [mem_drop,mem_erase,mem_cut,Apart,Adj,ne_eq,Prod.mk.injEq]
    by_cases h : (y,s) ∈ F <;> simp only [h] <;> grind
  rw [step]
  have h1 : (x+1,r) ∉ cut x F := by simp
  have h2 (s : ℤ) : (x,s) ∉ cut x F := by simp
  rw [zero_take h1,zero_take (h2 _),zero_take (h2 _),zero_add,zero_add,add_zero]
  simp [take,he,port]

/-- When the current column contains the opposite rail, one more straight step
extends the return corridor by one. Its only effect is to turn zero into one. -/
theorem port_shift (h : Narrow F x) (hr : Rim r) (hl : (x-1,r) ∉ F) :
    port (dropAt F (x,r)) (x+1) (-r) =
      if (x,-r) ∈ F then max 1 (port F x (-r)) else 0 := by
  have ha : Apart (x,r) (x,-r) := by
    unfold Rim at hr
    simp only [Apart,Adj,ne_eq,Prod.mk.injEq]; omega
  have he : (cut (x+1) (dropAt F (x,r))).erase (x,-r) = cut x F := by
    ext ⟨y,s⟩
    simp only [mem_erase,mem_cut,mem_drop,Apart,Adj,ne_eq,Prod.mk.injEq]
    by_cases hv : (y,s) ∈ F
    · have hx : y = x → -1 ≤ s ∧ s ≤ 1 := fun e => h s (e ▸ hv)
      have hn : y = x-1 → s ≠ r := fun e es => hl (e ▸ es ▸ hv)
      simp only [hv,true_and]
      unfold Rim at hr
      omega
    · simp [hv]
  rw [port,add_sub_cancel_right,he,just_left]
  simp only [mem_drop,ha,and_true]

/-- After a complete turn across the column, the only possible backward
continuation has exactly the cost of the port. -/
theorem port_turn (h : Narrow F x) (hr : Rim r)
    (hl : (x-1,r) ∉ F) (hz : (x-1,0) ∉ F) :
    take (dropAt (dropAt F (x,r)) (x,0)) (x,-r) (x-1,-r) = port F x (-r) := by
  let G := dropAt (dropAt (dropAt F (x,r)) (x,0)) (x,-r)
  have ha : Apart (x,r) (x-1,-r) ∧ Apart (x,0) (x-1,-r) := by
    unfold Rim at hr
    simp only [Apart,Adj,ne_eq,Prod.mk.injEq]; omega
  have hn : ∀ s, (x,s) ∉ G := by
    intro s hs
    simp only [G,mem_drop] at hs
    obtain ⟨hs₁,hs₂⟩ := h s hs.1.1.1
    have he : 0 ≠ s := fun e => hs.1.2.1 (Prod.ext rfl e)
    exact hs.1.2.2 (.inl ⟨rfl,by dsimp; omega⟩)
  have he : cut x G = (cut x F).erase (x-1,-r) := by
    ext ⟨y,s⟩
    simp only [G,mem_cut,mem_drop,mem_erase,Apart,Adj,ne_eq,Prod.mk.injEq]
    by_cases hv : (y,s) ∈ F
    · have h1 : y = x-1 → s ≠ r := fun e es => hl (e ▸ es ▸ hv)
      have h2 : y = x-1 → s ≠ 0 := fun e es => hz (e ▸ es ▸ hv)
      simp only [hv,true_and]
      omega
    · simp [hv]
  have hc : count G (x-1,-r) = count ((cut x F).erase (x-1,-r)) (x-1,-r) :=
    (count_cut (show (x-1,-r).1 < x by dsimp; omega) hn).trans (by rw [he])
  simp only [take,mem_drop,ha.1,ha.2,and_true,port]
  rw [hc]


/-! The scalar recursions. The argument is the number of fresh columns ahead.
F and G are the outer-row counts with a closed port and a single return,
M and H the middle-row counts with two and one possible vertical exits.
P and D are forced horizontal departures, with and without the other rail.
R occurs upon returning across the starting column. -/

structure Totals where
  f : ℕ
  g : ℕ
  mid : ℕ
  h : ℕ
  p : ℕ
  d : ℕ
  back : ℕ

def next (t : Totals) : Totals :=
  ⟨t.g + t.h + t.d, t.g + t.h + t.d + 1, t.mid + 2*t.p, t.mid + t.p,
   t.g, t.f, t.f + t.h⟩

def Z : ℕ → Totals
  | 0 => ⟨1,1,2,1,1,1,1⟩
  | k+1 => next (Z k)

def Pos (t : Totals) := 0 < t.f ∧ 0 < t.g ∧ 0 < t.mid ∧ 0 < t.h ∧
    0 < t.p ∧ 0 < t.d ∧ 0 < t.back

theorem Z_pos (n : ℕ) : Pos (Z n) := by
  induction n with
  | zero => simp [Z,Pos]
  | succ n ih => simp only [Pos,Z,next] at *; omega

/-- The return cost is transported through each additional straight column. -/
def outer (m c : ℕ) := if c = 0 then (Z m).f else (Z m).g + (m+1)*(c-1)

theorem outer_zero (m : ℕ) : outer m 0 = (Z m).f := by simp [outer]
theorem outer_one (m : ℕ) : outer m 1 = (Z m).g := by simp [outer]
theorem outer_base (c : ℕ) : outer 0 c = max 1 c := by
  unfold outer; split <;> simp only [Z,zero_add,one_mul] <;> omega

theorem outer_succ (m c : ℕ) :
    outer (m+1) c = outer m (max 1 c) + (Z m).h + (Z m).d + c := by
  cases c with
  | zero => rw [outer_zero,max_eq_left (by omega),outer_one]; simp [Z,next]
  | succ c =>
    rw [max_eq_right (by omega)]
    simp only [outer,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Z,next]
    ring

def prev (m : ℕ) (f : ℕ → ℕ) : ℕ := match m with
  | 0 => 0
  | k+1 => f k

def straight (F : Board) (x r : ℤ) := take F (x,r) (x+1,r)

/-- Horizontal exits after zero, one, or two vertical steps in column x. -/
structure Exits (m : ℕ) : Prop where
  rim : ∀ {F x r}, Fresh F x m → Rim r →
    straight F x r = prev m (fun k => outer k (port (dropAt F (x,r)) (x+1) (-r)))
  center : ∀ {F x}, Fresh F x m →
    straight F x 0 = prev m (fun k => (Z k).mid)
  out : ∀ {F x r}, Fresh F x m → Rim r →
    straight (dropAt F (x,0)) x r = prev m (fun k => (Z k).p)
  inward : ∀ {F x r}, Fresh F x m → Rim r →
    straight (dropAt F (x,r)) x 0 = prev m (fun k => (Z k).h)
  across : ∀ {F x r}, Fresh F x m → Rim r →
    straight (dropAt (dropAt F (x,r)) (x,0)) x (-r) = prev m (fun k => (Z k).d)

theorem exits_zero : Exits 0 := by
  have hh {F x} (h : Fresh F x 0) (r : ℤ) : (x+1,r) ∉ F := by
    rw [h _ _ (by omega)]
    omega
  constructor
  · exact fun h _ => zero_take (hh h _) _
  · exact fun h => zero_take (hh h _) _
  · exact fun h _ => zero_take (fun he => hh h _ (mem_drop.mp he).1) _
  · exact fun h _ => zero_take (fun he => hh h _ (mem_drop.mp he).1) _
  · exact fun h _ => zero_take (fun he => hh h _ (mem_drop.mp (mem_drop.mp he).1).1) _


theorem vacated (F : Board) (x r : ℤ) : (x,r) ∉ dropAt F (x,r) :=
  fun h => (mem_drop.mp h).2.1 rfl

theorem blocked (F : Board) (x : ℤ) (hr : Rim r) : (x,0) ∉ dropAt F (x,r) := by
  intro h
  apply (mem_drop.mp h).2.2
  unfold Rim at hr
  exact .inl ⟨rfl,by dsimp; omega⟩

theorem solid (F : Board) (x : ℤ) (hs : -1 ≤ s ∧ s ≤ 1) : (x,s) ∉ dropAt F (x,0) := by
  intro h
  have he : 0 ≠ s := fun e => (mem_drop.mp h).2.1 (Prod.ext rfl e)
  exact (mem_drop.mp h).2.2 (.inl ⟨rfl,by dsimp; omega⟩)

theorem Rim.range (hr : Rim r) : -1 ≤ r ∧ r ≤ 1 := by unfold Rim at hr; omega

theorem no_turn (h : Narrow F x) (hr : Rim r) (hz : (x,0) ∉ F) :
    count F (x,r) = max 1 (straight F x r + take F (x,r) (x-1,r)) := by
  rw [rim_step h hr,zero_take hz,add_zero]
  rfl

theorem forced (h : Narrow F x) (hr : Rim r) (hz : (x,0) ∉ F) (hl : (x-1,r) ∉ F) :
    count F (x,r) = max 1 (straight F x r) := by
  rw [no_turn h hr hz,zero_take hl,add_zero]

theorem edge_mid (e : Exits m) (hf : Fresh F x m) (hn : Narrow F x) (hr : Rim r)
    (hl : (x-1,r) ∉ F) (hv : (x,r) ∈ F) :
    take F (x,0) (x,r) = max 1 (prev m (fun k => (Z k).p)) := by
  rw [take_eq hv,forced (hn.drop _) hr (vacated _ _ _) (fun h => hl (mem_drop.mp h).1),e.out hf hr]

theorem center_both (e : Exits m) (hf : Fresh F x m) (hn : Narrow F x)
    (hl : ∀ s, -1 ≤ s ∧ s ≤ 1 → (x-1,s) ∉ F)
    (hv : ∀ r, Rim r → (x,r) ∈ F) : count F (x,0) = (Z m).mid := by
  have hr : Rim 1 := Or.inl rfl
  rw [mid_step _ _ hr,zero_take (hl _ (by omega)),add_zero,edge_mid e hf hn hr
    (hl _ hr.range) (hv _ hr),edge_mid e hf hn hr.neg (hl _ hr.neg.range) (hv _ hr.neg)]
  change max 1 (straight F x 0 + _) = _
  rw [e.center hf]
  cases m with
  | zero => simp [prev,Z]
  | succ k =>
    have hp := Z_pos k
    unfold Pos at hp
    simp only [prev,Z,next]
    omega

theorem center_one (e : Exits m) (hf : Fresh F x m) (hn : Narrow F x) (hr : Rim r)
    (hl : (x-1,0) ∉ F) (hlr : (x-1,r) ∉ F)
    (hv : (x,r) ∈ F) (hu : (x,-r) ∉ F) : count F (x,0) = (Z m).h := by
  rw [mid_step _ _ hr,zero_take hl,add_zero,edge_mid e hf hn hr hlr hv,zero_take hu,add_zero]
  change max 1 (straight F x 0 + _) = _
  rw [e.center hf]
  cases m with
  | zero => simp [prev,Z]
  | succ k =>
    have hp := Z_pos k
    unfold Pos at hp
    simp only [prev,Z,next]
    omega

theorem turn_cost (e : Exits m) (hf : Fresh F x m) (hn : Narrow F x) (hr : Rim r)
    (hl : (x-1,r) ∉ F) (hz : (x-1,0) ∉ F) (hv : (x,-r) ∈ F) :
    take (dropAt F (x,r)) (x,0) (x,-r) =
      max 1 (prev m (fun k => (Z k).d) + port F x (-r)) := by
  have ht : (x,-r) ∈ dropAt F (x,r) := by
    refine mem_drop.mpr ⟨hv,?_⟩
    unfold Rim at hr
    simp only [Apart,Adj,ne_eq,Prod.mk.injEq]; omega
  rw [take_eq ht,no_turn ((hn.drop _).drop _) hr.neg (vacated _ _ _),
    e.across hf hr,port_turn hn hr hl hz]

theorem turn_in (e : Exits m) (hf : Fresh F x m) (hr : Rim r)
    (hz : (x-1,0) ∉ F) (h0 : (x,0) ∈ F) :
    take F (x,r) (x,0) = max 1 (prev m (fun k => (Z k).h) +
      take (dropAt F (x,r)) (x,0) (x,-r)) := by
  rw [take_eq h0,mid_step _ _ hr,zero_take (fun he => hz (mem_drop.mp he).1),
    zero_take (vacated F x r),add_zero,zero_add]
  change max 1 (straight _ _ _ + _) = _
  rw [e.inward hf hr]


theorem outer_count (e : Exits m) (hf : Fresh F x m) (hn : Narrow F x) (hr : Rim r)
    (hl : (x-1,r) ∉ F) (hz : (x-1,0) ∉ F) (h0 : (x,0) ∈ F) (hv : (x,-r) ∈ F) :
    count F (x,r) = outer m (port F x (-r)) := by
  rw [rim_step hn hr,zero_take hl,add_zero,turn_in e hf hr hz h0,turn_cost e hf hn hr hl hz hv]
  change max 1 (straight F x r + _) = _
  rw [e.rim hf hr,port_shift hn hr hl,ite_eq_left hv]
  cases m with
  | zero => simp only [prev,zero_add,outer_base]; omega
  | succ k =>
    have hp := Z_pos k
    unfold Pos at hp
    simp only [prev,outer_succ]
    omega

theorem partial_count (e : Exits m) (hf : Fresh F x m) (hn : Narrow F x) (hr : Rim r)
    (hl : (x-1,r) ∉ F) (hz : (x-1,0) ∉ F) (h0 : (x,0) ∈ F) (hv : (x,-r) ∉ F) :
    count F (x,r) = (Z m).back := by
  rw [rim_step hn hr,zero_take hl,add_zero,turn_in e hf hr hz h0,
    zero_take (show (x,-r) ∉ dropAt F (x,r) from fun h => hv (mem_drop.mp h).1),add_zero]
  change max 1 (straight F x r + _) = _
  rw [e.rim hf hr,port_shift hn hr hl,ite_eq_right hv]
  cases m with
  | zero => simp [prev,Z]
  | succ k =>
    have hp := Z_pos k
    unfold Pos at hp
    simp only [prev,outer_zero,Z,next]
    omega

theorem pair_count (e : Exits m) (hf : Fresh F x m) (hn : Narrow F x) (hr : Rim r)
    (hl : (x-1,r) ∉ F) (hz : (x,0) ∉ F) (hv : (x,-r) ∈ F) (hb : (x-1,-r) ∉ F) :
    count F (x,r) = (Z m).p := by
  rw [forced hn hr hz hl,e.rim hf hr,port_shift hn hr hl,ite_eq_left hv,port_zero hb,
    show max (1:ℕ) 0 = 1 by omega]
  cases m with
  | zero => simp [prev,Z]
  | succ k =>
    have hp := Z_pos k
    unfold Pos at hp
    simp only [prev,outer_one,Z,next]
    omega

theorem single_count (e : Exits m) (hf : Fresh F x m) (hn : Narrow F x) (hr : Rim r)
    (hl : (x-1,r) ∉ F) (hz : (x,0) ∉ F) (hv : (x,-r) ∉ F) :
    count F (x,r) = (Z m).d := by
  rw [forced hn hr hz hl,e.rim hf hr,port_shift hn hr hl,ite_eq_right hv]
  cases m with
  | zero => simp [prev,Z]
  | succ k =>
    have hp := Z_pos k
    unfold Pos at hp
    simp only [prev,outer_zero,Z,next]
    omega


/-! Advance all five identities by a column. -/

theorem Fresh.succ (h : Fresh F x (m+1)) : Fresh F (x+1) m := by
  intro y s hy
  rw [h _ _ (by omega)]
  omega

theorem Fresh.strip (h : Fresh F x (m+1)) : Narrow F (x+1) :=
  fun s hs => ((h _ _ (by omega)).mp hs).2

theorem Fresh.free (h : Fresh F x (m+1)) (hs : -1 ≤ s ∧ s ≤ 1) : (x+1,s) ∈ F :=
  (h _ _ (by omega)).mpr ⟨by omega,hs⟩

theorem Fresh.keep (h : Fresh F (x+1) m) (r : ℤ) : Fresh (dropAt F (x,r)) (x+1) m := by
  intro y s hy
  have ha : Apart (x,r) (y,s) := by
    simp only [Apart,Adj,Prod.mk.injEq,ne_eq]; omega
  rw [mem_drop,h _ _ hy,and_iff_left ha]

theorem hop : (x+1,s) ∈ dropAt F (x,r) ↔ (x+1,s) ∈ F ∧ s ≠ r := by
  rw [mem_drop]
  apply and_congr_right'
  constructor
  · exact fun h e => h.2 (.inr ⟨e.symm,.inl rfl⟩)
  · intro h
    refine ⟨fun e => h (congrArg Prod.snd e).symm,fun ha => ?_⟩
    exact ha.elim (fun he => (show x ≠ x+1 by omega) he.1) (fun he => h he.1.symm)

theorem Rim.nz (h : Rim r) : r ≠ 0 := by unfold Rim at h; omega

theorem exits (m : ℕ) : Exits m := by
  induction m with
  | zero => exact exits_zero
  | succ m ih =>
    constructor
    · intro F x r h hr
      rw [straight,take_eq (h.free hr.range),prev]
      apply outer_count ih (h.succ.keep _) (h.strip.drop _) hr
      · rw [add_sub_cancel_right]; exact vacated _ _ _
      · rw [add_sub_cancel_right]; exact blocked _ _ hr
      · exact hop.mpr ⟨h.free (by omega),hr.nz.symm⟩
      · exact hop.mpr ⟨h.free hr.neg.range,by have := hr.nz; omega⟩
    · intro F x h
      rw [straight,take_eq (h.free (show -1 ≤ (0:ℤ) ∧ (0:ℤ) ≤ 1 by omega)),prev]
      apply center_both ih (h.succ.keep _) (h.strip.drop _)
      · rw [add_sub_cancel_right]
        exact fun _ hs => solid _ _ hs
      · exact fun _ hr => hop.mpr ⟨h.free hr.range,hr.nz⟩
    · intro F x r h hr
      have hv : (x+1,r) ∈ dropAt F (x,0) := hop.mpr ⟨h.free hr.range,hr.nz⟩
      rw [straight,take_eq hv,prev]
      apply pair_count ih ((h.succ.keep _).keep _) ((h.strip.drop _).drop _) hr
      · rw [add_sub_cancel_right]; exact vacated _ _ _
      · exact fun ha => (hop.mp (hop.mp ha).1).2 rfl
      · exact hop.mpr ⟨hop.mpr ⟨h.free hr.neg.range,hr.neg.nz⟩,by have := hr.nz; omega⟩
      · rw [add_sub_cancel_right]
        exact fun ha => solid _ _ hr.neg.range (mem_drop.mp ha).1
    · intro F x r h hr
      have hv : (x+1,0) ∈ dropAt F (x,r) := hop.mpr ⟨h.free (by omega),hr.nz.symm⟩
      rw [straight,take_eq hv,prev]
      apply center_one ih ((h.succ.keep _).keep _) ((h.strip.drop _).drop _) hr.neg
      · rw [add_sub_cancel_right]; exact vacated _ _ _
      · rw [add_sub_cancel_right]; exact solid _ _ hr.neg.range
      · exact hop.mpr ⟨hop.mpr ⟨h.free hr.neg.range,by have := hr.nz; omega⟩,hr.neg.nz⟩
      · rw [neg_neg]; exact fun ha => (hop.mp (hop.mp ha).1).2 rfl
    · intro F x r h hr
      have hv : (x+1,-r) ∈ dropAt (dropAt F (x,r)) (x,0) :=
        hop.mpr ⟨hop.mpr ⟨h.free hr.neg.range,by have := hr.nz; omega⟩,hr.neg.nz⟩
      rw [straight,take_eq hv,prev]
      apply single_count ih (((h.succ.keep _).keep _).keep _) (((h.strip.drop _).drop _).drop _) hr.neg
      · rw [add_sub_cancel_right]; exact vacated _ _ _
      · exact fun ha => (hop.mp (hop.mp ha).1).2 rfl
      · rw [neg_neg]; exact fun ha => (hop.mp (hop.mp (hop.mp ha).1).1).2 rfl


/-! Horizontal reflection and the cost of an excursion from the starting column. -/

def rev (u : V) : V := (-u.1,u.2)
def mirror (F : Board) := F.image rev

@[simp] theorem rev_rev (u : V) : rev (rev u) = u := by simp [rev]
theorem rev_inj : Function.Injective rev := Function.LeftInverse.injective rev_rev
@[simp] theorem mem_mirror : u ∈ mirror F ↔ rev u ∈ F := by
  rw [mirror,mem_image]
  exact ⟨fun ⟨v,hv,e⟩ => e ▸ (rev_rev v).symm ▸ hv,fun h => ⟨rev u,h,rev_rev _⟩⟩

theorem rev_adj : Adj (rev u) (rev v) ↔ Adj u v := by
  simp only [rev,Adj]
  omega

theorem rev_drop : dropAt (mirror F) (rev u) = mirror (dropAt F u) := by
  ext v
  have hh : Adj (rev u) v ↔ Adj u (rev v) := by rw [← rev_adj (u := u) (v := rev v),rev_rev]
  have he : rev u = v ↔ u = rev v := by rw [← rev_inj.eq_iff (a := u),rev_rev]
  simp only [mem_drop,mem_mirror,Apart,ne_eq,he,hh]

theorem rev_plays : Plays (mirror F) (rev u) (p.map rev) ↔ Plays F u p := by
  induction p generalizing F u with
  | nil =>
    rw [List.map_nil,Plays,Plays]
    constructor
    · intro h v hv ha
      exact h (rev v) (by simp [hv]) (rev_adj.mpr ha)
    · intro h v hv ha
      specialize h (rev v) (mem_mirror.mp hv)
      exact h (rev_adj.mp (by rwa [rev_rev]))
  | cons v p ih =>
    rw [List.map_cons,Plays,Plays,rev_drop,rev_adj,mem_mirror,rev_rev,ih]

theorem rev_count (F : Board) (u : V) : count (mirror F) (rev u) = count F u := by
  have invol : Function.Involutive (List.map rev) := by
    intro l
    simp [List.map_map,Function.comp_def]
  have he : paths (mirror F) (rev u) = List.map rev '' paths F u := by
    ext l
    constructor
    · intro h
      exact ⟨l.map rev, rev_plays.mp (by rw [invol l]; exact h),invol l⟩
    · rintro ⟨p,hp,rfl⟩
      exact rev_plays.mpr hp
  rw [count,count,he,Set.ncard_image_of_injective _ invol.injective]

theorem rev_take (F : Board) (u v : V) :
    take (mirror F) (rev u) (rev v) = take F u v := by
  simp only [take,mem_mirror,rev_rev,rev_drop,rev_count]

theorem west (F : Board) (x r : ℤ) :
    take F (x,r) (x-1,r) = straight (mirror F) (-x) r := by
  rw [← rev_take,straight]
  simp [rev,sub_eq_add_neg,add_comm]

def Box (F : Board) (x : ℤ) (a b : ℕ) :=
  ∀ y s, (y,s) ∈ F ↔ x-(a:ℤ) ≤ y ∧ y ≤ x+(b:ℤ) ∧ -1 ≤ s ∧ s ≤ 1

theorem Box.mirror (h : Box F x a b) : Box (ThreeRowPaths.mirror F) (-x) b a := by
  intro y s
  rw [mem_mirror,show rev (y,s) = (-y,s) by rfl,h]
  omega

theorem Box.fresh (h : Box F x a b) : Fresh F x b := by
  intro y s hy
  rw [h]
  omega

theorem Box.strip (h : Box F x a b) : Narrow F x :=
  fun _ hs => ((h _ _).mp hs).2.2

theorem Box.here (h : Box F x a b) (hs : -1 ≤ s ∧ s ≤ 1) : (x,s) ∈ F :=
  (h _ _).mpr ⟨by omega,by omega,hs⟩

def rebate (a : ℕ) := max 1 (prev a (fun k => (Z k).back))

theorem rebate_pos (a : ℕ) : 0 < rebate a := by unfold rebate; omega

theorem rebate_succ (a : ℕ) : rebate (a+1) = (Z a).back :=
  max_eq_right (Z_pos a).2.2.2.2.2.2


theorem return_count (hr : Rim r)
    (h : ∀ y s, (y,s) ∈ F ↔ x < y ∧ y ≤ x+(a:ℤ) ∧ -1 ≤ s ∧ s ≤ 1 ∧
      (y = x+1 → s ≠ -r)) :
    count F (x,r) = rebate a := by
  have hem (s : ℤ) : (x,s) ∉ F := by rw [h]; omega
  have hn : Narrow F x := fun s hs => (hem s hs).elim
  have hl : (x-1,r) ∉ F := by rw [h]; omega
  rw [forced hn hr (hem _) hl,straight]
  cases a with
  | zero =>
    have hz : (x+1,r) ∉ F := by rw [h]; omega
    rw [zero_take hz]
    rfl
  | succ a =>
    have hv : (x+1,r) ∈ F :=
      (h _ _).mpr ⟨by omega,by omega,hr.range.1,hr.range.2,by have := hr.nz; omega⟩
    have hf : Fresh F (x+1) a := by
      intro y s hy
      rw [h]
      omega
    have hs : Narrow F (x+1) := fun _ hs => ⟨((h _ _).mp hs).2.2.1,((h _ _).mp hs).2.2.2.1⟩
    have hc : count (dropAt F (x,r)) (x+1,r) = (Z a).back := by
      apply partial_count (exits a) (hf.keep _) (hs.drop _) hr
      · rw [add_sub_cancel_right]; exact vacated _ _ _
      · rw [add_sub_cancel_right]; exact blocked _ _ hr
      · apply hop.mpr
        rw [h]
        have := hr.nz
        omega
      · rw [hop,h]
        omega
    rw [take_eq hv,hc,rebate_succ,max_eq_right (Z_pos a).2.2.2.2.2.2]

theorem start_port (h : Box F x a b) (hr : Rim r) :
    port (dropAt F (x,r)) (x+1) (-r) = rebate a := by
  have hv : (x,-r) ∈ dropAt F (x,r) := by
    refine mem_drop.mpr ⟨h.here hr.neg.range,?_⟩
    unfold Rim at hr
    simp only [Apart,Adj,ne_eq,Prod.mk.injEq]; omega
  rw [port,add_sub_cancel_right,ite_eq_left hv,← rev_count]
  change count _ (-x,-r) = _
  apply return_count hr.neg
  intro y s
  rw [mem_mirror,show rev (y,s) = (-y,s) by rfl,mem_erase,mem_cut,mem_drop,h]
  simp only [Apart,Adj,ne_eq,Prod.mk.injEq,neg_neg]
  unfold Rim at hr
  omega

def forward (a b : ℕ) := prev b fun k => outer k (rebate a)
def halfMid (b : ℕ) := prev b fun k => (Z k).h
def fullMid (b : ℕ) := prev b fun k => (Z k).mid
def toRim (b : ℕ) := prev b fun k => (Z k).p
def toOpp (b : ℕ) := prev b fun k => (Z k).d

theorem initial (h : Box F x a b) (hr : Rim r) : straight F x r = forward a b := by
  rw [(exits b).rim h.fresh hr,start_port h hr]
  rfl

theorem split_horizontal (F : Board) (x r : ℤ) :
    take F (x,r) (x+1,r) + take F (x,r) (x-1,r) =
      straight F x r + straight (mirror F) (-x) r := by rw [west]; rfl

theorem either_side {f : ℕ → ℕ} (hp : ∀ k, 0 < f (k+1)) (hab : 1 ≤ a+b) :
    1 ≤ f b + f a := by
  by_cases ha : a = 0
  · obtain ⟨k,hk⟩ : ∃ k, b = k+1 := ⟨b-1,by omega⟩
    rw [hk]; have := hp k; omega
  · obtain ⟨k,hk⟩ : ∃ k, a = k+1 := ⟨a-1,by omega⟩
    rw [hk]; have := hp k; omega

theorem after_mid (h : Box F x a b) (hab : 1 ≤ a+b) (hr : Rim r) :
    take F (x,0) (x,r) = toRim b + toRim a := by
  have hs : 1 ≤ toRim b + toRim a := either_side (fun k => (Z_pos k).2.2.2.2.1) hab
  rw [take_eq (h.here hr.range),no_turn (h.strip.drop _) hr (vacated _ _ _)]
  rw [west,← rev_drop,show rev (x,0) = (-x,0) from rfl,
    (exits b).out h.fresh hr,(exits a).out h.mirror.fresh hr]
  exact max_eq_right hs

theorem center_start (h : Box F x a b) (hab : 1 ≤ a+b) :
    count F (x,0) = fullMid b + fullMid a + (toRim b + toRim a + (toRim b + toRim a)) := by
  have hr : Rim 1 := Or.inl rfl
  rw [mid_step _ _ hr,after_mid h hab hr,after_mid h hab hr.neg,split_horizontal,
    (exits b).center h.fresh,(exits a).center h.mirror.fresh]
  have hp := count_pos (dropAt F (x,0)) (x,1)
  rw [← take_eq (h.here hr.range),after_mid h hab hr] at hp
  change max 1 (fullMid b + fullMid a + _) = _
  omega


theorem initial_turn (h : Box F x a b) (hab : 1 ≤ a+b) (hr : Rim r) :
    take (dropAt F (x,r)) (x,0) (x,-r) = toOpp b + toOpp a := by
  have hv : (x,-r) ∈ dropAt F (x,r) := by
    refine mem_drop.mpr ⟨h.here hr.neg.range,?_⟩
    unfold Rim at hr
    simp only [Apart,Adj,ne_eq,Prod.mk.injEq]; omega
  rw [take_eq hv,no_turn ((h.strip.drop _).drop _) hr.neg (vacated _ _ _),
    west,← rev_drop,← rev_drop,show rev (x,0) = (-x,0) from rfl,
    show rev (x,r) = (-x,r) from rfl,(exits b).across h.fresh hr,(exits a).across h.mirror.fresh hr]
  exact max_eq_right (either_side (f := toOpp) (fun k => (Z_pos k).2.2.2.2.2.1) hab)

theorem initial_in (h : Box F x a b) (hab : 1 ≤ a+b) (hr : Rim r) :
    take F (x,r) (x,0) = halfMid b + halfMid a + (toOpp b + toOpp a) := by
  rw [take_eq (h.here (s := 0) (by omega)),mid_step _ _ hr,zero_take (vacated F x r),zero_add,
    initial_turn h hab hr,split_horizontal,← rev_drop,show rev (x,r) = (-x,r) from rfl,
    (exits b).inward h.fresh hr,(exits a).inward h.mirror.fresh hr]
  change max 1 (halfMid b + halfMid a + _) = _
  have := either_side (f := toOpp) (fun k => (Z_pos k).2.2.2.2.2.1) hab
  omega

theorem outer_start (h : Box F x a b) (hab : 1 ≤ a+b) (hr : Rim r) :
    count F (x,r) = forward a b + forward b a + (halfMid b + halfMid a + (toOpp b + toOpp a)) := by
  rw [rim_step h.strip hr,initial_in h hab hr,split_horizontal,initial h hr,initial h.mirror hr]
  have := either_side (f := toOpp) (fun k => (Z_pos k).2.2.2.2.2.1) hab
  omega

/-- Count paths whose first horizontal step is to the right.
There are a columns to the left of the starting column, and b to its right. -/
def contribution (a b : ℕ) := 2 * (forward a b + halfMid b + toOpp b) + fullMid b + 2 * toRim b

theorem column (h : Box F x a b) (hab : 1 ≤ a+b) :
    count F (x,1) + count F (x,0) + count F (x,-1) = contribution a b + contribution b a := by
  rw [center_start h hab,outer_start h hab (.inl rfl),outer_start h hab (.inr rfl)]
  unfold contribution
  ring

theorem contribution_zero (a : ℕ) : contribution a 0 = 0 := rfl

theorem contribution_succ (a b : ℕ) :
    contribution a (b+1) = 2*(Z (b+1)).f + (Z (b+1)).mid + 2*(b+1)*(rebate a - 1) := by
  simp only [contribution,forward,halfMid,toOpp,fullMid,toRim,prev,outer,
    (rebate_pos a).ne',↓reduceIte,Z,next]
  ring

def grid (n : ℕ) : Board := Ico 0 (n:ℤ) ×ˢ Icc (-1) 1

/-- T(n,3), half the total over all starting vertices. -/
def T (n : ℕ) :=
  (∑ j ∈ range n, (count (grid n) (j,1) + count (grid n) (j,0) + count (grid n) (j,-1))) / 2

theorem box_grid (hj : a < n) : Box (grid n) (a:ℤ) a (n-1-a) := by
  intro y s
  simp only [grid,mem_product,mem_Ico,mem_Icc]
  omega

theorem total (hn : 2 ≤ n) :
    T n = ∑ j ∈ range n, contribution (n-1-j) j := by
  let f (j : ℕ) := contribution (n-1-j) j
  have hs : ∀ j ∈ range n,
      count (grid n) (j,1) + count (grid n) (j,0) + count (grid n) (j,-1) =
        f (n-1-j) + f j := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [column (box_grid hj') (by omega)]
    unfold f
    rw [show n-1-(n-1-j) = j by omega]
  rw [T,sum_congr rfl hs,sum_add_distrib,sum_range_reflect f]
  change ((∑ j ∈ range n, f j) + (∑ j ∈ range n, f j)) / 2 = ∑ j ∈ range n, f j
  omega


/-! Eliminate the column counts. The dependence on the available space behind
the starting column is linear in the number of opportunities to turn. -/

def extra (a : ℕ) := rebate a - 1
def cum (n : ℕ) := ∑ a ∈ range n, extra a
def weight (n : ℕ) := ∑ a ∈ range n, 2*(n-1-a)*extra a

theorem separate (a b : ℕ) : contribution a b = contribution 0 b + 2*b*extra a := by
  cases b with
  | zero => simp [contribution_zero]
  | succ k =>
    rw [contribution_succ,contribution_succ,show rebate 0 = 1 by rfl]
    simp [extra]

theorem sum_separate (hn : 2 ≤ n) :
    T n = (∑ j ∈ range n, contribution 0 j) + weight n := by
  rw [total hn,weight,← sum_range_reflect (fun a => 2*(n-1-a)*extra a),← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show n-1-(n-1-j) = j by omega,separate]

theorem weight_step (n : ℕ) : weight (n+1) = weight n + 2*cum n := by
  rw [weight,weight,sum_range_succ,cum,mul_sum,← sum_add_distrib]
  simp only [Nat.add_sub_cancel,Nat.sub_self,mul_zero,zero_mul,add_zero]
  apply sum_congr rfl
  intro a ha
  have := mem_range.mp ha
  rw [show n-a = (n-1-a)+1 by omega]
  ring

theorem diff (hn : 2 ≤ n) :
    T (n+1) = T n + 2*(Z n).f + (Z n).mid + 2*cum n := by
  have hc : contribution 0 n = 2*(Z n).f + (Z n).mid := by
    obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
    rw [contribution_succ,show rebate 0 = 1 by rfl]
    simp
  rw [sum_separate (by omega : 2 ≤ n+1),sum_separate hn,sum_range_succ,hc,weight_step]
  omega

theorem telescope (n : ℕ) : cum (n+3) + 2*n + 3 = (Z (n+1)).f + (Z n).f := by
  induction n with
  | zero =>
    simp only [cum,sum_range_succ,sum_range_zero,extra,rebate_succ,Z,next,show rebate 0 = 1 by rfl]
  | succ k ih =>
    have he : cum (k+1+3) = cum (k+3) + extra (k+3) := sum_range_succ extra (k+3)
    have hu : (Z (k+1+1)).back + (Z k).f + 1 = (Z (k+1+1)).f := by
      simp only [Z,next]
      omega
    have hp := (Z_pos (k+1+1)).2.2.2.2.2.2
    have hx : extra (k+3) + 1 = (Z (k+1+1)).back := by
      change rebate (k+1+1+1) - 1 + 1 = _
      rw [rebate_succ,Nat.sub_add_cancel hp]
    rw [he]
    omega

theorem diff_small (k : ℕ) : T (k+3+1) + 4*k + 6 =
    T (k+3) + 2*(Z (k+3)).f + (Z (k+3)).mid + 2*((Z (k+1)).f + (Z k).f) := by
  rw [diff (by omega : 2 ≤ k+3)]
  have := telescope k
  omega

theorem recurrence (k : ℕ) : T (k+9) + 2*T (k+7) + T (k+4) =
    3*T (k+8) + T (k+5) + 8*(k+5) := by
  have ha := diff_small (k+5)
  have hb := diff_small (k+4)
  have hc := diff_small (k+1)
  simp only [Nat.add_assoc] at ha hb hc
  norm_num at ha hb hc
  simp only [Z,next] at ha hb hc
  omega

theorem A213106_three (hn : 9 ≤ n) : (T n : ℤ) - 3*T (n-1) + 2*T (n-2) -
    T (n-4) + T (n-5) = 8*((n:ℤ)-4) := by
  have := recurrence (n-9)
  rw [show n-9+9 = n by omega,show n-9+8 = n-1 by omega,
    show n-9+7 = n-2 by omega,show n-9+5 = n-4 by omega,show n-9+4 = n-5 by omega] at this
  omega


/-- Width eight misses by exactly two, so the proposed threshold is sharp. -/
theorem sharp : (T 8 : ℤ) - 3*T 7 + 2*T 6 - T 4 + T 3 = 30 ∧
    (T 8 : ℤ) - 3*T 7 + 2*T 6 - T 4 + T 3 ≠ 8*((8:ℤ)-4) := by
  have ha := diff_small 4
  have hb := diff_small 3
  have hc := diff_small 0
  norm_num [Z,next] at ha hb hc
  omega

#print axioms plays_iff
#print axioms step
#print axioms port_shift
#print axioms port_turn
#print axioms exits
#print axioms start_port
#print axioms total
#print axioms contribution_succ
#print axioms telescope
#print axioms A213106_three
#print axioms sharp

end
end ThreeRowPaths
end
