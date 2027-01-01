/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Directed induced path shapes in three rows, up to translations and rotations.
  A213249, three-row law. A reflected path is not identified with its mirror.
-/
module
public import ThreeRowPaths
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace StripShapes
noncomputable section
open ThreeRowPaths Finset

variable {x r y s : ℤ} {n m a b : ℕ} {u v : V} {F : Board} {p : Path}

def tip (u : V) : Path → V
  | [] => u
  | v::p => tip v p

theorem tip_map (g : V → V) (u : V) (p : Path) :
    tip (g u) (p.map g) = g (tip u p) := by
  induction p generalizing u <;> simp [tip, *]

abbrev Mark := Finset ℤ
variable {W : Mark}

def chosen (W : Mark) (F : Board) (u : V) : Set Path :=
  {p | Plays F u p ∧ (tip u p).1 ∈ W}

def hits (W : Mark) (F : Board) (u : V) := (chosen W F u).ncard

theorem chosen_fin (W : Mark) (F : Board) (u : V) : (chosen W F u).Finite :=
  (paths_finite F u).subset fun _ h => h.1

def move (W : Mark) (F : Board) (u v : V) :=
  if v ∈ F then hits W (dropAt F u) v else 0

def leaf (W : Mark) (F : Board) (u : V) :=
  if u.1 ∈ W ∧ (F.filter (Adj u)) = ∅ then (1:ℕ) else 0

def moving (W : Mark) (F : Board) (u v : V) : Set Path :=
  {p | ∃ q, p = v::q ∧ v ∈ F ∧ Plays (dropAt F u) v q ∧ (tip v q).1 ∈ W}

theorem moving_card (W : Mark) (F : Board) (u v : V) :
    (moving W F u v).Finite ∧ (moving W F u v).ncard = move W F u v := by
  by_cases hv : v ∈ F
  · have he : moving W F u v = List.cons v '' chosen W (dropAt F u) v := by
      ext l
      simp only [moving,Set.mem_ofPred_eq,hv,true_and,Set.mem_image,chosen]
      exact exists_congr fun q => and_comm.trans (and_congr_right' eq_comm)
    rw [he,move,ite_eq_left hv,Set.ncard_image_of_injective _ List.cons_injective]
    exact ⟨(chosen_fin ..).image _,rfl⟩
  · simp [moving,hv,move]

theorem split_hits (W : Mark) (F : Board) (x r : ℤ) :
    hits W F (x,r) = leaf W F (x,r) +
      ((move W F (x,r) (x+1,r) + move W F (x,r) (x-1,r)) +
       (move W F (x,r) (x,r+1) + move W F (x,r) (x,r-1))) := by
  classical
  let u := (x,r)
  let S := (moving W F u (x+1,r) ∪ moving W F u (x-1,r)) ∪
    (moving W F u (x,r+1) ∪ moving W F u (x,r-1))
  have hh : ∀ p, p ∈ S ↔ p ∈ chosen W F u ∧ p ≠ [] := by
    rintro (_|⟨⟨y,s⟩,p⟩)
    · simp [S,moving]
    · simp only [S,u,Set.mem_union,moving,Set.mem_ofPred_eq,List.cons.injEq,chosen,
        Plays,tip,adj_split,ne_eq,List.cons_ne_nil,not_false_eq_true,and_true]
      grind
  have hc := plus_count
    (plus_count (moving_card W F u (x+1,r)) (moving_card W F u (x-1,r))
      (by simp only [Set.disjoint_left,moving,Set.mem_ofPred_eq]; grind))
    (plus_count (moving_card W F u (x,r+1)) (moving_card W F u (x,r-1))
      (by simp only [Set.disjoint_left,moving,Set.mem_ofPred_eq]; grind))
    (by simp only [Set.disjoint_left,Set.mem_union,moving,Set.mem_ofPred_eq]; grind)
  rw [← hc.2]
  have hl : leaf W F u = if [] ∈ chosen W F u then 1 else 0 := by
    simp [leaf,chosen,tip,Plays,Finset.filter_eq_empty_iff,and_comm]
  change hits W F u = leaf W F u + S.ncard
  rw [hl,hits]
  split
  next hn =>
    have he : chosen W F u = insert [] S := by
      ext p
      rw [Set.mem_insert_iff,hh]
      grind
    rw [he,Set.ncard_insert_of_notMem (fun h => ((hh []).mp h).2 rfl) hc.1,add_comm]
  next hn =>
    have he : S = chosen W F u := by
      ext p
      rw [hh,and_iff_left_iff_imp]
      exact fun hp e => hn (e ▸ hp)
    rw [he,zero_add]

theorem no_move (h : v ∉ F) (W : Mark) (u : V) : move W F u v = 0 := by simp [move,h]
theorem yes_move (h : v ∈ F) (W : Mark) (u : V) :
    move W F u v = hits W (dropAt F u) v := by simp [move,h]

theorem open_leaf (h : v ∈ F) (ha : Adj u v) (W : Mark) : leaf W F u = 0 := by
  have hn : F.filter (Adj u) ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨v,mem_filter.mpr ⟨h,ha⟩⟩
  simp [leaf,hn]

theorem unmarked (hx : x ∉ W) (F : Board) (r : ℤ) : leaf W F (x,r) = 0 := by
  simp [leaf,hx]

theorem leaf_yes (hx : x ∈ W) (hl : (x-1,r) ∉ F) (hr : (x+1,r) ∉ F)
    (hu : (x,r+1) ∉ F) (hd : (x,r-1) ∉ F) : leaf W F (x,r) = 1 := by
  have he : F.filter (Adj (x,r)) = ∅ := by
    apply filter_eq_empty_iff.mpr
    rintro ⟨y,s⟩ hv ha
    rcases adj_split.mp ha with e|e|e|e <;> rw [e] at hv <;> contradiction
  simp [leaf,hx,he]



theorem hits_cut (W : Mark) (hu : u.1 < x) (hf : ∀ s, (x,s) ∉ F) :
    hits W F u = hits W (cut x F) u := by
  have he : chosen W (cut x F) u = chosen W F u :=
    Set.ext fun _ => and_congr_left' (isolated hu hf)
  rw [hits,hits,he]

theorem rim_hits (W : Mark) (h : Narrow F x) (hr : Rim r) :
    hits W F (x,r) = leaf W F (x,r) + (move W F (x,r) (x+1,r) +
      move W F (x,r) (x-1,r) + move W F (x,r) (x,0)) := by
  rw [split_hits]
  have hout : (x,r+r) ∉ F := fun he => by have := h _ he; unfold Rim at hr; omega
  rcases hr with rfl|rfl
  · rw [no_move hout,show (1:ℤ)-1 = 0 by omega,zero_add]
  · rw [show (-1:ℤ)-1 = -1 + -1 by omega,no_move hout,show (-1:ℤ)+1 = 0 by omega,add_zero]

theorem mid_hits (W : Mark) (F : Board) (x : ℤ) (hr : Rim r) :
    hits W F (x,0) = leaf W F (x,0) + ((move W F (x,0) (x+1,0) +
      move W F (x,0) (x-1,0)) + (move W F (x,0) (x,r) + move W F (x,0) (x,-r))) := by
  rw [split_hits]
  rcases hr with rfl|rfl
  · simp
  · simp [add_comm]

def back (W : Mark) (F : Board) (x r : ℤ) :=
  if (x-1,r) ∈ F then hits W ((cut x F).erase (x-1,r)) (x-1,r) else 0

theorem back_zero (W : Mark) (h : (x-1,r) ∉ F) : back W F x r = 0 := by simp [back,h]

theorem behind (hx : x ∉ W) (F : Board) (r : ℤ) :
    hits W (cut x F) (x,r) = back W F x r := by
  have he : dropAt (cut x F) (x,r) = (cut x F).erase (x-1,r) := by
    ext ⟨y,s⟩
    simp only [mem_drop,mem_erase,mem_cut,Apart,Adj,ne_eq,Prod.mk.injEq]
    by_cases h : (y,s) ∈ F <;> simp only [h] <;> grind
  rw [split_hits,unmarked hx,zero_add]
  have h1 : (x+1,r) ∉ cut x F := by simp
  have h2 (s : ℤ) : (x,s) ∉ cut x F := by simp
  rw [no_move h1,no_move (h2 _),no_move (h2 _),zero_add,zero_add,add_zero]
  simp [move,he,back]

/-- At an unmarked column, the new return has exactly the old marked count,
even if it is zero. A forced stop there does not contribute. -/
theorem back_shift (hx : x ∉ W) (h : Narrow F x) (hr : Rim r) (hl : (x-1,r) ∉ F) :
    back W (dropAt F (x,r)) (x+1) (-r) =
      if (x,-r) ∈ F then back W F x (-r) else 0 := by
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
  rw [back,add_sub_cancel_right,he,behind hx]
  simp only [mem_drop,ha,and_true]

/-- After a complete turn across the column, the only possible backward
continuation has exactly the marked count of the return. -/
theorem back_turn (W : Mark) (h : Narrow F x) (hr : Rim r)
    (hl : (x-1,r) ∉ F) (hz : (x-1,0) ∉ F) :
    move W (dropAt (dropAt F (x,r)) (x,0)) (x,-r) (x-1,-r) = back W F x (-r) := by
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
  have hc : hits W G (x-1,-r) = hits W ((cut x F).erase (x-1,-r)) (x-1,-r) :=
    (hits_cut W (show (x-1,-r).1 < x by dsimp; omega) hn).trans (by rw [he])
  simp only [move,mem_drop,ha.1,ha.2,and_true,back]
  rw [hc]


/-! Mark exactly the two end columns. The same local column laws hold except
that an internal forced stop has weight zero. -/

def E : ℕ → Totals
  | 0 => ⟨1,0,2,1,1,1,1⟩
  | k+1 =>
    let t := E k
    ⟨t.g+t.h+t.d,t.g+t.h+t.d,t.mid+2*t.p,t.mid+t.p,t.g,t.f,t.f+t.h⟩

def atEnd (m : ℕ) := if m = 0 then 1 else 0

def ray (W : Mark) (F : Board) (x r : ℤ) := move W F (x,r) (x+1,r)

def charge (W : Mark) (F : Board) (x r : ℤ) (m : ℕ) :=
  if (x-1,-r) ∈ F then (E m).g + (m+1)*back W F x (-r) else (E m).f

def Within (W : Mark) (x : ℤ) (m : ℕ) :=
  ∀ y, x < y → y ≤ x+(m:ℤ) → (y ∈ W ↔ y = x+(m:ℤ))

theorem Within.next (h : Within W x (m+1)) : Within W (x+1) m := by
  intro y hy hy'
  rw [h _ (by omega) (by omega)]
  omega

theorem Within.first (h : Within W x (m+1)) : x+1 ∈ W ↔ m = 0 := by
  rw [h _ (by omega) (by omega)]
  omega

theorem rim_leaf (hn : Narrow F x) (hr : Rim r) (hz : (x,0) ∉ F)
    (hx : x ∈ W ↔ m = 0) (hf : m = 0 → (x+1,r) ∉ F) :
    leaf W F (x,r) = if (x-1,r) ∈ F then 0 else atEnd m := by
  by_cases hl : (x-1,r) ∈ F
  · rw [open_leaf (u := (x,r)) hl (.inr ⟨rfl,.inr rfl⟩),ite_eq_left hl]
  rw [ite_eq_right hl,atEnd]
  split
  next he =>
    apply leaf_yes (hx.mpr he) hl (hf he)
    · intro hh
      have h0 : r+1 ≠ 0 := fun e => hz (e ▸ hh)
      have := hn _ hh
      unfold Rim at hr
      omega
    · intro hh
      have h0 : r-1 ≠ 0 := fun e => hz (e ▸ hh)
      have := hn _ hh
      unfold Rim at hr
      omega
  next he => exact unmarked (mt hx.mp he) _ _

theorem fresh_empty (hf : Fresh F x m) (s : ℤ) (he : m = 0) : (x+1,s) ∉ F := by
  rw [hf _ _ (by omega)]
  omega

theorem force_ray (hn : Narrow F x) (hr : Rim r) (hz : (x,0) ∉ F) (hl : (x-1,r) ∉ F)
    (hx : x ∈ W ↔ m = 0) (hf : m = 0 → (x+1,r) ∉ F) :
    hits W F (x,r) = atEnd m + ray W F x r := by
  rw [rim_hits _ hn hr,rim_leaf hn hr hz hx hf,ite_eq_right hl,no_move hl,no_move hz,
    add_zero,add_zero]
  rfl

theorem from_mid (hr : Rim r) : Adj (x,0) (x,r) := by
  left; refine ⟨rfl,?_⟩; dsimp; unfold Rim at hr; omega

theorem to_mid (hr : Rim r) : Adj (x,r) (x,0) := by
  left; refine ⟨rfl,?_⟩; dsimp; unfold Rim at hr; omega

theorem opposite_free (hr : Rim r) : (x,-r) ∈ dropAt F (x,r) ↔ (x,-r) ∈ F := by
  have ha : Apart (x,r) (x,-r) := by
    unfold Rim at hr
    simp only [Apart,Adj,ne_eq,Prod.mk.injEq]; omega
  rw [mem_drop,and_iff_left ha]

structure Edges (W : Mark) (x : ℤ) (m : ℕ) : Prop where
  rim : ∀ {F r}, Fresh F x m → Rim r →
    ray W F x r = prev m (charge W (dropAt F (x,r)) (x+1) r)
  center : ∀ {F}, Fresh F x m →
    ray W F x 0 = prev m (fun k => (E k).mid)
  out : ∀ {F r}, Fresh F x m → Rim r →
    ray W (dropAt F (x,0)) x r = prev m (fun k => (E k).p)
  inward : ∀ {F r}, Fresh F x m → Rim r →
    ray W (dropAt F (x,r)) x 0 = prev m (fun k => (E k).h)
  across : ∀ {F r}, Fresh F x m → Rim r →
    ray W (dropAt (dropAt F (x,r)) (x,0)) x (-r) = prev m (fun k => (E k).d)

theorem base_edges (W : Mark) (x : ℤ) : Edges W x 0 := by
  have hh {F} (h : Fresh F x 0) (r : ℤ) : (x+1,r) ∉ F := fresh_empty h r rfl
  constructor
  · exact fun h _ => no_move (hh h _) _ _
  · exact fun h => no_move (hh h _) _ _
  · exact fun h _ => no_move (fun he => hh h _ (mem_drop.mp he).1) _ _
  · exact fun h _ => no_move (fun he => hh h _ (mem_drop.mp he).1) _ _
  · exact fun h _ => no_move (fun he => hh h _ (mem_drop.mp (mem_drop.mp he).1).1) _ _


section
variable (e : Edges W x m) (hx : x ∈ W ↔ m = 0)
    (hf : Fresh F x m) (hn : Narrow F x) (hr : Rim r)
include e hx hf hn

theorem outward (h : Rim r) (hl : (x-1,r) ∉ F) (hv : (x,r) ∈ F) :
    move W F (x,0) (x,r) = atEnd m + prev m (fun k => (E k).p) := by
  rw [yes_move hv,force_ray (hn.drop _) h (vacated _ _ _) (fun a => hl (mem_drop.mp a).1)
    hx (fun h0 a => fresh_empty hf _ h0 (mem_drop.mp a).1),e.out hf h]

theorem mid_full (hl : ∀ s, -1 ≤ s ∧ s ≤ 1 → (x-1,s) ∉ F)
    (hv : ∀ r, Rim r → (x,r) ∈ F) : hits W F (x,0) = (E m).mid := by
  have h : Rim 1 := Or.inl rfl
  rw [mid_hits _ _ _ h,open_leaf (hv _ h) (from_mid h),zero_add,
    no_move (hl _ (by omega)),add_zero,outward e hx hf hn h (hl _ h.range) (hv _ h),
    outward e hx hf hn h.neg (hl _ h.neg.range) (hv _ h.neg)]
  change ray W F x 0 + _ = _
  rw [e.center hf]
  cases m <;> simp [prev,E,atEnd]
  omega

include hr

theorem mid_part (hl : (x-1,0) ∉ F) (hlr : (x-1,r) ∉ F)
    (hv : (x,r) ∈ F) (hu : (x,-r) ∉ F) : hits W F (x,0) = (E m).h := by
  rw [mid_hits _ _ _ hr,open_leaf hv (from_mid hr),zero_add,
    no_move hl,add_zero,outward e hx hf hn hr hlr hv,no_move hu,add_zero]
  change ray W F x 0 + _ = _
  rw [e.center hf]
  cases m <;> simp [prev,E,atEnd]

theorem crossing (hl : (x-1,r) ∉ F) (hz : (x-1,0) ∉ F) (hv : (x,-r) ∈ F) :
    move W (dropAt F (x,r)) (x,0) (x,-r) =
      (if (x-1,-r) ∈ F then 0 else atEnd m) +
        (prev m (fun k => (E k).d) + back W F x (-r)) := by
  let G := dropAt (dropAt F (x,r)) (x,0)
  have he : (x-1,-r) ∈ G ↔ (x-1,-r) ∈ F := by
    have ha : Apart (x,r) (x-1,-r) ∧ Apart (x,0) (x-1,-r) := by
      unfold Rim at hr
      simp only [Apart,Adj,ne_eq,Prod.mk.injEq]; omega
    simp only [G,mem_drop,ha.1,ha.2,and_true]
  have hz' : m = 0 → (x+1,-r) ∉ G :=
    fun hm h => fresh_empty hf _ hm (mem_drop.mp (mem_drop.mp h).1).1
  rw [yes_move ((opposite_free hr).mpr hv),rim_hits _ ((hn.drop _).drop _) hr.neg,
    rim_leaf ((hn.drop _).drop _) hr.neg (vacated _ _ _) hx hz',
    no_move (vacated _ _ _),add_zero,back_turn W hn hr hl hz]
  simp only [show (x-1,-r) ∈ dropAt (dropAt F (x,r)) (x,0) ↔ (x-1,-r) ∈ F from he]
  rw [show move W G (x,-r) (x+1,-r) = _ from e.across hf hr]

omit e hx hf in
theorem advance_charge (hu : x ∉ W) (hl : (x-1,r) ∉ F) (k : ℕ) :
    charge W (dropAt F (x,r)) (x+1) r k =
      if (x,-r) ∈ F then (E k).g + (k+1)*back W F x (-r) else (E k).f := by
  rw [charge,back_shift hu hn hr hl,add_sub_cancel_right]
  by_cases h : (x,-r) ∈ F <;> simp [opposite_free hr,h]

theorem full_outer (hl : (x-1,r) ∉ F) (hz : (x-1,0) ∉ F)
    (h0 : (x,0) ∈ F) (hv : (x,-r) ∈ F) :
    hits W F (x,r) = charge W F x r m := by
  have hv' := (opposite_free hr).mpr hv
  rw [rim_hits _ hn hr,open_leaf h0 (to_mid hr),zero_add,no_move hl,add_zero,
    yes_move h0,mid_hits _ _ _ hr,open_leaf hv' (from_mid hr.neg),zero_add,
    no_move (show (x-1,0) ∉ dropAt F (x,r) from fun h => hz (mem_drop.mp h).1),add_zero,
    no_move (vacated F x r),zero_add,crossing e hx hf hn hr hl hz hv]
  change ray W F x r + (ray W (dropAt F (x,r)) x 0 + _) = _
  rw [e.rim hf hr,e.inward hf hr]
  cases m with
  | zero =>
    by_cases h : (x-1,-r) ∈ F
    · simp [charge,prev,E,h]
    · simp [charge,prev,E,h,back_zero W h,atEnd]
  | succ k =>
    have hu : x ∉ W := fun h => Nat.succ_ne_zero k (hx.mp h)
    rw [prev,advance_charge hn hr hu hl,ite_eq_left hv]
    by_cases h : (x-1,-r) ∈ F
    · simp [charge,prev,E,h]; ring
    · simp [charge,prev,E,h,back_zero W h,atEnd,add_assoc]


theorem pair_edge (hl : (x-1,r) ∉ F) (hz : (x,0) ∉ F) (hv : (x,-r) ∈ F)
    (hb : (x-1,-r) ∉ F) : hits W F (x,r) = (E m).p := by
  rw [force_ray hn hr hz hl hx (fresh_empty hf _),e.rim hf hr]
  cases m with
  | zero => rfl
  | succ k =>
    have hu : x ∉ W := fun h => Nat.succ_ne_zero k (hx.mp h)
    rw [prev,advance_charge hn hr hu hl,ite_eq_left hv,back_zero W hb]
    simp [E,atEnd]

theorem solo_edge (hl : (x-1,r) ∉ F) (hz : (x,0) ∉ F) (hv : (x,-r) ∉ F) :
    hits W F (x,r) = (E m).d := by
  rw [force_ray hn hr hz hl hx (fresh_empty hf _),e.rim hf hr]
  cases m with
  | zero => rfl
  | succ k =>
    have hu : x ∉ W := fun h => Nat.succ_ne_zero k (hx.mp h)
    rw [prev,advance_charge hn hr hu hl,ite_eq_right hv]
    simp [E,atEnd]

theorem part_edge (hl : (x-1,r) ∉ F) (hz : (x-1,0) ∉ F)
    (h0 : (x,0) ∈ F) (hv : (x,-r) ∉ F) : hits W F (x,r) = (E m).back := by
  have ho : (x,-r) ∉ dropAt F (x,r) := mt (opposite_free hr).mp hv
  have l0 : (x-1,0) ∉ dropAt F (x,r) := fun h => hz (mem_drop.mp h).1
  have hs : leaf W (dropAt F (x,r)) (x,0) = atEnd m := by
    unfold atEnd
    split
    next he =>
      refine leaf_yes (hx.mpr he) l0 (fun hh => fresh_empty hf _ he (mem_drop.mp hh).1) ?_ ?_
      · rcases hr with rfl | rfl
        · simpa using vacated F x 1
        · simpa using ho
      · rcases hr with rfl | rfl
        · simpa using ho
        · simpa using vacated F x (-1)
    next he => exact unmarked (mt hx.mp he) _ _
  rw [rim_hits _ hn hr,open_leaf h0 (to_mid hr),zero_add,no_move hl,add_zero,
    yes_move h0,mid_hits _ _ _ hr,hs,no_move l0,add_zero,no_move (vacated F x r),
    no_move ho,zero_add,add_zero]
  change ray W F x r + (atEnd m + ray W (dropAt F (x,r)) x 0) = _
  rw [e.rim hf hr,e.inward hf hr]
  cases m with
  | zero => rfl
  | succ k =>
    have hu : x ∉ W := fun h => Nat.succ_ne_zero k (hx.mp h)
    rw [prev,advance_charge hn hr hu hl,ite_eq_right hv]
    simp [prev,E,atEnd]

end

theorem marked_edges (hw : Within W x m) : Edges W x m := by
  induction m generalizing x with
  | zero => exact base_edges _ _
  | succ m ih =>
    specialize ih hw.next
    constructor
    · intro F r h hr
      rw [ray,yes_move (h.free hr.range),prev]
      apply full_outer ih hw.first (h.succ.keep _) (h.strip.drop _) hr
      · rw [add_sub_cancel_right]; exact vacated _ _ _
      · rw [add_sub_cancel_right]; exact blocked _ _ hr
      · exact hop.mpr ⟨h.free (by omega),hr.nz.symm⟩
      · exact hop.mpr ⟨h.free hr.neg.range,by have := hr.nz; omega⟩
    · intro F h
      rw [ray,yes_move (h.free (show -1 ≤ (0:ℤ) ∧ (0:ℤ) ≤ 1 by omega)),prev]
      apply mid_full ih hw.first (h.succ.keep _) (h.strip.drop _)
      · rw [add_sub_cancel_right]
        exact fun _ hs => solid _ _ hs
      · exact fun _ hr => hop.mpr ⟨h.free hr.range,hr.nz⟩
    · intro F r h hr
      have hv : (x+1,r) ∈ dropAt F (x,0) := hop.mpr ⟨h.free hr.range,hr.nz⟩
      rw [ray,yes_move hv,prev]
      apply pair_edge ih hw.first ((h.succ.keep _).keep _) ((h.strip.drop _).drop _) hr
      · rw [add_sub_cancel_right]; exact vacated _ _ _
      · exact fun ha => (hop.mp (hop.mp ha).1).2 rfl
      · exact hop.mpr ⟨hop.mpr ⟨h.free hr.neg.range,hr.neg.nz⟩,by have := hr.nz; omega⟩
      · rw [add_sub_cancel_right]
        exact fun ha => solid _ _ hr.neg.range (mem_drop.mp ha).1
    · intro F r h hr
      have hv : (x+1,0) ∈ dropAt F (x,r) := hop.mpr ⟨h.free (by omega),hr.nz.symm⟩
      rw [ray,yes_move hv,prev]
      apply mid_part ih hw.first ((h.succ.keep _).keep _) ((h.strip.drop _).drop _) hr.neg
      · rw [add_sub_cancel_right]; exact vacated _ _ _
      · rw [add_sub_cancel_right]; exact solid _ _ hr.neg.range
      · exact hop.mpr ⟨hop.mpr ⟨h.free hr.neg.range,by have := hr.nz; omega⟩,hr.neg.nz⟩
      · rw [neg_neg]; exact fun ha => (hop.mp (hop.mp ha).1).2 rfl
    · intro F r h hr
      have hv : (x+1,-r) ∈ dropAt (dropAt F (x,r)) (x,0) :=
        hop.mpr ⟨hop.mpr ⟨h.free hr.neg.range,by have := hr.nz; omega⟩,hr.neg.nz⟩
      rw [ray,yes_move hv,prev]
      apply solo_edge ih hw.first (((h.succ.keep _).keep _).keep _) (((h.strip.drop _).drop _).drop _) hr.neg
      · rw [add_sub_cancel_right]; exact vacated _ _ _
      · exact fun ha => (hop.mp (hop.mp ha).1).2 rfl
      · rw [neg_neg]; exact fun ha => (hop.mp (hop.mp (hop.mp ha).1).1).2 rfl


def reflect (W : Mark) : Mark := W.image (-·)

theorem in_reflect : y ∈ reflect W ↔ -y ∈ W := by
  simp only [reflect,mem_image]
  exact ⟨fun ⟨z,hz,e⟩ => by subst y; simpa using hz,fun h => ⟨-y,h,neg_neg y⟩⟩

theorem rev_hits (W : Mark) (F : Board) (u : V) :
    hits (reflect W) (mirror F) (rev u) = hits W F u := by
  have hi : Function.Involutive (List.map rev) := by
    intro l
    simp [List.map_map,Function.comp_def]
  have ht (p : Path) : p.map rev ∈ chosen (reflect W) (mirror F) (rev u) ↔ p ∈ chosen W F u := by
    simp only [chosen,Set.mem_ofPred_eq,rev_plays,tip_map,in_reflect]
    simp [rev]
  have he : chosen (reflect W) (mirror F) (rev u) = List.map rev '' chosen W F u := by
    ext p
    constructor
    · intro h
      exact ⟨p.map rev,(ht _).mp (by rw [hi p]; exact h),hi p⟩
    · rintro ⟨q,hq,rfl⟩
      exact (ht q).mpr hq
  rw [hits,hits,he,Set.ncard_image_of_injective _ hi.injective]

theorem left_ray (W : Mark) (F : Board) (x r : ℤ) :
    move W F (x,r) (x-1,r) = ray (reflect W) (mirror F) (-x) r := by
  have he : move (reflect W) (mirror F) (rev (x,r)) (rev (x-1,r)) = move W F (x,r) (x-1,r) := by
    simp only [move,mem_mirror,rev_rev,rev_drop,rev_hits]
  rw [← he,ray]
  simp [rev,sub_eq_add_neg,add_comm]

def Ends (W : Mark) (x : ℤ) (a b : ℕ) :=
  ∀ y, y ∈ W ↔ y = x-(a:ℤ) ∨ y = x+(b:ℤ)

theorem Ends.within (hw : Ends W x a b) : Within W x b := by
  intro y hy _
  rw [hw]
  omega

theorem Ends.flip (hw : Ends W x a b) : Ends (reflect W) (-x) b a := by
  intro y
  rw [in_reflect,hw]
  omega

theorem east_adj (x r : ℤ) : Adj (x,r) (x+1,r) := .inr ⟨rfl,.inl rfl⟩

def price : ℕ → ℕ
  | 0 => 1
  | k+1 => (E k).back

theorem return_hits (hw : Ends W x b a) (hr : Rim r)
    (h : ∀ y s, (y,s) ∈ F ↔ x < y ∧ y ≤ x+(a:ℤ) ∧ -1 ≤ s ∧ s ≤ 1 ∧
      (y = x+1 → s ≠ -r)) :
    hits W F (x,r) = price a := by
  have hem (s : ℤ) : (x,s) ∉ F := by rw [h]; omega
  have hn : Narrow F x := fun s hs => (hem s hs).elim
  have hl : (x-1,r) ∉ F := by rw [h]; omega
  rw [rim_hits _ hn hr,no_move hl,no_move (hem 0),add_zero,add_zero]
  cases a with
  | zero =>
    have hz : (x+1,r) ∉ F := by rw [h]; omega
    rw [no_move hz,add_zero,leaf_yes _ hl hz (hem _) (hem _)]
    · rfl
    · rw [hw]; omega
  | succ a =>
    have hv : (x+1,r) ∈ F :=
      (h _ _).mpr ⟨by omega,by omega,hr.range.1,hr.range.2,by have := hr.nz; omega⟩
    have hf : Fresh F (x+1) a := by
      intro y s hy
      rw [h]
      omega
    have hs : Narrow F (x+1) := fun _ hs => ⟨((h _ _).mp hs).2.2.1,((h _ _).mp hs).2.2.2.1⟩
    have hc : hits W (dropAt F (x,r)) (x+1,r) = (E a).back := by
      apply part_edge (marked_edges hw.within.next) hw.within.first (hf.keep _) (hs.drop _) hr
      · rw [add_sub_cancel_right]; exact vacated _ _ _
      · rw [add_sub_cancel_right]; exact blocked _ _ hr
      · apply hop.mpr
        rw [h]
        have := hr.nz
        omega
      · rw [hop,h]
        omega
    rw [open_leaf hv (east_adj x r),zero_add,yes_move hv,hc,price]

theorem start_back (hw : Ends W x a b) (h : Box F x a b) (hr : Rim r) :
    back W (dropAt F (x,r)) (x+1) (-r) = price a := by
  have hv : (x,-r) ∈ dropAt F (x,r) := by
    refine mem_drop.mpr ⟨h.here hr.neg.range,?_⟩
    unfold Rim at hr
    simp only [Apart,Adj,ne_eq,Prod.mk.injEq]; omega
  rw [back,add_sub_cancel_right,ite_eq_left hv,← rev_hits]
  change hits _ _ (-x,-r) = _
  apply return_hits hw.flip hr.neg
  intro y s
  rw [mem_mirror,show rev (y,s) = (-y,s) by rfl,mem_erase,mem_cut,mem_drop,h]
  simp only [Apart,Adj,ne_eq,Prod.mk.injEq,neg_neg]
  unfold Rim at hr
  omega

def leave (a b : ℕ) := prev b (fun k => (E k).g + (k+1)*price a)

theorem first_ray (hw : Ends W x a b) (h : Box F x a b) (hr : Rim r) :
    ray W F x r = leave a b := by
  rw [(marked_edges hw.within).rim h.fresh hr]
  cases b with
  | zero => rfl
  | succ k =>
    have hv := (opposite_free hr).mpr (h.here hr.neg.range)
    rw [prev,charge,start_back hw h hr,add_sub_cancel_right,ite_eq_left hv]
    rfl

theorem horizontal_hits (W : Mark) (F : Board) (x r : ℤ) :
    move W F (x,r) (x+1,r) + move W F (x,r) (x-1,r) =
      ray W F x r + ray (reflect W) (mirror F) (-x) r := by rw [left_ray]; rfl

theorem active (h : Box F x a b) (hab : 1 ≤ a+b) (hr : Rim r)
    (G : Board) (hv : ∀ y, (y,r) ∈ F → y ≠ x → (y,r) ∈ G) :
    leaf W G (x,r) = 0 := by
  by_cases hb : 1 ≤ b
  · exact open_leaf (hv _ ((h _ _).mpr ⟨by omega,by omega,hr.range⟩) (by omega)) (east_adj x r) W
  · have h1 : (x-1,r) ∈ F := (h _ _).mpr ⟨by omega,by omega,hr.range⟩
    exact open_leaf (u := (x,r)) (hv _ h1 (by omega)) (.inr ⟨rfl,.inr rfl⟩) W


def hside (b : ℕ) := prev b fun k => (E k).h
def mside (b : ℕ) := prev b fun k => (E k).mid
def pside (b : ℕ) := prev b fun k => (E k).p
def dside (b : ℕ) := prev b fun k => (E k).d

theorem parallel (hy : y ≠ x) (hs : s ≠ r) : Apart (x,r) (y,s) := by
  simp only [Apart,Adj,Prod.mk.injEq,ne_eq]
  grind

section
variable (hw : Ends W x a b) (h : Box F x a b) (hab : 1 ≤ a+b)
include hw h hab

theorem side_turn (hr : Rim r) : move W F (x,0) (x,r) = pside b + pside a := by
  have hs : leaf W (dropAt F (x,0)) (x,r) = 0 :=
    active h hab hr _ fun _ hy hx => mem_drop.mpr ⟨hy,parallel hx hr.nz⟩
  rw [yes_move (h.here hr.range),rim_hits _ (h.strip.drop _) hr,hs,zero_add,
    no_move (vacated F x 0),add_zero,horizontal_hits,← rev_drop,show rev (x,0) = (-x,0) from rfl,
    (marked_edges hw.within).out h.fresh hr,(marked_edges hw.flip.within).out h.mirror.fresh hr]
  rfl

theorem side_middle : hits W F (x,0) =
    mside b + mside a + (pside b + pside a + (pside b + pside a)) := by
  have hr : Rim 1 := Or.inl rfl
  rw [mid_hits _ _ _ hr,open_leaf (h.here hr.range) (from_mid hr),zero_add,
    side_turn hw h hab hr,side_turn hw h hab hr.neg,horizontal_hits,
    (marked_edges hw.within).center h.fresh,(marked_edges hw.flip.within).center h.mirror.fresh]
  rfl

theorem side_cross (hr : Rim r) :
    move W (dropAt F (x,r)) (x,0) (x,-r) = dside b + dside a := by
  have hv := (opposite_free hr).mpr (h.here hr.neg.range)
  have hs : leaf W (dropAt (dropAt F (x,r)) (x,0)) (x,-r) = 0 :=
    active h hab hr.neg _ fun _ hy hx => mem_drop.mpr
      ⟨mem_drop.mpr ⟨hy,parallel hx (by have := hr.nz; omega)⟩,parallel hx hr.neg.nz⟩
  rw [yes_move hv,rim_hits _ ((h.strip.drop _).drop _) hr.neg,hs,zero_add,
    no_move (vacated _ _ _),add_zero,horizontal_hits,← rev_drop,← rev_drop,
    show rev (x,0) = (-x,0) from rfl,show rev (x,r) = (-x,r) from rfl,
    (marked_edges hw.within).across h.fresh hr,(marked_edges hw.flip.within).across h.mirror.fresh hr]
  rfl

theorem side_in (hr : Rim r) :
    move W F (x,r) (x,0) = hside b + hside a + (dside b + dside a) := by
  have hv := (opposite_free hr).mpr (h.here hr.neg.range)
  rw [yes_move (h.here (s := 0) (by omega)),mid_hits _ _ _ hr,
    open_leaf hv (from_mid hr.neg),zero_add,no_move (vacated F x r),zero_add,
    side_cross hw h hab hr,horizontal_hits,← rev_drop,show rev (x,r) = (-x,r) from rfl,
    (marked_edges hw.within).inward h.fresh hr,(marked_edges hw.flip.within).inward h.mirror.fresh hr]
  rfl

theorem side_outer (hr : Rim r) :
    hits W F (x,r) = leave a b + leave b a + (hside b + hside a + (dside b + dside a)) := by
  rw [rim_hits _ h.strip hr,open_leaf (h.here (s := 0) (by omega)) (to_mid hr),zero_add,
    side_in hw h hab hr,horizontal_hits,first_ray hw h hr,first_ray hw.flip h.mirror hr]

def sector (a b : ℕ) := 2 * (leave a b + hside b + dside b) + mside b + 2 * pside b

theorem side_column :
    hits W F (x,1) + hits W F (x,0) + hits W F (x,-1) = sector a b + sector b a := by
  rw [side_middle hw h hab,side_outer hw h hab (.inl rfl),side_outer hw h hab (.inr rfl)]
  unfold sector
  ring

end

def walls (n : ℕ) : Mark := {0,(n:ℤ)-1}

theorem ends_grid (hj : a < n) : Ends (walls n) (a:ℤ) a (n-1-a) := by
  intro y
  simp only [walls,mem_insert,mem_singleton]
  omega

def endTotal (n : ℕ) := ∑ j ∈ range n, sector (n-1-j) j

theorem mark_sum (hn : 2 ≤ n) :
    (∑ j ∈ range n, (hits (walls n) (grid n) (j,1) + hits (walls n) (grid n) (j,0) +
      hits (walls n) (grid n) (j,-1))) = 2*endTotal n := by
  let f (j : ℕ) := sector (n-1-j) j
  have he : ∀ j ∈ range n,
      hits (walls n) (grid n) (j,1) + hits (walls n) (grid n) (j,0) + hits (walls n) (grid n) (j,-1) =
        f (n-1-j) + f j := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [side_column (ends_grid hj') (box_grid hj') (by omega)]
    unfold f
    rw [show n-1-(n-1-j) = j by omega]
  rw [sum_congr rfl he,sum_add_distrib,sum_range_reflect f,two_mul]
  rfl

theorem sector_succ (a b : ℕ) : sector a (b+1) =
    2*(E (b+1)).f + (E (b+1)).mid + 2*(b+1)*price a := by
  simp only [sector,leave,hside,mside,dside,pside,prev,E]
  ring


/-! Two telescoping sums and a common difference operator. -/

def pool (n : ℕ) := ∑ a ∈ range n, price a
def eweight (n : ℕ) := ∑ a ∈ range n, 2*(n-1-a)*price a
def base (j : ℕ) := if j = 0 then 0 else 2*(E j).f + (E j).mid

theorem split_sector (a b : ℕ) : sector a b = base b + 2*b*price a := by
  cases b with
  | zero => simp [show sector a 0 = 0 by rfl,base]
  | succ b => rw [sector_succ]; simp [base]

theorem end_sum (n : ℕ) : endTotal n = (∑ j ∈ range n, base j) + eweight n := by
  rw [endTotal,eweight,← sum_range_reflect (fun a => 2*(n-1-a)*price a),← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show n-1-(n-1-j) = j by omega,split_sector]

theorem eweight_step (n : ℕ) : eweight (n+1) = eweight n + 2*pool n := by
  rw [eweight,eweight,sum_range_succ,pool,mul_sum,← sum_add_distrib]
  simp only [Nat.add_sub_cancel,Nat.sub_self,mul_zero,zero_mul,add_zero]
  apply sum_congr rfl
  intro a ha
  have := mem_range.mp ha
  rw [show n-a = (n-1-a)+1 by omega]
  ring

theorem e_diff (k : ℕ) : endTotal (k+2+1) =
    endTotal (k+2) + 2*(E (k+2)).f + (E (k+2)).mid + 2*pool (k+2) := by
  rw [end_sum,end_sum (k+2),sum_range_succ,eweight_step,base,ite_eq_right (by omega)]
  omega

theorem paired_sums (k : ℕ) :
    pool (k+2) = (E k).g + (E k).d + 1 ∧
    cum (k+2) + 2*k + 2 = (Z k).g + (Z k).d := by
  induction k with
  | zero =>
    simp [pool,cum,extra,sum_range_succ,Z,E,price,rebate_succ,show rebate 0 = 1 by rfl]
  | succ k ih =>
    have h1 : pool (k+1+2) = pool (k+2) + price (k+2) := sum_range_succ price (k+2)
    have h2 : cum (k+1+2) = cum (k+2) + extra (k+2) := sum_range_succ extra (k+2)
    have he : extra (k+2) + 1 = (Z (k+1)).back := by
      change rebate (k+1+1) - 1 + 1 = _
      rw [rebate_succ,Nat.sub_add_cancel (Z_pos _).2.2.2.2.2.2]
    rw [h1,h2,show price (k+2) = (E (k+1)).back by rfl]
    simp only [Z,next,E] at he ⊢
    omega

def P (t : Totals) : ℤ :=
  2*(t.f:ℤ) + 6*t.g + 3*t.mid + 2*t.h + 4*t.p + 4*t.d

def Q (t : Totals) : ℤ :=
  -(t.f:ℤ) + 6*t.g + 4*t.mid + 3*t.h + 7*t.p + t.d

theorem edge_form (k : ℕ) :
    (endTotal (k+2) : ℤ) = Q (E k) + 2*k - 8 := by
  induction k with
  | zero =>
    rw [end_sum]
    norm_num [base,Q,E,eweight,price,sum_range_succ]
  | succ k ih =>
    rw [show k+1+2 = k+2+1 by rfl,e_diff,(paired_sums k).1]
    push_cast
    rw [ih]
    simp only [Q,E]
    omega

theorem delta_form (k : ℕ) :
    (T (k+3) : ℤ) - T (k+2) = P (Z k) - 4*k - 2 := by
  have hd := diff (show 2 ≤ k+2 by omega)
  have hs := (paired_sums k).2
  rw [show k+3 = k+2+1 by rfl]
  simp only [P,Z,next] at hd ⊢
  omega

theorem balance (k : ℕ) :
    (Z k).g + (E k).f = (Z k).f + (E k).g + 1 := by
  cases k <;> simp [Z,next,E]
  omega

theorem offset (k : ℕ) :
    2*(Z k).g + 4*(E k).f + 2*(Z k).p + 2*(E k).d =
    2*(Z k).f + 4*(E k).g + 2*(Z k).d + 2*(E k).p + 4 := by
  cases k with
  | zero => rfl
  | succ k =>
    have := balance k
    simp only [E,Z,next]
    omega

def prediction (k : ℕ) := P (Z k) + Q (E k) - 2*(k:ℤ) - 26

theorem predict_law (k : ℕ) :
    prediction (k+4) - 2*prediction (k+3) - prediction k = 4*((k:ℤ)+17) := by
  have := offset k
  simp only [prediction,P,Q,E,Z,next]
  omega


/-! Absolute placements, with starting vertex and ordered tail. -/

abbrev Walk := V × Path
variable {q t : Walk}

def pts (q : Walk) : Path := q.1 :: q.2
def finish (q : Walk) := tip q.1 q.2
def board (n : ℕ) : Set Walk := {q | q.1 ∈ grid n ∧ Plays (grid n) q.1 q.2}
def inside (n : ℕ) : Set Walk := {q | q ∈ board n ∧ (finish q).1 ∉ walls n}

theorem in_grid : (x,r) ∈ grid n ↔ 0 ≤ x ∧ x < (n:ℤ) ∧ -1 ≤ r ∧ r ≤ 1 := by
  simp only [grid,mem_product,mem_Ico,mem_Icc,and_assoc]

theorem first_fiber (s : V → Set Path) (hs : ∀ u, (s u).Finite) (u : V) :
    {q : Walk | q.1 = u ∧ q.2 ∈ s u}.Finite ∧
    {q : Walk | q.1 = u ∧ q.2 ∈ s u}.ncard = (s u).ncard := by
  have he : {q : Walk | q.1 = u ∧ q.2 ∈ s u} = Prod.mk u '' s u := by
    ext ⟨v,p⟩
    simp only [Set.mem_ofPred_eq,Set.mem_image,Prod.mk.injEq]
    grind
  rw [he,Set.ncard_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  exact ⟨(hs u).image _,rfl⟩

theorem walk_add {S T : Set Walk} {a b : ℕ}
    (ha : S.Finite ∧ S.ncard = a) (hb : T.Finite ∧ T.ncard = b) (h : Disjoint S T) :
    (S ∪ T).Finite ∧ (S ∪ T).ncard = a+b :=
  ⟨ha.1.union hb.1, by rw [Set.ncard_union_eq h ha.1 hb.1,ha.2,hb.2]⟩

theorem fiber_sum (s : V → Set Path) (hs : ∀ u, (s u).Finite) (n : ℕ) :
    {q : Walk | q.1 ∈ grid n ∧ q.2 ∈ s q.1}.Finite ∧
    {q : Walk | q.1 ∈ grid n ∧ q.2 ∈ s q.1}.ncard =
      ∑ j ∈ range n, ((s (j,1)).ncard + (s (j,0)).ncard + (s (j,-1)).ncard) := by
  induction n with
  | zero =>
    have he : {q : Walk | q.1 ∈ grid 0 ∧ q.2 ∈ s q.1} = ∅ := by
      ext ⟨⟨x,r⟩,p⟩
      simp [in_grid,show ¬(0 ≤ x ∧ x < 0 ∧ -1 ≤ r ∧ r ≤ 1) by omega]
    simp [he]
  | succ n ih =>
    let A (u : V) := {q : Walk | q.1 = u ∧ q.2 ∈ s u}
    have he : {q : Walk | q.1 ∈ grid (n+1) ∧ q.2 ∈ s q.1} =
        {q : Walk | q.1 ∈ grid n ∧ q.2 ∈ s q.1} ∪ (A (n,1) ∪ A (n,0) ∪ A (n,-1)) := by
      ext ⟨⟨y,r⟩,p⟩
      simp only [A,Set.mem_union,Set.mem_ofPred_eq,Prod.mk.injEq,in_grid]
      have hl : -1 ≤ r ∧ r ≤ 1 → r = 1 ∨ r = 0 ∨ r = -1 := by omega
      grind
    rw [he,sum_range_succ]
    apply walk_add ih
    · refine walk_add ?_ (first_fiber s hs (n,-1)) ?_
      · apply walk_add (first_fiber s hs (n,1)) (first_fiber s hs (n,0))
        simp only [Set.disjoint_left,Set.mem_ofPred_eq]
        grind
      · simp only [Set.disjoint_left,Set.mem_union,Set.mem_ofPred_eq,A]
        grind
    · simp only [Set.disjoint_left,Set.mem_union,Set.mem_ofPred_eq,A]
      rintro ⟨⟨y,r⟩,p⟩ ⟨hy,_⟩ hh
      rw [in_grid] at hy
      grind

theorem board_fin (n : ℕ) : (board n).Finite := (fiber_sum _ (paths_finite (grid n)) n).1

theorem board_count (hn : 2 ≤ n) : (board n).ncard = 2*T n := by
  change {q : Walk | q.1 ∈ grid n ∧ q.2 ∈ paths (grid n) q.1}.ncard = _
  rw [(fiber_sum _ (paths_finite (grid n)) n).2,total hn]
  change (∑ j ∈ range n, (count (grid n) (j,1) + count (grid n) (j,0) +
    count (grid n) (j,-1))) = _
  let f (j : ℕ) := contribution (n-1-j) j
  have hs : ∀ j ∈ range n,
      count (grid n) (j,1) + count (grid n) (j,0) + count (grid n) (j,-1) =
        f (n-1-j) + f j := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [column (box_grid hj') (by omega)]
    unfold f
    rw [show n-1-(n-1-j) = j by omega]
  rw [sum_congr rfl hs,sum_add_distrib,sum_range_reflect f,two_mul]

theorem inside_fin (n : ℕ) : (inside n).Finite := (board_fin n).subset fun _ h => h.1

theorem inside_count (hn : 2 ≤ n) :
    (inside n).ncard + 2*endTotal n = 2*T n := by
  let S := {q : Walk | q.1 ∈ grid n ∧ q.2 ∈ chosen (walls n) (grid n) q.1}
  have hs := fiber_sum _ (chosen_fin (walls n) (grid n)) n
  have he : S.ncard = 2*endTotal n := hs.2.trans (mark_sum hn)
  have hu : board n = inside n ∪ S := by
    ext q
    simp only [inside,board,S,chosen,Set.mem_union,Set.mem_ofPred_eq,finish]
    tauto
  have hd : Disjoint (inside n) S := Set.disjoint_left.mpr fun _ h g => h.2 g.2.2
  rw [← board_count hn,hu,Set.ncard_union_eq hd (inside_fin _) hs.1,he]


theorem used (h : Plays F u p) (hv : v ∈ p) : v ∈ F := by
  induction p generalizing F u with
  | nil => contradiction
  | cons z p ih =>
    rcases List.mem_cons.mp hv with rfl|hv
    · exact h.1
    · exact (mem_drop.mp (ih h.2.2 hv)).1

theorem tip_mem (u : V) (p : Path) : tip u p ∈ u::p := by
  induction p generalizing u with
  | nil => simp [tip]
  | cons v p ih => exact List.mem_cons_of_mem _ (ih v)

theorem start_ne_end (h : Plays F u (v::p)) : u ≠ tip v p := by
  rcases List.mem_cons.mp (tip_mem v p) with he|he
  · rw [he]
    have ha := h.2.1
    unfold Adj at ha
    rintro rfl
    omega
  · exact (mem_drop.mp (used h.2.2 he)).2.1

theorem finish_mem (q : Walk) : finish q ∈ pts q := tip_mem _ _

theorem bounds (h : q ∈ board n) (hv : v ∈ pts q) :
    0 ≤ v.1 ∧ v.1 < (n:ℤ) ∧ -1 ≤ v.2 ∧ v.2 ≤ 1 := by
  apply in_grid.mp
  rcases List.mem_cons.mp hv with he|he
  · exact he.symm ▸ h.1
  · exact used h.2 he

theorem no_exit (h : Plays F u p) (hv : v ∈ F) (ha : Adj (tip u p) v)
    (hp : ∀ z ∈ u::p, ¬ Apart z v → z = tip u p) : False := by
  induction p generalizing u F with
  | nil => exact h v hv ha
  | cons z p ih =>
    have hw : Apart u v := by
      by_contra hh
      exact start_ne_end h (hp u (by simp) hh)
    exact ih h.2.2 (mem_drop.mpr ⟨hv,hw⟩) ha
      (fun w hh => hp w (List.mem_cons_of_mem _ hh))

/-- Any extremum attained at the terminal has to touch the corresponding wall. -/
theorem low_x (h : q ∈ board n) (he : ∀ z ∈ pts q, (finish q).1 ≤ z.1) :
    (finish q).1 = 0 := by
  have ht := bounds h (finish_mem q)
  by_contra hn
  let v := ((finish q).1-1,(finish q).2)
  have hv : v ∈ grid n := in_grid.mpr (by omega)
  refine no_exit h.2 hv (.inr ⟨rfl,.inr rfl⟩) ?_
  intro z hz hh
  have := he z hz
  change ¬Apart z ((finish q).1-1,(finish q).2) at hh
  change z = finish q
  simp only [Apart,Adj,ne_eq,Prod.ext_iff] at hh ⊢
  omega

theorem high_x (h : q ∈ board n) (he : ∀ z ∈ pts q, z.1 ≤ (finish q).1) :
    (finish q).1 = (n:ℤ)-1 := by
  have ht := bounds h (finish_mem q)
  by_contra hn
  let v := ((finish q).1+1,(finish q).2)
  have hv : v ∈ grid n := in_grid.mpr (by omega)
  refine no_exit h.2 hv (.inr ⟨rfl,.inl rfl⟩) ?_
  intro z hz hh
  have := he z hz
  change ¬Apart z ((finish q).1+1,(finish q).2) at hh
  change z = finish q
  simp only [Apart,Adj,ne_eq,Prod.ext_iff] at hh ⊢
  omega

theorem low_y (h : q ∈ board n) (he : ∀ z ∈ pts q, (finish q).2 ≤ z.2) :
    (finish q).2 = -1 := by
  have ht := bounds h (finish_mem q)
  by_contra hn
  let v := ((finish q).1,(finish q).2-1)
  have hv : v ∈ grid n := in_grid.mpr (by omega)
  refine no_exit h.2 hv (.inl ⟨rfl,.inr rfl⟩) ?_
  intro z hz hh
  have := he z hz
  change ¬Apart z ((finish q).1,(finish q).2-1) at hh
  change z = finish q
  simp only [Apart,Adj,ne_eq,Prod.ext_iff] at hh ⊢
  omega

theorem high_y (h : q ∈ board n) (he : ∀ z ∈ pts q, z.2 ≤ (finish q).2) :
    (finish q).2 = 1 := by
  have ht := bounds h (finish_mem q)
  by_contra hn
  let v := ((finish q).1,(finish q).2+1)
  have hv : v ∈ grid n := in_grid.mpr (by omega)
  refine no_exit h.2 hv (.inl ⟨rfl,.inl rfl⟩) ?_
  intro z hz hh
  have := he z hz
  change ¬Apart z ((finish q).1,(finish q).2+1) at hh
  change z = finish q
  simp only [Apart,Adj,ne_eq,Prod.ext_iff] at hh ⊢
  omega


/-! Rigid motions preserve validity when the used vertices still fit and no
new neighbor of the terminal becomes available. -/

def carry (g : V → V) (q : Walk) : Walk := (g q.1,q.2.map g)

@[simp] theorem finish_carry (g : V → V) (q : Walk) : finish (carry g q) = g (finish q) :=
  tip_map _ _ _

theorem pts_carry (g : V → V) (q : Walk) : pts (carry g q) = (pts q).map g := rfl

theorem compose (f g : V → V) (q : Walk) :
    carry f (carry g q) = carry (f ∘ g) q := by simp [carry]

theorem congr_motion (q : Walk) {f g : V → V} (h : ∀ v, f v = g v) :
    carry f q = carry g q := by rw [funext h]

@[simp] theorem identity_motion (q : Walk) : carry id q = q := by simp [carry]

structure Motion (g : V → V) : Prop where
  inj : Function.Injective g
  adj : ∀ u v, Adj (g u) (g v) ↔ Adj u v

theorem Motion.apart {g : V → V} (hg : Motion g) (u v : V) :
    Apart (g u) (g v) ↔ Apart u v := by simp only [Apart,ne_eq,hg.inj.eq_iff,hg.adj]

theorem transport_play {g : V → V} (hg : Motion g) {G : Board} (h : Plays F u p)
    (hv : ∀ z ∈ p, g z ∈ G)
    (hw : ∀ w ∈ G, Adj (g (tip u p)) w → ∃ z ∈ F, g z = w) :
    Plays G (g u) (p.map g) := by
  induction p generalizing u F G with
  | nil =>
    intro w h1 ha
    obtain ⟨z,hz,rfl⟩ := hw w h1 ha
    exact h z hz ((hg.adj ..).mp ha)
  | cons v p ih =>
    refine ⟨hv _ (by simp),(hg.adj ..).mpr h.2.1,ih h.2.2 ?_ ?_⟩
    · intro z hz
      exact mem_drop.mpr ⟨hv _ (by simp [hz]),(hg.apart ..).mpr (mem_drop.mp (used h.2.2 hz)).2⟩
    · intro w hw' ha
      obtain ⟨z,hz,rfl⟩ := hw w (mem_drop.mp hw').1 ha
      exact ⟨z,mem_drop.mpr ⟨hz,(hg.apart ..).mp (mem_drop.mp hw').2⟩,rfl⟩

theorem transport {g : V → V} (hg : Motion g) (h : q ∈ board n)
    (hv : ∀ z ∈ pts q, g z ∈ grid m)
    (hw : ∀ w ∈ grid m, Adj (g (finish q)) w → ∃ z ∈ grid n, g z = w) :
    carry g q ∈ board m :=
  ⟨hv q.1 List.mem_cons_self,transport_play hg h.2 (fun _ hz => hv _ (List.mem_cons_of_mem _ hz)) hw⟩

def slide (d : ℤ) (v : V) : V := (v.1+d,v.2)

theorem linear_slide (d : ℤ) : Motion (slide d) := by
  constructor
  · intro u v h
    simp only [slide,Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  · intro u v
    simp only [slide,Adj]
    omega

/-- Sliding between strips is valid when a terminal at a side stays on that side. -/
theorem reposition (h : q ∈ board n) (d : ℤ)
    (fit : ∀ z ∈ pts q, 0 ≤ z.1+d ∧ z.1+d < (m:ℤ))
    (hl : (finish q).1 = 0 → (finish q).1+d = 0)
    (hr : (finish q).1 = (n:ℤ)-1 → (finish q).1+d = (m:ℤ)-1) :
    carry (slide d) q ∈ board m := by
  apply transport (linear_slide d) h
  · intro z hz
    have hf := fit z hz
    exact in_grid.mpr ⟨hf.1,hf.2,(bounds h hz).2.2⟩
  · rintro ⟨y,s⟩ hw ha
    have ht := bounds h (finish_mem q)
    rw [in_grid] at hw
    simp only [slide,Adj] at ha
    exact ⟨(y-d,s),in_grid.mpr (by omega),by simp [slide]⟩



/-- Anchor the ordered list of vertices at its terminal vertex. -/
def relative (u v : V) : V := (v.1-u.1,v.2-u.2)
def pose (q : Walk) := carry (relative (finish q)) q
def oriented (n : ℕ) := pose '' board n

theorem recover (q : Walk) :
    carry (fun v => (v.1+(finish q).1,v.2+(finish q).2)) (pose q) = q := by
  rw [pose,compose]
  conv => rhs; rw [← identity_motion q]
  apply congr_motion
  intro v
  simp [relative]

theorem pose_slide (d : ℤ) (q : Walk) : pose (carry (slide d) q) = pose q := by
  rw [pose,finish_carry,compose,pose]
  apply congr_motion
  intro v
  simp [relative,slide]

theorem matching (he : pose q = pose t) (hv : v ∈ pts q) :
    ∃ w ∈ pts t, v.1-(finish q).1 = w.1-(finish t).1 ∧
      v.2-(finish q).2 = w.2-(finish t).2 := by
  have hm : relative (finish q) v ∈ pts (pose q) := by
    rw [pose,pts_carry]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  rw [he,pose,pts_carry] at hm
  obtain ⟨w,hw,hwv⟩ := List.mem_map.mp hm
  exact ⟨w,hw,Prod.mk.inj hwv.symm⟩

/-- There is no vertical translation freedom in a strip of height three. -/
theorem y_le (hq : q ∈ board n) (ht : t ∈ board n) (he : pose q = pose t) :
    (finish t).2 ≤ (finish q).2 := by
  by_contra! hh
  have hb := bounds hq (finish_mem q)
  have hb' := bounds ht (finish_mem t)
  have hl : (finish q).2 = -1 := by
    by_contra hz
    have htop := high_y hq (by
      intro z hz'
      obtain ⟨w,hw,_,h⟩ := matching he hz'
      have := bounds ht hw
      omega)
    omega
  have hlow := low_y ht (by
    intro z hz
    obtain ⟨w,hw,_,h⟩ := matching he.symm hz
    have := bounds hq hw
    omega)
  omega

theorem slide_zero (q : Walk) : carry (slide 0) q = q := by
  rw [show slide 0 = id from by funext v; simp [slide],identity_motion]

theorem internal_move (hq : q ∈ inside n) (d : ℤ) (hd : 0 ≤ d ∧ d ≤ 1) :
    carry (slide d) q ∈ board (n+1) := by
  have hw := hq.2
  simp only [walls,mem_insert,mem_singleton] at hw
  apply reposition hq.1
  · intro z hz
    have := bounds hq.1 hz
    omega
  · intro he; exact (hw (.inl he)).elim
  · intro he; exact (hw (.inr he)).elim

theorem inside_sub (n : ℕ) : inside n ⊆ board (n+1) := by
  intro q h
  simpa only [slide_zero] using internal_move h 0 (by omega)

/-- A second placement to the right forces the first placement to belong
to the substrip with the last column removed, with an interior terminal. -/
theorem further (hq : q ∈ board (n+1)) (ht : t ∈ board (n+1)) (he : pose q = pose t)
    (hd : (finish q).1 < (finish t).1) : q ∈ inside n := by
  have hf (z : V) (hz : z ∈ pts q) : 0 ≤ z.1 ∧ z.1 < (n:ℤ) := by
    obtain ⟨w,hw,ha,_⟩ := matching he hz
    have := bounds ht hw
    have := bounds hq hz
    omega
  have hq' := hf _ (finish_mem q)
  have hgt : (finish q).1 ≠ 0 := by
    intro hz
    have := low_x ht (by
      intro z hz'
      obtain ⟨w,hw,ha,_⟩ := matching he.symm hz'
      have := hf w hw
      omega)
    omega
  have hlt : (finish q).1 ≠ (n:ℤ)-1 := by
    intro hz
    have := high_x hq (fun z hz' => by have := hf z hz'; omega)
    omega
  have hsmall : carry (slide 0) q ∈ board n := by
    apply reposition hq
    · intro z hz; simpa using hf z hz
    · simp
    · omega
  rw [slide_zero] at hsmall
  exact ⟨hsmall,by simp [walls,hgt,hlt]⟩

theorem unique_pose (n : ℕ) : Set.InjOn pose (board (n+1) \ inside n) := by
  intro q hq t ht he
  have h1 : (finish q).1 = (finish t).1 :=
    le_antisymm (le_of_not_gt (fun h => ht.2 (further ht.1 hq.1 he.symm h)))
      (le_of_not_gt (fun h => hq.2 (further hq.1 ht.1 he h)))
  have h2 : (finish q).2 = (finish t).2 :=
    le_antisymm (y_le ht.1 hq.1 he.symm) (y_le hq.1 ht.1 he)
  have h := recover q
  rw [he,h1,h2,recover] at h
  exact h.symm

theorem rightmost (n : ℕ) : oriented (n+1) = pose '' (board (n+1) \ inside n) := by
  classical
  refine Set.Subset.antisymm ?_ (Set.image_mono Set.sdiff_subset)
  rintro _ ⟨q,hq,rfl⟩
  let S := {t ∈ board (n+1) | pose t = pose q}
  have hs : S.Finite := (board_fin _).subset fun _ h => h.1
  have hne : hs.toFinset.Nonempty := ⟨q,hs.mem_toFinset.mpr ⟨hq,rfl⟩⟩
  obtain ⟨t,ht,hm⟩ := hs.toFinset.exists_max_image (fun t => (finish t).1) hne
  obtain ⟨ht,he⟩ := hs.mem_toFinset.mp ht
  refine ⟨t,⟨ht,?_⟩,he⟩
  intro h
  have ht' : carry (slide 1) t ∈ S :=
    ⟨internal_move h 1 (by omega),(pose_slide ..).trans he⟩
  have hf := hm _ (hs.mem_toFinset.mpr ht')
  rw [finish_carry] at hf
  simp [slide] at hf

theorem translation_count (hn : 2 ≤ n) :
    (oriented (n+1)).ncard + 2*T n = 2*T (n+1) + 2*endTotal n := by
  rw [rightmost,(unique_pose n).ncard_image]
  have h := Set.ncard_sdiff_add_ncard_of_subset (inside_sub n) (board_fin _)
  rw [board_count (by omega)] at h
  have := inside_count hn
  omega


/-! Quarter-turns. The ordered shape retains the direction of traversal. -/

def turn (v : V) : V := (-v.2,v.1)
def rot (q : Walk) := carry turn q
def half (n : ℕ) (v : V) : V := ((n:ℤ)-1-v.1,-v.2)
def quarter (v : V) : V := (1-v.2,v.1-1)

theorem rot_four (q : Walk) : rot (rot (rot (rot q))) = q := by
  simp only [rot,compose]
  conv => rhs; rw [← identity_motion q]
  apply congr_motion
  intro v
  simp [turn]

theorem rot_inj : Function.Injective rot :=
  Function.LeftInverse.injective (show Function.LeftInverse (fun q => rot (rot (rot q))) rot
    from rot_four)

theorem turn_twice (q : Walk) (n : ℕ) :
    pose (carry (half n) q) = rot (rot (pose q)) := by
  simp only [pose,finish_carry,rot,compose]
  apply congr_motion
  intro v
  simp only [Function.comp_apply,turn,relative,half,Prod.mk.injEq]
  omega

theorem turn_once (q : Walk) : pose (carry quarter q) = rot (pose q) := by
  simp only [pose,finish_carry,rot,compose]
  apply congr_motion
  intro v
  simp only [Function.comp_apply,turn,relative,quarter,Prod.mk.injEq]
  omega

theorem self_motion {g : V → V} (hg : Motion g)
    (closed : ∀ v ∈ grid n, g v ∈ grid n)
    (surj : ∀ v ∈ grid n, ∃ z ∈ grid n, g z = v)
    (h : q ∈ board n) : carry g q ∈ board n := by
  apply transport hg h
  · exact fun _ hz => closed _ (in_grid.mpr (bounds h hz))
  · exact fun _ hz _ => surj _ hz

theorem half_closed (h : q ∈ oriented n) : rot (rot q) ∈ oriented n := by
  obtain ⟨q,hq,rfl⟩ := h
  refine ⟨carry (half n) q,?_,turn_twice q n⟩
  have hh (z : V) : half n (half n z) = z := by
    simp only [half,Prod.ext_iff]
    omega
  have hg : Motion (half n) := by
    refine ⟨Function.LeftInverse.injective hh,fun u v => ?_⟩
    simp only [half,Adj]
    omega
  have hb (v : V) (hv : v ∈ grid n) : half n v ∈ grid n := by
    obtain ⟨y,s⟩ := v
    rw [in_grid] at hv
    simp only [half,in_grid]
    omega
  exact self_motion hg hb (fun v hv => ⟨_,hb _ hv,hh v⟩) hq

theorem square_closed (h : q ∈ oriented 3) : rot q ∈ oriented 3 := by
  obtain ⟨q,hq,rfl⟩ := h
  refine ⟨carry quarter q,?_,turn_once q⟩
  have hg : Motion quarter := by
    constructor
    · intro u v he
      simp only [quarter,Prod.mk.injEq] at he
      exact Prod.ext (by omega) (by omega)
    · intro u v
      simp only [quarter,Adj]
      omega
  apply self_motion hg _ _ hq
  · rintro ⟨y,s⟩ hv
    rw [in_grid] at hv
    simp only [quarter,in_grid]
    omega
  · rintro ⟨y,s⟩ hv
    rw [in_grid] at hv
    exact ⟨(s+1,1-y),in_grid.mpr (by omega),by simp [quarter]⟩

theorem small_embeds (hn : 3 ≤ n) : oriented 3 ⊆ oriented n := by
  rintro _ ⟨q,hq,rfl⟩
  let d := if (finish q).1 = 2 then (n:ℤ)-3 else 0
  refine ⟨carry (slide d) q,?_,pose_slide d q⟩
  apply reposition hq
  · intro z hz
    have := bounds hq hz
    unfold d; split <;> omega
  · unfold d; split <;> omega
  · unfold d; split <;> omega

/-- A shape fitting both orientations lies in a three-by-three window.
Clipping the window to the strip keeps all the used vertices. -/
theorem square_window (hn : 3 ≤ n) (hq : q ∈ board n) (ht : t ∈ board n)
    (he : pose q = rot (pose t)) : pose q ∈ oriented 3 := by
  let d := max 0 (min ((n:ℤ)-3) ((finish q).1 + (finish t).2 - 1))
  have hf (z : V) (hz : z ∈ pts q) : 0 ≤ z.1 + -d ∧ z.1 + -d < (3:ℤ) := by
    have hm : relative (finish q) z ∈ pts (pose q) := by
      rw [pose,pts_carry]
      exact List.mem_map.mpr ⟨z,hz,rfl⟩
    rw [he,rot,pose,compose,pts_carry] at hm
    obtain ⟨w,hw,hwz⟩ := List.mem_map.mp hm
    have := bounds hq hz
    have := bounds ht hw
    simp only [Function.comp_apply,turn,relative,Prod.mk.injEq] at hwz
    unfold d
    omega
  refine ⟨carry (slide (-d)) q,?_,pose_slide _ _⟩
  have hh := hf _ (finish_mem q)
  have hd : 0 ≤ d ∧ d ≤ (n:ℤ)-3 := by unfold d; omega
  exact reposition hq _ hf (by omega) (by omega)

theorem overlap (hn : 3 ≤ n) :
    oriented n ∩ rot '' oriented n = oriented 3 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨q,hq,rfl⟩,t,⟨s,hs,rfl⟩,he⟩
    exact square_window hn hq hs he.symm
  · intro q hq
    exact ⟨small_embeds hn hq,_,small_embeds hn (square_closed (half_closed hq)),rot_four q⟩


def extended (n : ℕ) := oriented n ∪ rot '' oriented n
def heading (q : Walk) := relative q.1 (q.2.headD q.1)
def facing (n : ℕ) (v : V) := {q ∈ extended n | heading q = v}

/-- A representative of a directed shape has its terminal at the origin and
its first step pointing east. Reflections and reversals are not quotiented out. -/
def shapes (n : ℕ) := (facing n (1,0)).ncard

theorem finite_oriented (n : ℕ) : (oriented n).Finite := (board_fin n).image _
theorem finite_ext (n : ℕ) : (extended n).Finite :=
  (finite_oriented _).union ((finite_oriented _).image _)
theorem finite_face (n : ℕ) (v : V) : (facing n v).Finite :=
  (finite_ext n).subset fun _ h => h.1

theorem rot_closed (h : q ∈ extended n) : rot q ∈ extended n := by
  rcases h with h|⟨q,hq,rfl⟩
  · exact Or.inr ⟨q,h,rfl⟩
  · exact Or.inl (half_closed hq)

theorem heading_rot (q : Walk) : heading (rot q) = turn (heading q) := by
  obtain ⟨u,_|⟨v,p⟩⟩ := q <;> simp [heading,relative,rot,carry,turn]
  omega

theorem heading_pose (q : Walk) : heading (pose q) = heading q := by
  obtain ⟨u,_|⟨v,p⟩⟩ := q <;> simp [heading,pose,carry,relative]

theorem first_step (h : q ∈ board n) : Adj (0,0) (heading q) := by
  obtain ⟨u,_|⟨v,p⟩⟩ := q
  · have hl := low_y h (by simp [pts,finish,tip])
    have hh := high_y h (by simp [pts,finish,tip])
    omega
  · have ha : Adj u v := h.2.2.1
    simp only [heading,List.headD_cons,relative,Adj] at *
    omega

theorem any_heading (h : q ∈ extended n) : Adj (0,0) (heading q) := by
  rcases h with ⟨q,hq,rfl⟩|⟨_,⟨q,hq,rfl⟩,rfl⟩
  · rw [heading_pose]
    exact first_step hq
  · rw [heading_rot,heading_pose]
    have := first_step hq
    simp only [Adj,turn] at this ⊢
    omega

theorem turn_size (n : ℕ) (v : V) : (facing n (turn v)).ncard = (facing n v).ncard := by
  have he : facing n (turn v) = rot '' facing n v := by
    ext q
    constructor
    · rintro ⟨hq,hv⟩
      refine ⟨rot (rot (rot q)),⟨rot_closed (rot_closed (rot_closed hq)),?_⟩,rot_four q⟩
      simp only [heading_rot,hv]
      simp [turn]
    · rintro ⟨q,⟨hq,hv⟩,rfl⟩
      exact ⟨rot_closed hq,by rw [heading_rot,hv]⟩
  rw [he,Set.ncard_image_of_injective _ rot_inj]

theorem four_headings (n : ℕ) : (extended n).ncard = 4*shapes n := by
  have hh : extended n =
      (facing n (1,0) ∪ facing n (0,1)) ∪ (facing n (-1,0) ∪ facing n (0,-1)) := by
    ext q
    simp only [facing,Set.mem_union,Set.mem_ofPred_eq]
    by_cases h : q ∈ extended n
    · simp only [h,true_and,true_iff]
      have ha := any_heading h
      generalize heading q = v at ha ⊢
      obtain ⟨y,r⟩ := v
      simp only [Adj,Prod.mk.injEq] at ha ⊢
      omega
    · simp [h]
  have ht : (facing n (0,1)).ncard = (facing n (1,0)).ncard := by
    simpa [turn] using turn_size n (1,0)
  have hl : (facing n (-1,0)).ncard = (facing n (0,1)).ncard := by
    simpa [turn] using turn_size n (0,1)
  have hb : (facing n (0,-1)).ncard = (facing n (-1,0)).ncard := by
    simpa [turn] using turn_size n (-1,0)
  have hf (v : V) := And.intro (finite_face n v) (Eq.refl (facing n v).ncard)
  have hc := walk_add
    (walk_add (hf (1,0)) (hf (0,1))
      (by simp only [Set.disjoint_left,facing,Set.mem_ofPred_eq]; grind))
    (walk_add (hf (-1,0)) (hf (0,-1))
      (by simp only [Set.disjoint_left,facing,Set.mem_ofPred_eq]; grind))
    (by simp only [Set.disjoint_left,facing,Set.mem_union,Set.mem_ofPred_eq]; grind)
  rw [hh,hc.2,hb,hl,ht,shapes]
  omega

theorem square_size : (oriented 3).ncard = 64 := by
  have h := translation_count (n := 2) (by omega)
  have t3 : T 3 = 32 := by
    rw [total (by omega)]
    norm_num [sum_range_succ,contribution_succ,contribution_zero,Z,next,rebate_succ,show rebate 0 = 1 by rfl]
  have t2 : T 2 = 10 := by
    rw [total (by omega)]
    norm_num [sum_range_succ,contribution_succ,contribution_zero,Z,next,show rebate 0 = 1 by rfl]
  have e2 : endTotal 2 = 10 := by
    have h2 := edge_form 0
    norm_num [E,Q] at h2
    omega
  change (oriented 3).ncard + 2*T 2 = 2*T 3 + 2*endTotal 2 at h
  rw [t3,t2,e2] at h
  omega

theorem rotation_count (hn : 3 ≤ n) :
    4*shapes n + 64 = 2*(oriented n).ncard := by
  have hf := finite_oriented n
  have hu := Set.ncard_union_add_ncard_inter _ _ hf (hf.image rot)
  rw [overlap hn,square_size,Set.ncard_image_of_injective _ rot_inj] at hu
  rw [← four_headings,two_mul]
  exact hu

theorem exact_law (k : ℕ) :
    (shapes (k+3) : ℤ) = (T (k+3) : ℤ) - T (k+2) + endTotal (k+2) - 16 := by
  have hu := translation_count (show 2 ≤ k+2 by omega)
  rw [show k+2+1 = k+3 by rfl] at hu
  have := rotation_count (show 3 ≤ k+3 by omega)
  omega

theorem shape_formula (k : ℕ) : (shapes (k+3) : ℤ) = prediction k := by
  rw [exact_law,delta_form,edge_form,prediction]
  ring

theorem A213249_three (hn : 7 ≤ n) :
    (shapes n : ℤ) - 2*shapes (n-1) - shapes (n-4) = 4*((n:ℤ)+10) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+7 := ⟨n-7,by omega⟩
  rw [show k+7-1 = k+3+3 by omega,show k+7-4 = k+3 by omega,
    show k+7 = k+4+3 by omega,shape_formula,shape_formula,shape_formula,predict_law]
  omega

theorem A213249_refuted (hn : 7 ≤ n) :
    (shapes n : ℤ) - 2*shapes (n-1) - shapes (n-4) ≠ 4*((n:ℤ)+11) := by
  rw [A213249_three hn]
  omega


theorem shape_values : shapes 3 = 16 ∧ shapes 6 = 398 ∧ shapes 7 = 880 := by
  have h := shape_formula 0
  have g := shape_formula 3
  have f := shape_formula 4
  norm_num [prediction,P,Q,E,Z,next] at h g f
  omega

#print axioms split_hits
#print axioms marked_edges
#print axioms mark_sum
#print axioms edge_form
#print axioms predict_law
#print axioms board_count
#print axioms inside_count
#print axioms translation_count
#print axioms overlap
#print axioms four_headings
#print axioms rotation_count
#print axioms exact_law
#print axioms shape_formula
#print axioms A213249_three
#print axioms A213249_refuted
#print axioms shape_values

end
end StripShapes
end
