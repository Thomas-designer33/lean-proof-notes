/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Shapes of complete induced paths on two rows. A213431 and A213249.
  As in LadderPaths, paths are listed from the terminal back to the start.
-/
module
public import LadderEndpoints
public import LadderPaths

@[expose] public section
namespace LadderShapes
noncomputable section
open LadderPaths LadderEndpoints Finset

variable {x n k : ℕ} {b c r : Bool} {p : Walk} {s t : Bits} {u v z : V}
abbrev Point := ℤ × ℤ
abbrev Picture := List Point

def row (b : Bool) : ℤ := if b then 1 else 0

theorem complement (b : Bool) : row (!b) = 1-row b := by cases b <;> simp [row]
theorem row_inj : Function.Injective row := by
  intro b c h
  simp [row] at h
  grind

/-- Dot product and signed area in the frame of the first unit step.
The first point becomes the origin and the next one becomes (1,0). -/
def frame (u v z : V) : Point :=
  (((v.1:ℤ)-u.1)*((z.1:ℤ)-u.1) + (row v.2-row u.2)*(row z.2-row u.2),
   ((v.1:ℤ)-u.1)*(row z.2-row u.2) - (row v.2-row u.2)*((z.1:ℤ)-u.1))

theorem frame_unit (ha : Adj u v) : ((v.1:ℤ) - u.1)^2 + (row v.2 - row u.2)^2 = 1 := by
  rcases ha with ⟨he,hb⟩|⟨hh,he⟩
  · have hb' := (show row v.2 ≠ row u.2 from fun h => hb (row_inj h).symm)
    have hb0 (b : Bool) : 0 ≤ row b ∧ row b ≤ 1 := by unfold row; split <;> omega
    have := hb0 u.2
    have := hb0 v.2
    have hd : row v.2 - row u.2 = 1 ∨ row v.2 - row u.2 = -1 := by omega
    rcases hd with h|h <;> simp [he,h]
  · have hd : (v.1:ℤ) - u.1 = 1 ∨ (v.1:ℤ) - u.1 = -1 := by omega
    rcases hd with h|h <;> simp [he,h]

/-- The frame is an orientation-preserving rotation after translation.
Its transpose recovers every displacement. -/
theorem frame_inverse (ha : Adj u v) (z : V) :
    ((v.1:ℤ) - u.1)*(frame u v z).1 - (row v.2-row u.2)*(frame u v z).2 = (z.1:ℤ)-u.1 ∧
    (row v.2-row u.2)*(frame u v z).1 + ((v.1:ℤ) - u.1)*(frame u v z).2 = row z.2-row u.2 := by
  have h := frame_unit ha
  simp only [frame]
  constructor
  · apply Eq.trans (b := (((v.1:ℤ)-u.1)^2+(row v.2-row u.2)^2)*((z.1:ℤ)-u.1))
    · ring
    · rw [h,one_mul]
  · apply Eq.trans (b := (((v.1:ℤ)-u.1)^2+(row v.2-row u.2)^2)*(row z.2-row u.2))
    · ring
    · rw [h,one_mul]

def view : Walk → Picture
  | u::v::p => (u::v::p).map (frame u v)
  | _ => []

theorem view_len (hp : 3 ≤ p.length) : (view p).length = p.length := by
  obtain _|⟨u,_|⟨v,p⟩⟩ := p <;> simp_all [view]

def turn (n : ℕ) (u : V) := (n-1-u.1,!u.2)

theorem frame_turn (hu : u.1 < n) (hv : v.1 < n) (hz : z.1 < n) :
    frame (turn n u) (turn n v) (turn n z) = frame u v z := by
  have cv (a : ℕ) (ha : a < n) : ((n-1-a:ℕ):ℤ) = (n:ℤ)-1-a := by omega
  simp only [frame,turn,complement,cv _ hu,cv _ hv,cv _ hz,Prod.mk.injEq]
  constructor <;> ring

theorem view_turn (hi : Inside n p) : view (p.map (turn n)) = view p := by
  obtain _|⟨u,_|⟨v,p⟩⟩ := p
  · rfl
  · rfl
  change ((u::v::p).map (turn n)).map (frame (turn n u) (turn n v)) = (u::v::p).map (frame u v)
  rw [List.map_map]
  exact List.map_congr_left fun z hz => frame_turn (hi _ (by simp)) (hi _ (by simp)) (hi z hz)

theorem turn_run (n x : ℕ) (b : Bool) (s : Bits) :
    (run x b s).map (turn n) = (run x (!b) s).map (LadderPaths.reflect n) := by
  induction s generalizing x b with
  | nil => rfl
  | cons a s ih =>
    cases a <;> simp only [run,List.map_cons,ih,turn,LadderPaths.reflect]

def draw (b : Bool) (s : Bits) := view (run 0 b s)

theorem place_view (hs : s ∈ allWords n) (r b : Bool) :
    view (place n r b s) = draw (if r then !b else b) s := by
  cases r with
  | false => rfl
  | true =>
    have hi := (coded (as_code hs) (!b)).1.2.1
    have hh := view_turn hi
    rw [turn_run,Bool.not_not] at hh
    exact hh

/-- The first two bits have opposite values. -/
theorem initial (hs : s ∈ allWords n) :
    (∃ t, s = false::true::t) ∨ ∃ t, s = true::false::t := by
  obtain ⟨_,hj,hsp⟩ := all_mem.mp hs
  obtain _|⟨a,_|⟨c,s⟩⟩ := s
  · contradiction
  · contradiction
  cases a with
  | false =>
    have hc : c = true := hj.resolve_left Bool.false_ne_true
    exact Or.inl ⟨s,by rw [hc]⟩
  | true =>
    have hc : c = false := hsp.1
    exact Or.inr ⟨s,by rw [hc]⟩

def H (b : Bool) (z : V) : Point := (z.1,row z.2-row b)
def D (b : Bool) (z : V) : Point :=
  ((row (!b)-row b)*(row z.2-row b),-(row (!b)-row b)*(z.1:ℤ))

theorem horizontal (b : Bool) (s : Bits) :
    draw b (false::true::s) = (run 0 b (false::true::s)).map (H b) := by
  have he : frame (0,b) (1,b) = H b := by funext z; simp [frame,H]
  change (run 0 b (false::true::s)).map (frame (0,b) (1,b)) = _
  rw [he]

theorem vertical (b : Bool) (s : Bits) :
    draw b (true::false::s) = (run 0 b (true::false::s)).map (D b) := by
  have he : frame (0,b) (0,!b) = D b := by funext z; simp [frame,D]; ring
  change (run 0 b (true::false::s)).map (frame (0,b) (0,!b)) = _
  rw [he]


theorem H_inj (b : Bool) : Function.Injective (H b) := by
  intro u v h
  simp only [H,Prod.mk.injEq] at h
  exact Prod.ext (by omega) (row_inj (by omega))

theorem D_inj (b : Bool) : Function.Injective (D b) := by
  intro u v h
  have hne : row (!b)-row b ≠ 0 := sub_ne_zero.mpr
    (fun e => Bool.not_ne_self b (row_inj e))
  simp only [D,Prod.mk.injEq] at h
  have hu := mul_left_cancel₀ hne h.1
  have hv := mul_left_cancel₀ (neg_ne_zero.mpr hne) h.2
  exact Prod.ext (by omega) (row_inj (by omega))

theorem D_bound (b : Bool) (z : V) : (D b z).1 ≤ 1 := by
  have hb (c : Bool) : 0 ≤ row c ∧ row c ≤ 1 := by unfold row; split <;> omega
  have h1 := hb b
  have h2 := hb (!b)
  have h3 := hb z.2
  simp only [D]
  nlinarith [mul_nonneg (show 0 ≤ 1 - (row (!b)-row b) by omega)
    (show 0 ≤ 1 + (row z.2-row b) by omega),
    mul_nonneg (show 0 ≤ 1 + (row (!b)-row b) by omega)
    (show 0 ≤ 1 - (row z.2-row b) by omega)]

theorem equal_H (he : draw b (false::true::s) = draw c (false::true::t)) :
    b = c ∧ s = t := by
  rw [horizontal,horizontal] at he
  have e : H b (1,!b) = H c (1,!c) := by
    simp only [run,List.map_cons,List.cons.injEq] at he
    exact he.2.2.1
  have eq : b = c := by
    simp only [H,Prod.mk.injEq,complement] at e
    exact row_inj (by omega)
  subst c
  have hs := run_inj 0 b (List.map_injective_iff.mpr (H_inj b) he)
  exact ⟨rfl,by simpa using hs⟩

theorem equal_D (he : draw b (true::false::s) = draw c (true::false::t)) :
    b = c ∧ s = t := by
  rw [vertical,vertical] at he
  have e : D b (1,!b) = D c (1,!c) := by
    simp only [run,List.map_cons,List.cons.injEq] at he
    exact he.2.2.1
  have eq : b = c := by
    simp only [D,Prod.mk.injEq,complement,Nat.cast_one,mul_one] at e
    exact row_inj (by omega)
  subst c
  have hs := run_inj 0 b (List.map_injective_iff.mpr (D_inj b) he)
  exact ⟨rfl,by simpa using hs⟩

/-- A horizontal start followed by a third column has a point at distance two
along its first step. A vertical start can never have this property. -/
theorem different (hs : s ≠ []) (b c : Bool) (t : Bits) :
    draw b (false::true::s) ≠ draw c (true::false::t) := by
  rw [horizontal,vertical]
  intro he
  have hz : (2,!b) ∈ run 0 b (false::true::s) := by
    rw [run,run]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (run_head hs)))
  have hm := List.mem_map_of_mem (f := H b) hz
  rw [he] at hm
  obtain ⟨z,_,h⟩ := List.mem_map.mp hm
  have hd := D_bound c z
  rw [h] at hd
  norm_num [H] at hd

def omitWord : Bits := [false,true]
def keepWord : Bits := [true,false]

theorem short_turn (b : Bool) : draw b omitWord = draw (!b) keepWord := by
  unfold omitWord keepWord
  rw [horizontal,vertical]
  cases b <;> norm_num [run,H,D,row]

theorem unique {b c : Bool} {s t : Bits} (hs : s ∈ allWords n) (ht : t ∈ allWords n)
    (h1 : s ≠ omitWord) (h2 : t ≠ omitWord) (he : draw b s = draw c t) : b = c ∧ s = t := by
  rcases initial hs with ⟨s,rfl⟩|⟨s,rfl⟩ <;> rcases initial ht with ⟨t,rfl⟩|⟨t,rfl⟩
  · obtain ⟨rfl,rfl⟩ := equal_H he
    exact ⟨rfl,rfl⟩
  · exact (different (fun h => h1 (by rw [h]; rfl)) b c t he).elim
  · exact (different (fun h => h2 (by rw [h]; rfl)) c b s he.symm).elim
  · obtain ⟨rfl,rfl⟩ := equal_D he
    exact ⟨rfl,rfl⟩



theorem keep_mem (hn : 2 ≤ n) : keepWord ∈ allWords n :=
  all_mem.mpr ⟨hn,Or.inl rfl,by simp [keepWord,Sparse,Free]⟩

theorem omit_mem (hn : 2 ≤ n) : omitWord ∈ allWords n :=
  all_mem.mpr ⟨hn,Or.inr rfl,by simp [omitWord,Sparse,Free]⟩

def showPair (w : Bool × Bits) := draw w.1 w.2
def pairs (words : Finset Bits) := (univ : Finset Bool) ×ˢ words.erase omitWord
def gallery (n : ℕ) := (walks n).image view
def shapes (n k : ℕ) := (gallery n).filter (fun l => l.length = k)
def num (n k : ℕ) := (shapes n k).card

theorem pair_mem {w : Bool × Bits} {words : Finset Bits} :
    w ∈ pairs words ↔ w.2 ≠ omitWord ∧ w.2 ∈ words := by simp [pairs]

theorem gallery_eq (hn : 2 ≤ n) : gallery n = (pairs (allWords n)).image showPair := by
  ext a
  rw [gallery,mem_image,mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨r,b,s,hs,rfl⟩ := place_surj hn ((walks_mem hn).mp hp)
    rw [place_view hs]
    by_cases he : s = omitWord
    · subst s
      exact ⟨(!(if r then !b else b),keepWord),pair_mem.mpr ⟨by simp [keepWord,omitWord],keep_mem hn⟩,
        (short_turn _).symm⟩
    · exact ⟨(if r then !b else b,s),pair_mem.mpr ⟨he,hs⟩,rfl⟩
  · rintro ⟨⟨b,s⟩,hp,rfl⟩
    have hs : s ∈ allWords n := (pair_mem.mp hp).2
    exact ⟨place n false b s,(walks_mem hn).mpr (place_complete hs _ _),rfl⟩

theorem drawn_len (hs : s ∈ allWords n) (b : Bool) :
    (draw b s).length = s.length + s.count true := by
  rw [draw,view_len (three (n := n) (by have := jam_size (all_mem.mp hs).2.1
                                        have := (all_mem.mp hs).1
                                        omega) (coded (as_code hs) b).1),run_length]

theorem code_all (hs : s ∈ codes n k) : s ∈ allWords n :=
  all_mem.mpr ⟨(code_mem.mp hs).1,(code_mem.mp hs).2.2.1,(code_mem.mp hs).2.1⟩

theorem shape_eq (hn : 2 ≤ n) (k : ℕ) :
    shapes n k = (pairs (codes n k)).image showPair := by
  rw [shapes,gallery_eq hn,filter_image]
  congr 1
  ext ⟨b,s⟩
  rw [mem_filter,pair_mem,pair_mem]
  change ((s ≠ omitWord ∧ s ∈ allWords n) ∧ (draw b s).length = k) ↔
    s ≠ omitWord ∧ s ∈ codes n k
  constructor
  · rintro ⟨⟨h,hs⟩,hl⟩
    obtain ⟨hv,hj,hp⟩ := all_mem.mp hs
    exact ⟨h,code_mem.mpr ⟨hv,hp,hj,(drawn_len hs b).symm.trans hl⟩⟩
  · rintro ⟨h,hs⟩
    exact ⟨⟨h,code_all hs⟩,(drawn_len (code_all hs) b).trans (code_mem.mp hs).2.2.2⟩

theorem pictures_card {w : Finset Bits} (h : w ⊆ allWords n) :
    ((pairs w).image showPair).card = 2*(w.erase omitWord).card := by
  rw [card_image_of_injOn]
  · simp [pairs]
  · rintro ⟨b,s⟩ hs ⟨c,t⟩ ht he
    obtain ⟨h1,h2⟩ := pair_mem.mp hs
    obtain ⟨h3,h4⟩ := pair_mem.mp ht
    exact Prod.ext (unique (h h2) (h h4) h1 h3 he).1 (unique (h h2) (h h4) h1 h3 he).2

theorem num_card (hn : 2 ≤ n) (k : ℕ) :
    num n k = 2*((codes n k).erase omitWord).card := by
  rw [num,shape_eq hn,pictures_card (n := n) (fun _ hs => code_all hs)]

theorem gallery_size (hn : 2 ≤ n) : (gallery n).card + 8 = 2*Nat.fib (n+3) := by
  rw [gallery_eq hn,pictures_card (n := n) (by exact fun _ h => h),card_erase_of_mem (omit_mem hn)]
  have := all_count (show 1 ≤ n by omega)
  have := card_pos.mpr (show (allWords n).Nonempty from ⟨_,omit_mem hn⟩)
  omega


/-- There are exactly two directed corner shapes. -/
theorem length_three (hn : 2 ≤ n) : num n 3 = 2 := by
  have hs := twice_codes hn (show 3 ≤ 3 by omega)
  have ht := (A213274 hn le_rfl).1.mpr (show 3-1 ≤ n by omega)
  have hh : A097333 (3-2) = 2 := by norm_num [A097333,sum_range_succ]
  rw [hh] at ht
  have he : omitWord ∈ codes n 3 := as_code (omit_mem hn)
  rw [num_card hn,card_erase_of_mem he]
  omega

theorem longer (hn : 2 ≤ n) (hk : 4 ≤ k) : num n k = entry n k := by
  have hu : omitWord ∉ codes n k := by
    intro he
    have : 3 = k := (code_mem.mp he).2.2.2
    omega
  rw [num_card hn,erase_eq_of_notMem hu,twice_codes hn (by omega)]

theorem lengths (hn : 2 ≤ n) (k : ℕ) :
    0 < num n k ↔ 3 ≤ k ∧ k ≤ n + (n+1)/2 := by
  by_cases hk : 4 ≤ k
  · rw [longer hn hk,(A213274 hn (by omega)).2]
    omega
  by_cases he : k = 3
  · rw [he,length_three hn]
    omega
  · have hz : codes n k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s hs
      have hh := (coded hs false)
      have := three hn hh.1
      omega
    simp [num_card hn,hz,show ¬3 ≤ k by omega]

theorem greatest (hn : 2 ≤ n) : IsGreatest {j | 0 < num n j} (n + (n+1)/2) :=
  ⟨(lengths hn _).mpr ⟨by omega,le_rfl⟩,fun _ h => ((lengths hn _).mp h).2⟩

theorem A213431 (hn : 2 ≤ n) (hk : 4 ≤ k) :
    num n k = 2*(∑ j ∈ range (k-2+1), (k-2-j).choose (j/2)) ↔ k-1 ≤ n := by
  rw [longer hn hk]
  exact (A213274 hn (by omega)).1

theorem A213249_two (hn : 3 ≤ n) :
    (gallery n).card = (gallery (n-1)).card + 2*Nat.fib (n+1) := by
  have h := gallery_size (show 2 ≤ n by omega)
  have g := gallery_size (show 2 ≤ n-1 by omega)
  rw [show n-1+3 = n+2 by omega] at g
  rw [Nat.fib_add_two (n := n+1),show n+1+1 = n+2 by rfl] at h
  omega

#print axioms frame_unit
#print axioms frame_inverse
#print axioms view_turn
#print axioms different
#print axioms short_turn
#print axioms unique
#print axioms gallery_eq
#print axioms length_three
#print axioms longer
#print axioms greatest
#print axioms A213431
#print axioms gallery_size
#print axioms A213249_two

end
end LadderShapes
end
