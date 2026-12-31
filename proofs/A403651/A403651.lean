/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Greedy avoidance of the form -2a + 2b + 2c on consecutive terms.
  Hoang Xuan Thanh, OEIS A403651. Lean 4.37.1 with Std only.

  "Consecutive" is expressed in the order on the set of selected numbers.
  This file first constructs the greedy set, proves its lexicographic
  minimality and then counts initial segments by a doubling argument.
-/
import Std

namespace Greedy
open Classical
noncomputable section

abbrev Seq := Nat → Prop
variable {S T : Seq} {a b c i j k n x y : Nat}

def Next (S : Seq) (a b : Nat) : Prop :=
  S a ∧ S b ∧ a < b ∧ ∀ z, a < z → z < b → ¬ S z

def Blocked (S : Seq) (x : Nat) : Prop :=
  ∃ a b c, Next S a b ∧ Next S b c ∧ x = 2*(c+(b-a))

def Admissible (S : Seq) : Prop := ∀ x, S x → 0 < x ∧ ¬ Blocked S x

def Rule (S : Seq) : Prop := ∀ x, S x ↔ 0 < x ∧ ¬ Blocked S x

def Agree (S T : Seq) (x : Nat) : Prop := ∀ z, z < x → (S z ↔ T z)

theorem Next.change (h : Next S a b) (e : Agree S T x) (hb : b < x) : Next T a b := by
  rcases h with ⟨ha,hb',lt,none⟩
  exact ⟨(e a (by omega)).mp ha,(e b hb).mp hb',lt,
    fun z az zb hz => none z az zb ((e z (by omega)).mpr hz)⟩

theorem Blocked.change (h : Blocked S x) (e : Agree S T x) : Blocked T x := by
  obtain ⟨a,b,c,h₁,h₂,eq⟩ := h
  have bc := h₂.2.2.1
  exact ⟨a,b,c,h₁.change e (by omega),h₂.change e (by omega),eq⟩

/-- Every forbidden value is strictly later than its three witnesses. -/
def selected (x : Nat) : Prop :=
  0 < x ∧ ¬ Blocked (fun z => if _h : z < x then selected z else False) x
termination_by x

theorem selected_rule : Rule selected := by
  intro x
  let T : Seq := fun z => if z < x then selected z else False
  have eq : Agree T selected x := fun z hz => by simp [T,hz]
  have eq' : Agree selected T x := fun z hz => (eq z hz).symm
  have iff : Blocked T x ↔ Blocked selected x :=
    ⟨fun h => h.change eq, fun h => h.change eq'⟩
  conv => lhs; rw [selected]
  exact and_congr_right fun _ => not_congr iff

theorem Rule.valid (h : Rule S) : Admissible S := fun z => (h z).mp

/-- At the first difference the greedy set contains the smaller number.
This is lexicographic minimality for strictly increasing enumerations. -/
theorem Rule.earliest (h : Rule S) (g : Admissible T) (e : Agree S T x) (hx : T x) : S x := by
  have t := g x hx
  exact (h x).mpr ⟨t.1, fun b => t.2 (b.change e)⟩

theorem Rule.unique (h : Rule S) (g : Rule T) : S = T := by
  funext x
  apply propext
  induction x using Nat.strongRecOn with
  | ind x ih =>
    exact ⟨g.earliest h.valid (fun y hy => (ih y hy).symm),h.earliest g.valid ih⟩

theorem Rule.odd (h : Rule S) (z : Nat) : S (2*z+1) := by
  apply (h _).mpr
  refine ⟨by omega,?_⟩
  rintro ⟨a,b,c,_,_,eq⟩
  omega

theorem Rule.start (h : Rule S) (lo : 0 < x) (hi : x < 8) : S x := by
  apply (h _).mpr
  refine ⟨lo,?_⟩
  rintro ⟨a,b,c,⟨ha,_,ab,_⟩,⟨_,_,bc,_⟩,eq⟩
  have pa := (h.valid a ha).1
  omega

theorem Rule.gap (h : Rule S) (p : Next S a b) : b ≤ a+2 := by
  by_cases e : b ≤ a+2
  · exact e
  have near := h.odd ((a+1)/2)
  exact False.elim (p.2.2.2 (2*((a+1)/2)+1) (by omega) (by omega) near)

theorem following (l : S a) (r : S b) (eq : b = a+1) : Next S a b :=
  ⟨l,r,by omega,fun z az zb => by omega⟩

theorem skipping (l : S a) (r : S b) (eq : b = a+2) (hn : ¬ S (a+1)) : Next S a b := by
  refine ⟨l,r,by omega,?_⟩
  intro z az zb
  rw [show z = a+1 by omega]
  exact hn

/- Local information in the even subsequence.
   E i says 2i is selected. Y, B, W mark endings of 11, 00 and 001. -/
def E (S : Seq) (i : Nat) : Prop := S (2*i)
def Y (S : Seq) (i : Nat) : Prop := E S (i-1) ∧ E S i
def B (S : Seq) (i : Nat) : Prop := ¬ E S (i-1) ∧ ¬ E S i
def W (S : Seq) (i : Nat) : Prop := B S (i-1) ∧ E S i

theorem Rule.odd_at (h : Rule S) (hx : x % 2 = 1) : S x := by
  have o := h.odd (x/2)
  rwa [show 2*(x/2)+1 = x by omega] at o

theorem Rule.small_E (h : Rule S) (lo : 1 ≤ i) (hi : i ≤ 3) : E S i :=
  h.start (by omega) (by omega)

/-- The two possible preceding gaps lead to a single obstruction. -/
theorem Rule.even (h : Rule S) (hi : 2 ≤ i) : E S (2*i) ↔ B S (i-1) := by
  have o : S (2*i-1) := h.odd_at (by omega)
  have p : S (2*i-3) := h.odd_at (by omega)
  simp only [B,E]
  rw [h (2*(2*i))]
  constructor
  · rintro ⟨_,allow⟩
    have h₁ : ¬ S (2*(i-1)) := by
      intro mid
      exact allow ⟨_,_,_,following p mid (by omega),following mid o (by omega),by omega⟩
    refine ⟨?_,h₁⟩
    intro left
    exact allow ⟨_,_,_,following left p (by omega),
      skipping p o (by omega) (by rwa [show 2*i-3+1=2*(i-1) by omega]),by omega⟩
  · rintro ⟨left,mid⟩
    refine ⟨by omega,?_⟩
    rintro ⟨a,b,c,ab,bc,eq⟩
    have dab := h.gap ab
    have dbc := h.gap bc
    obtain ⟨ha,hb,lt,_⟩ := ab
    obtain ⟨_,hc,lt',_⟩ := bc
    by_cases u : c = 2*(i-1)
    · exact mid (u ▸ hc)
    by_cases v : b = 2*(i-1)
    · exact mid (v ▸ hb)
    exact left ((show a = 2*(i-1-1) by omega) ▸ ha)

theorem Rule.initial_gap (h : Rule S) (lo : 4 ≤ i) (hi : i ≤ 8) : ¬ E S i := by
  intro w
  have a := h.start (x := i-3) (by omega) (by omega)
  have b := h.start (x := i-2) (by omega) (by omega)
  have c := h.start (x := i-1) (by omega) (by omega)
  apply (h.valid _ w).2
  exact ⟨_,_,_,following a b (by omega),following b c (by omega),by omega⟩

/-- A block 11 removes both entries. Otherwise one and only one survives. -/
theorem Rule.odd_index (h : Rule S) (hi : 3 ≤ i) :
    E S (2*i+1) ↔ ¬ Y S i ∧ ¬ B S (i-1) := by
  have o : S (2*i-1) := h.odd_at (by omega)
  have p : S (2*i-3) := h.odd_at (by omega)
  have q : S (2*i-5) := h.odd_at (by omega)
  simp only [Y,B,E]
  rw [h (2*(2*i+1))]
  constructor
  · rintro ⟨_,allow⟩
    constructor
    · rintro ⟨left,right⟩
      exact allow ⟨_,_,_,following left o (by omega),following o right (by omega),by omega⟩
    · rintro ⟨left,right⟩
      exact allow ⟨_,_,_,skipping q p (by omega) (by rwa [show 2*i-5+1=2*(i-1-1) by omega]),
        skipping p o (by omega) (by rwa [show 2*i-3+1=2*(i-1) by omega]),by omega⟩
  · rintro ⟨pair,zeros⟩
    refine ⟨by omega,?_⟩
    rintro ⟨a,b,c,ab,bc,eq⟩
    have dab := h.gap ab
    have dbc := h.gap bc
    obtain ⟨ha,_,lt,no₁⟩ := ab
    obtain ⟨_,hc,lt',no₂⟩ := bc
    by_cases gap : b = a+1
    · have prev : b = 2*i-1 := by
        apply Classical.byContradiction
        intro miss
        exact no₂ (2*i-1) (by omega) (by omega) o
      exact pair ⟨(show a = 2*(i-1) by omega) ▸ ha,(show c = 2*i by omega) ▸ hc⟩
    · have prev : b = 2*i-3 := by
        apply Classical.byContradiction
        intro miss
        exact no₁ (2*i-3) (by omega) (by omega) p
      exact zeros ⟨no₁ _ (by omega) (by omega),no₂ _ (by omega) (by omega)⟩

/- Propagation of words under doubling. -/
theorem Rule.not_Yodd (h : Rule S) (hi : 3 ≤ i) : ¬ Y S (2*i+1) := by
  rintro ⟨l,r⟩
  exact ((h.odd_index hi).mp r).2 ((h.even (by omega : 2 ≤ i)).mp l)

theorem Rule.Yeven (h : Rule S) (hi : 3 ≤ i) :
    Y S (2*i+2) ↔ E S (i-2) ∧ B S i := by
  have eq : E S (2*i+2) ↔ B S i := by
    rw [show 2*i+2 = 2*(i+1) by omega,h.even (by omega)]
    rfl
  change E S (2*i+1) ∧ E S (2*i+2) ↔ _
  rw [eq,h.odd_index hi]
  simp only [B,Y,Nat.sub_sub]
  grind

/-- Every 11 after the initial run is preceded by 10. -/
theorem Rule.before_Y (h : Rule S) (hi : 3 ≤ i) (w : Y S (i+1)) :
    ¬ E S (i-1) ∧ E S (i-2) := by
  have big : 7 ≤ i := by
    apply Classical.byContradiction
    intro sm
    exact h.initial_gap (by omega : 4 ≤ i+1) (by omega) w.2
  let k := i/2
  have hk : 3 ≤ k := by unfold k; omega
  have eq : i = 2*k+1 := by
    have ne : i ≠ 2*k := by
      intro he
      rw [he] at w
      exact h.not_Yodd hk w
    unfold k at *
    omega
  rw [eq] at w ⊢
  obtain ⟨l,r,_⟩ := (h.Yeven hk).mp w
  have hk' : 3 ≤ k-1 := by
    have true₂ := h.small_E (i := 2) (by omega) (by omega)
    have ne : k-1 ≠ 2 := fun e => r (e.symm ▸ true₂)
    omega
  constructor
  · exact fun t => ((h.even (i := k) (by omega)).mp t).1 l
  · rw [show 2*k+1-2 = 2*(k-1)+1 by omega,h.odd_index hk']
    exact ⟨fun z => r z.2,fun z => z.2 l⟩

theorem Rule.not_Weven (h : Rule S) (hi : 4 ≤ i) : ¬ W S (2*i) := by
  rintro ⟨⟨left,mid⟩,right⟩
  have block := (h.even (by omega : 2 ≤ i)).mp right
  apply mid
  rw [show 2*i-1 = 2*(i-1)+1 by omega,h.odd_index (by omega)]
  refine ⟨fun y => block.2 y.2,?_⟩
  intro b
  apply left
  rw [show 2*i-1-1 = 2*(i-1) by omega,h.even (by omega)]
  exact b

theorem Rule.Wodd (h : Rule S) (hi : 3 ≤ i) :
    W S (2*i+3) ↔ Y S i ∨ W S i := by
  have prevent : Y S (i+1) → E S (2*i+1) := by
    intro w
    have a := h.before_Y hi w
    exact (h.odd_index hi).mpr ⟨fun y => a.1 y.1, fun b => b.1 a.2⟩
  have eq : E S (2*i+2) ↔ B S i := by
    rw [show 2*i+2 = 2*(i+1) by omega,h.even (by omega)]
    rfl
  have eq' : E S (2*i+3) ↔ ¬ Y S (i+1) ∧ ¬ B S i := by
    rw [show 2*i+3 = 2*(i+1)+1 by omega,h.odd_index (by omega)]
    rfl
  change (¬ E S (2*i+1) ∧ ¬ E S (2*i+2)) ∧ E S (2*i+3) ↔ _
  rw [eq,eq']
  have d := h.odd_index hi
  simp only [Y,W,B] at *
  grind


/- Prefix counters. These are specified by addition of indicators. -/
def hit (P : Prop) := if P then 1 else 0
theorem yes {P : Prop} (h : P) : hit P = 1 := by simp [hit,h]
theorem no {P : Prop} (h : ¬ P) : hit P = 0 := by simp [hit,h]
theorem hit_le (P : Prop) : hit P ≤ 1 := by unfold hit; split <;> omega
theorem complement (P : Prop) : hit P + hit (¬ P) = 1 := by
  by_cases h : P
  · rw [yes h,no (not_not.mpr h)]
  · rw [no h,yes h]

theorem disjoint {P Q : Prop} (sep : P → ¬ Q) : hit (P ∨ Q) = hit P + hit Q := by
  by_cases h : P
  · rw [yes (Or.inl h : P ∨ Q),yes h,no (sep h)]
  simp only [h,false_or,no (not_false : ¬ False),Nat.zero_add]

/-- Number of selected nonnegative integers strictly below n. -/
def total (S : Seq) : Nat → Nat
  | 0 => 0
  | n+1 => total S n + hit (S n)

theorem total_step (S : Seq) (n : Nat) : total S (n+1) = total S n + hit (S n) := rfl

theorem total_mono (S : Seq) (le : i ≤ j) : total S i ≤ total S j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total_step]; omega

theorem quiet (S : Seq) (le : i ≤ j) (h : ∀ k, i ≤ k → k < j → ¬ S k) :
    total S j = total S i := by
  induction le with
  | refl => rfl
  | @step k hk ih =>
    rw [total_step,no (h k hk (by omega)),Nat.add_zero]
    exact ih (fun t a b => h t a (by omega))

/-- The first two even indices lie outside the doubling recurrence. -/
def tailCount (S : Seq) (n : Nat) := total S n - total S 3

theorem tail_step (S : Seq) (hn : 3 ≤ n) :
    tailCount S (n+1) = tailCount S n + hit (S n) := by
  unfold tailCount
  rw [total_step]
  have := total_mono S hn
  omega

theorem tail_mono (S : Seq) (le : i ≤ j) : tailCount S i ≤ tailCount S j :=
  Nat.sub_le_sub_right (total_mono S le) _

theorem tail_base (S : Seq) : tailCount S 3 = 0 := Nat.sub_self _

theorem Rule.no_zero (h : Rule S) : ¬ S 0 := fun v => Nat.lt_irrefl _ (h.valid 0 v).1

theorem Rule.E_base (h : Rule S) : total (E S) 6 = 3 := by
  rw [quiet _ (i := 4) (by omega) (fun _ l u => h.initial_gap l (by omega))]
  have z : ¬ E S 0 := h.no_zero
  have s : E S 1 := h.small_E (by omega) (by omega)
  have t : E S 2 := h.small_E (by omega) (by omega)
  have u : E S 3 := h.small_E (by omega) (by omega)
  simp only [total, no z, yes s, yes t, yes u]

theorem Rule.Y_base (h : Rule S) (lo : 4 ≤ n) (hi : n ≤ 9) : tailCount (Y S) n = 1 := by
  have steady := quiet (Y S) lo (fun k l u y => h.initial_gap l (by omega) y.2)
  have y : Y S 3 := ⟨h.small_E (by omega) (by omega),h.small_E (by omega) (by omega)⟩
  unfold tailCount
  rw [steady,total_step _ 3,yes y]
  omega

theorem Rule.W_base (h : Rule S) (lo : 3 ≤ n) (hi : n ≤ 9) : tailCount (W S) n = 0 := by
  have free : ∀ k, 3 ≤ k → k < n → ¬ W S k := by
    intro k l u w
    by_cases e : k = 3
    · exact w.1.2 (h.small_E (by omega) (by omega))
    exact h.initial_gap (by omega : 4 ≤ k) (by omega) w.2
  unfold tailCount
  rw [quiet _ lo free,Nat.sub_self]

theorem Rule.row_E (h : Rule S) (hi : 3 ≤ i) :
    hit (E S (2*i)) + hit (E S (2*i+1)) + hit (Y S i) = 1 := by
  rw [h.even (by omega),h.odd_index hi]
  by_cases hb : B S (i-1)
  · have q : ¬ Y S i := fun y => hb.2 y.1
    rw [yes hb,no (show ¬ (¬ Y S i ∧ ¬ B S (i-1)) from fun w => w.2 hb),no q]
  · rw [no hb,Nat.zero_add,and_iff_left (show ¬ B S (i-1) from hb)]
    rw [Nat.add_comm,complement]

theorem Rule.row_Y (h : Rule S) (hi : 3 ≤ i) :
    hit (Y S (2*i+2)) + hit (B S (i-1)) = hit (W S i) + hit (B S i) := by
  rw [h.Yeven hi]
  have eq₁ : B S i ↔ (E S (i-2) ∧ B S i) ∨ (B S (i-1) ∧ B S i) := by
    simp only [B,Nat.sub_sub]
    grind
  have eq₂ : B S (i-1) ↔ W S i ∨ (B S (i-1) ∧ B S i) := by
    simp only [W,B]
    grind
  have r := congrArg hit (propext eq₁)
  have s := congrArg hit (propext eq₂)
  rw [disjoint (fun t z => z.1.1 t.1)] at r
  rw [disjoint (fun t z => z.2.2 t.2)] at s
  omega

theorem Rule.row_W (h : Rule S) (hi : 3 ≤ i) :
    hit (W S (2*i+3)) = hit (Y S i) + hit (W S i) := by
  rw [h.Wodd hi,disjoint (fun y w => w.1.2 y.1)]


/- Three summations. The B terms telescope because runs of zeros
   have a beginning and an end. -/
theorem Rule.total_double (h : Rule S) (n : Nat) :
    total S (2*n) = n + total (E S) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,total_step,total_step S (2*n),
        yes (h.odd n),total_step (E S),ih]
    unfold E
    omega

theorem Rule.E_double (h : Rule S) (hn : 3 ≤ n) :
    total (E S) (2*n) + tailCount (Y S) n = n := by
  induction hn with
  | refl => rw [tail_base,h.E_base]
  | @step n lo ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,total_step,total_step (E S) (2*n),tail_step _ lo]
    have t := h.row_E lo
    omega

theorem Rule.Y_double (h : Rule S) (hn : 4 ≤ n) :
    tailCount (Y S) (2*n) = 1 + tailCount (W S) (n-1) + hit (B S (n-2)) := by
  induction hn with
  | refl =>
    have ne : ¬ B S 2 := fun b => b.2 (h.small_E (by omega) (by omega))
    rw [h.Y_base (by omega) (by omega),h.W_base (by omega) (by omega),no ne]
  | @step n lo ih =>
    have low : 4 ≤ n := lo
    have t := h.row_Y (show 3 ≤ n-1 by omega)
    rw [show 2*(n-1)+2 = 2*n by omega,show n-1-1=n-2 by omega] at t
    rw [show 2*(n+1) = 2*n+1+1 by omega,tail_step _ (by omega),tail_step _ (by omega : 3 ≤ 2*n),
        no (h.not_Yodd (by omega : 3 ≤ n)),show n+1-1=n-1+1 by omega,
        tail_step (W S) (by omega),show n+1-2=n-1 by omega]
    omega

theorem Rule.W_double (h : Rule S) (hn : 5 ≤ n) :
    tailCount (W S) (2*n-1) = tailCount (Y S) (n-2) + tailCount (W S) (n-2) := by
  induction hn with
  | refl => rw [h.W_base (by omega) (by omega),tail_base,tail_base]
  | @step n lo ih =>
    have low : 5 ≤ n := lo
    have t := h.row_W (show 3 ≤ n-2 by omega)
    rw [show 2*(n-2)+3 = 2*n-1 by omega] at t
    rw [show 2*(n+1)-1=2*n+1 by omega,tail_step _ (by omega : 3 ≤ 2*n),
        no (h.not_Weven (by omega : 4 ≤ n)),show 2*n=2*n-1+1 by omega,
        tail_step _ (by omega : 3 ≤ 2*n-1),show n+1-2=n-2+1 by omega,
        tail_step (Y S) (by omega),tail_step (W S) (by omega : 3 ≤ n-2)]
    omega

theorem Rule.count_four (h : Rule S) (hn : 3 ≤ n) :
    total S (4*n) + tailCount (Y S) n = 3*n := by
  rw [show 4*n = 2*(2*n) by omega,h.total_double]
  have t := h.E_double hn
  omega

/-- An endpoint marking a 10 stays marked under doubling. -/
def Mark (S : Seq) (n : Nat) := E S (n-3) ∧ ¬ E S (n-2)

theorem Rule.mark_double (h : Rule S) (hn : 6 ≤ n) (m : Mark S n) : Mark S (2*n) := by
  constructor
  · rw [show 2*n-3=2*(n-2)+1 by omega,h.odd_index (by omega)]
    exact ⟨fun q => m.2 q.2,fun b => b.2 m.1⟩
  · rw [show 2*n-2=2*(n-1) by omega,h.even (by omega)]
    exact fun b => b.1 m.1

theorem Rule.at_mark (h : Rule S) (hn : 6 ≤ n) (m : Mark S n) :
    tailCount (Y S) (2*n) = 1 + tailCount (W S) (n-1) ∧
    tailCount (W S) (2*n-1) = tailCount (Y S) n + tailCount (W S) (n-1) := by
  have b : ¬ B S (n-2) := fun a => a.1 m.1
  have y : ¬ Y S (n-2) := fun a => m.2 a.2
  have z : ¬ Y S (n-1) := fun a => m.2 a.1
  have w : ¬ W S (n-2) := fun a => m.2 a.2
  constructor
  · rw [h.Y_double (by omega),no b,Nat.add_zero]
  · have y' := tail_step (Y S) (show 3 ≤ n-2 by omega)
    have z' := tail_step (Y S) (show 3 ≤ n-1 by omega)
    have w' := tail_step (W S) (show 3 ≤ n-2 by omega)
    rw [no y,show n-2+1=n-1 by omega] at y'
    rw [no z,show n-1+1=n by omega] at z'
    rw [no w,show n-2+1=n-1 by omega] at w'
    rw [h.W_double (by omega)]
    omega

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | m+2 => fib m + fib (m+1)

def scale (m : Nat) := 3*2^m
theorem scale_succ (m : Nat) : scale (m+1) = 2*scale m := by
  unfold scale
  rw [Nat.pow_succ]
  omega

theorem scale_ge (m : Nat) : 3 ≤ scale m := by
  have h := Nat.pow_pos (n := m) (by omega : 0 < (2:Nat))
  unfold scale
  omega

theorem Rule.pair_counts (h : Rule S) (m : Nat) :
    Mark S (scale (m+1)) ∧
    tailCount (Y S) (scale (m+1)) = fib (m+1) ∧
    tailCount (W S) (scale (m+1)-1) + 1 = fib (m+2) := by
  induction m with
  | zero =>
    change Mark S 6 ∧ tailCount (Y S) 6 = 1 ∧ tailCount (W S) 5 + 1 = 1
    exact ⟨⟨h.small_E (by omega) (by omega),h.initial_gap (by omega) (by omega)⟩,h.Y_base (by omega) (by omega),
      by rw [h.W_base (by omega) (by omega)]⟩
  | succ m ih =>
    have lo : 6 ≤ scale (m+1) := by rw [scale_succ]; have := scale_ge m; omega
    obtain ⟨mark,y,w⟩ := ih
    obtain ⟨f,g⟩ := h.at_mark lo mark
    rw [scale_succ (m+1)]
    refine ⟨h.mark_double lo mark,?_,?_⟩
    · rw [f,Nat.add_comm, w]
    · rw [g,y,Nat.add_assoc,w]
      rfl

theorem Rule.Y_exact (h : Rule S) (m : Nat) : tailCount (Y S) (scale m) = fib m := by
  cases m with
  | zero => exact tail_base _
  | succ m => exact (h.pair_counts m).2.1

theorem Rule.exact_count (h : Rule S) (m : Nat) :
    total S (12*2^m) + fib m = 9*2^m := by
  have eq := h.count_four (scale_ge m)
  rw [h.Y_exact m] at eq
  unfold scale at eq
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at eq
  exact eq


/- Uniform two-sided bounds. Between multiples of four the count
   can grow by at most one per integer. -/
theorem total_lipschitz (S : Seq) (le : i ≤ j) : total S j + i ≤ total S i + j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    rw [total_step S n]
    have := hit_le (S n)
    omega

theorem Rule.band (h : Rule S) (m : Nat) (lo : 12*2^m ≤ x) (hi : x ≤ 12*2^(m+1)) :
    4*total S x + 4*fib m ≤ 3*x+3 ∧
    3*x ≤ 4*total S x + 4*fib (m+1) + 3 := by
  let l := x/4
  let r := (x+3)/4
  have left : scale m ≤ l := by unfold scale l; omega
  have right : r ≤ scale (m+1) := by unfold scale r; omega
  have small := tail_mono (Y S) left
  have big := tail_mono (Y S) right
  rw [h.Y_exact] at small big
  have a := scale_ge m
  have b : l ≤ r := by unfold l r; omega
  have lower := h.count_four (show 3 ≤ l by omega)
  have upper := h.count_four (show 3 ≤ r by omega)
  have l₀ : 4*l ≤ x := by unfold l; omega
  have r₀ : x ≤ 4*r := by unfold r; omega
  have l₁ : x ≤ 4*l+3 := by unfold l; omega
  have r₁ : 4*r ≤ x+3 := by unfold r; omega
  have c := total_lipschitz S l₀
  have d := total_lipschitz S r₀
  omega

/-- The number of terms of A403651 at most x. -/
def A (x : Nat) := total selected (x+1)

theorem fibonacci_endpoint (m : Nat) :
    A (12*2^m-1) + fib m = 9*2^m := by
  have pos := Nat.pow_pos (n := m) (by omega : 0 < (2:Nat))
  unfold A
  rw [show 12*2^m-1+1 = 12*2^m by omega]
  exact selected_rule.exact_count m

theorem fibonacci_band (m x : Nat) (lo : 12*2^m ≤ x+1) (hi : x+1 ≤ 12*2^(m+1)) :
    4*A x + 4*fib m ≤ 3*x + 6 ∧ 3*x ≤ 4*A x + 4*fib (m+1) := by
  have := selected_rule.band m lo hi
  unfold A
  omega


/- A growing interval of alternation. This bridges the OEIS cutoff
   to the distinct cutoff 100*2^j in the author's book. -/
def Regular (S : Seq) (a b : Nat) : Prop :=
  ∀ i, a ≤ i+3 → i < b → (E S i ↔ i%2 = 1)

theorem Rule.regular_double (h : Rule S) (ha : 6 ≤ a) (even : a%2 = 0) (f : Regular S a b) :
    Regular S (2*a) (2*b) := by
  intro i lo hi
  let k := i/2
  have h₀ : 3 ≤ k := by unfold k; omega
  have l : a ≤ k+2 := by unfold k; omega
  have r : k < b := by unfold k; omega
  have ne : ¬ B S (k-1) := by
    intro bad
    have right := bad.2
    rw [f (k-1) (by omega) (by omega)] at right
    exact bad.1 ((f (k-1-1) (by omega) (by omega)).mpr (by omega))
  have ny : ¬ Y S k := by
    unfold Y
    rw [f (k-1) (by omega) (by omega),f k (by omega) r]
    omega
  by_cases e : i%2 = 1
  · have form : i = 2*k+1 := by unfold k; omega
    exact iff_of_true (form.symm ▸ (h.odd_index h₀).mpr ⟨ny,ne⟩) e
  · have form : i = 2*k := by unfold k; omega
    exact iff_of_false (fun p => ne ((h.even (by omega : 2 ≤ k)).mp (form ▸ p))) e

theorem Rule.regular_base (h : Rule S) : Regular S 24 25 := by
  have e₃ : E S 3 := h.small_E (by omega) (by omega)
  have e₅ := h.initial_gap (i := 5) (by omega) (by omega)
  have e₁₁ : E S 11 := (h.odd_index (i := 5) (by omega)).mpr
    ⟨fun y => e₅ y.2,fun b => b.1 e₃⟩
  have m₁₂ : E S 9 ∧ ¬ E S 10 := (h.pair_counts 1).1
  have m₂₄ : E S 21 ∧ ¬ E S 22 := (h.pair_counts 2).1
  have e₂₃ : E S 23 := (h.odd_index (i := 11) (by omega)).mpr
    ⟨fun y => m₁₂.2 y.1,fun b => b.1 m₁₂.1⟩
  have e₂₄ : ¬ E S 24 := fun t => ((h.even (i := 12) (by omega)).mp t).2 e₁₁
  intro i lo hi
  grind

theorem Rule.regular_band (h : Rule S) (m : Nat) :
    Regular S (24*2^m) (25*2^m) := by
  induction m with
  | zero => exact h.regular_base
  | succ m ih =>
    have pos := Nat.pow_pos (n := m) (by omega : 0 < (2:Nat))
    rw [Nat.pow_succ,show 24*(2^m*2)=2*(24*2^m) by omega,show 25*(2^m*2)=2*(25*2^m) by omega]
    exact h.regular_double (by omega) (by omega) ih

/-- The whole interval between the two cutoffs has the same deficit. -/
theorem Rule.plateau (h : Rule S) (m : Nat) (lo : 24*2^m ≤ n) (hi : n ≤ 25*2^m) :
    total S (4*n) + fib (m+3) = 3*n := by
  have pos := Nat.pow_pos (n := m) (by omega : 0 < (2:Nat))
  have f := h.regular_band m
  have noPairs : ∀ k, 24*2^m ≤ k → k < n → ¬ Y S k := by
    intro k l r
    rw [Y,f (k-1) (by omega) (by omega),f k (by omega) (by omega)]
    omega
  have flat : tailCount (Y S) n = tailCount (Y S) (24*2^m) := by
    unfold tailCount
    rw [quiet (Y S) lo noPairs]
  have eq : scale (m+3) = 24*2^m := by
    unfold scale
    rw [Nat.pow_add]
    omega
  have count := h.count_four (show 3 ≤ n by omega)
  rw [flat,← eq,h.Y_exact] at count
  exact count

theorem book_endpoint (m : Nat) :
    A (100*2^m-1) + fib (m+3) = 75*2^m := by
  have pos := Nat.pow_pos (n := m) (by omega : 0 < (2:Nat))
  have t := selected_rule.plateau m (n := 25*2^m) (by omega) (by omega)
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at t
  unfold A
  rw [show 100*2^m-1+1 = 100*2^m by omega]
  exact t


/- Connecting the set formulation to the sequence in the question.
   The Lean sequence uses index 0 for the first term. -/
def Increasing (f : Nat → Nat) := ∀ i j, i < j → f i < f j
def Legal (f : Nat → Nat) :=
  f 0 = 1 ∧ f 1 = 2 ∧ Increasing f ∧
  ∀ k j, f j ≠ 2 * (f (k+2) + (f (k+1) - f k))

def Enumerates (S : Seq) (f : Nat → Nat) :=
  ∀ i, S (f i) ∧ total S (f i) = i

theorem find_term (gt : i < total S n) : ∃ x, S x ∧ total S x = i := by
  induction n with
  | zero => rw [total] at gt; omega
  | succ n ih =>
    by_cases e : i < total S n
    · exact ih e
    rw [total_step] at gt
    have := hit_le (S n)
    have hn : S n := by
      apply Classical.byContradiction
      intro miss
      rw [no miss] at gt
      omega
    exact ⟨n,hn,by omega⟩

theorem exists_term (i : Nat) : ∃ x, selected x ∧ total selected x = i := by
  apply find_term (n := 2*(i+1))
  rw [selected_rule.total_double]
  omega

def sequence (i : Nat) := choose (exists_term i)
theorem enumerates : Enumerates selected sequence := fun i => choose_spec (exists_term i)

theorem rank_lt (p : S x) (e : x < y) : total S x < total S y := by
  have t := total_mono S (show x+1 ≤ y by omega)
  rw [total_step,yes p] at t
  omega

theorem index_iff (i x : Nat) : sequence i ≤ x ↔ i < A x := by
  obtain ⟨p,eq⟩ := enumerates i
  unfold A
  constructor
  · intro bound
    have t := rank_lt p (show sequence i < x+1 by omega)
    omega
  · intro bound
    apply Classical.byContradiction
    intro miss
    have := total_mono selected (show x+1 ≤ sequence i by omega)
    omega

theorem inverse (p : selected x) : sequence (total selected x) = x := by
  obtain ⟨q,eq⟩ := enumerates (total selected x)
  apply Nat.le_antisymm
  · exact (index_iff _ _).mpr (rank_lt p (by omega : x < x+1))
  · apply Classical.byContradiction
    intro miss
    have := rank_lt q (show sequence (total selected x) < x by omega)
    omega

theorem increasing : Increasing sequence := by
  intro i j e
  apply Classical.byContradiction
  intro miss
  have t := total_mono selected (show sequence j ≤ sequence i by omega)
  rw [(enumerates j).2,(enumerates i).2] at t
  omega

theorem next_term (i : Nat) : Next selected (sequence i) (sequence (i+1)) := by
  refine ⟨(enumerates i).1,(enumerates (i+1)).1,increasing _ _ (by omega),?_⟩
  intro z lo hi zIn
  have before := rank_lt (enumerates i).1 lo
  have after := rank_lt zIn hi
  rw [(enumerates i).2] at before
  rw [(enumerates (i+1)).2] at after
  omega

theorem legal : Legal sequence := by
  have p := selected_rule.odd 0
  have q := selected_rule.start (x := 2) (by omega) (by omega)
  have eq₁ : total selected 1 = 0 := by rw [total_step _ 0,no selected_rule.no_zero]; rfl
  have eq₂ : total selected 2 = 1 := by rw [total_step _ 1,yes p,eq₁]
  refine ⟨eq₁ ▸ inverse p,eq₂ ▸ inverse q,increasing,?_⟩
  intro k j e
  exact (selected_rule.valid _ (enumerates j).1).2
    ⟨_,_,_,next_term k,next_term (k+1),e⟩

def image (f : Nat → Nat) : Seq := fun x => ∃ i, f i = x

theorem index_next {f : Nat → Nat} (inc : Increasing f)
    (h : Next (image f) (f i) (f j)) : j = i+1 := by
  obtain ⟨_,_,lt,empty⟩ := h
  have lt' : i < j := by
    by_cases eq : i = j
    · rw [eq] at lt; omega
    apply Classical.byContradiction
    intro miss
    have := inc j i (by omega)
    omega
  by_cases e : j = i+1
  · exact e
  exact False.elim (empty (f (i+1)) (inc _ _ (by omega)) (inc _ _ (by omega)) ⟨_,rfl⟩)

theorem image_valid {f : Nat → Nat} (g : Legal f) : Admissible (image f) := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨first,_,inc,avoid⟩ := g
  constructor
  · by_cases e : i = 0
    · rw [e,first]; omega
    have := inc 0 i (by omega)
    omega
  · rintro ⟨a,b,c,ab,bc,eq⟩
    obtain ⟨j,rfl⟩ := ab.1
    obtain ⟨k,rfl⟩ := ab.2.1
    obtain ⟨l,rfl⟩ := bc.2.1
    have k' := index_next inc ab
    have l' := index_next inc bc
    rw [l',k'] at eq
    exact avoid j i eq

theorem lexicographic_minimum (f : Nat → Nat) (g : Legal f) (i : Nat)
    (earlier : ∀ j, j < i → sequence j = f j) : sequence i ≤ f i := by
  apply Classical.byContradiction
  intro miss
  have agree : Agree selected (image f) (f i) := by
    intro z less
    constructor
    · intro p
      have e := rank_lt p (show z < sequence i by omega)
      rw [(enumerates i).2] at e
      exact ⟨_,(earlier _ e).symm.trans (inverse p)⟩
    · rintro ⟨j,rfl⟩
      have e : j < i := by
        by_cases eq : j = i
        · rw [eq] at less; omega
        apply Classical.byContradiction
        intro wrong
        have := g.2.2.1 i j (by omega)
        omega
      rw [← earlier _ e]
      exact (enumerates j).1
  have term := selected_rule.earliest (image_valid g) agree ⟨i,rfl⟩
  have rank := rank_lt term (show f i < sequence i by omega)
  rw [(enumerates i).2] at rank
  have smaller := g.2.2.1 _ i rank
  rw [← earlier _ rank,inverse term] at smaller
  omega


#print axioms selected_rule
#print axioms legal
#print axioms lexicographic_minimum
#print axioms index_iff
#print axioms fibonacci_endpoint
#print axioms fibonacci_band
#print axioms Rule.plateau
#print axioms book_endpoint

end
end Greedy
