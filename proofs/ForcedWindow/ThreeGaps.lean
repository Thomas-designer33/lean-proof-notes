/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Sharp gaps for simultaneous avoidance of two positive binary forms.
  A spacing argument for two increasing lists of forbidden values, and
  a midpoint obstruction when the two coefficient sums are 2 and 4.
-/
module
public import MultiGaps

@[expose] public section
namespace Gaps
open Finset Form Family
noncomputable section
namespace Pair

structure Rule where
  u : ℕ
  v : ℕ
  left : 0 < u
  right : 0 < v

def Rule.total (f : Rule) := f.u + f.v
def Rule.eval (f : Rule) (a : Stream) (i : ℕ) := f.u*a i + f.v*a (i+1)

def Rule.form (f : Rule) : Form where
  r := 1
  t := (f.v:ℤ)
  w := fun _ => (f.u:ℤ)
  active := by have := f.right; omega
  expanding := by
    have := f.right
    have l := f.left
    simp
    omega

def duo (f g : Rule) : Family where
  size := 2
  f := fun i => if i.val = 0 then f.form else g.form

abbrev Good (f g : Rule) (a : Stream) := (duo f g).Run a

def InA (a : Stream) (x : ℕ) := ∃ i, 1 ≤ i ∧ a i = x
def Hit (f : Rule) (a : Stream) (x : ℕ) := ∃ i, 1 ≤ i ∧ f.eval a i = x
def By (f : Rule) (a : Stream) (n x : ℕ) := ∃ i, 1 ≤ i ∧ i+1 ≤ n ∧ f.eval a i = x
def MaxGap (a : Stream) (G : ℕ) :=
  (∀ n, 1 ≤ n → gap a n ≤ G) ∧ ∃ n, 1 ≤ n ∧ gap a n = G

variable {f g p : Rule} {a : Stream} {i j k n x y : ℕ}

theorem Rule.ge_two (p : Rule) : 2 ≤ p.total := Nat.add_le_add p.left p.right

theorem Rule.value (p : Rule) (a : Stream) (n x : ℕ) :
    p.form.value a n x = ((p.u*a n + p.v*x : ℕ):ℤ) := by
  simp [form,Form.value,add_comm]

theorem Rule.old (p : Rule) (a : Stream) (i : ℕ) :
    p.form.old a (i+1) = (p.eval a i:ℤ) := by
  rw [Form.old,Nat.add_sub_cancel,p.value,eval]

theorem Rule.ahead (p : Rule) (hx : 1 ≤ a n) (x : ℕ) : (x:ℤ) < p.form.value a n x := by
  rw [p.value]
  have := Nat.le_mul_of_pos_left x p.right
  have l := Nat.mul_pos p.left hx
  omega

theorem choose_rule (f g : Rule) (i : Fin (duo f g).size) :
    (duo f g).f i = f.form ∨ (duo f g).f i = g.form := by
  simp only [duo]
  split <;> simp

theorem belongs (p : Rule) (e : p = f ∨ p = g) :
    ∃ i, (duo f g).f i = p.form := by
  rcases e with rfl | rfl
  · exact ⟨⟨0,by change 0 < 2; omega⟩,rfl⟩
  · exact ⟨⟨1,by change 1 < 2; omega⟩,rfl⟩

theorem infinite (f g : Rule) : Good f g (duo f g).generate := by
  have safe (p : Rule) (a : Stream) (n : ℕ) (lo : ∀ i, i ≤ n → i ≤ a i) (nr : p.form.r ≤ n) :
      p.form.t ≠ 1 ∨ p.form.offset a n ≠ 0 := by
    right
    have pos : 0 < a n := le_trans nr (lo _ le_rfl)
    simp [Rule.form,offset]
    exact ⟨p.left.ne',pos.ne'⟩
  apply Family.infinite
  intro a n lo i
  rcases choose_rule f g i with e | e <;> rw [e] <;> exact safe _ a n lo

theorem first (h : Good f g a) : a 1 = 1 := by
  have low := h.index_le 1
  have high : a 1 ≤ 1 := by
    apply h.least 0 1 (by rw [h.zero]; omega)
    intro i act
    rcases choose_rule f g i with e | e <;> rw [e] at act <;> contradiction
  omega

theorem forbidden (h : Good f g a) (e : p = f ∨ p = g) (hit : Hit p a x) :
    ¬ InA a x := by
  obtain ⟨i,ii,eq⟩ := hit
  obtain ⟨b,hb⟩ := belongs p e
  rintro ⟨j,jj,mem⟩
  have accept (t : ℕ) (ht : 1 ≤ t) : p.form.Allowed a t (a (t+1)) := by
    rw [← hb]
    apply h.accepts
    rw [hb]
    exact ht
  have val : p.form.value a i (a (i+1)) = (a j:ℤ) := by
    rw [Rule.value,show p.u*a i + p.v*a (i+1) = x from eq,mem]
  by_cases past : j ≤ i
  · exact (accept i ii).2.2.2 _ jj past val
  by_cases same : j = i+1
  · exact (accept i ii).2.2.1 (by rwa [same] at val)
  apply (accept (j-1) (by omega)).2.1
  refine ⟨i+1,show 2 ≤ i+1 by omega,by omega,?_⟩
  rw [Rule.old,eq,Nat.sub_add_cancel jj,mem]

theorem by_iff (p : Rule) (a : Stream) (n x : ℕ) :
    By p a n x ↔ p.form.OldHit a n x := by
  constructor
  · rintro ⟨i,ii,le,eq⟩
    exact ⟨i+1,show 2 ≤ i+1 by omega,le,by rw [Rule.old,eq]⟩
  · rintro ⟨i,ii,le,eq⟩
    change 2 ≤ i at ii
    refine ⟨i-1,by omega,by omega,?_⟩
    have d := p.old a (i-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i),eq] at d
    exact_mod_cast d.symm

theorem skipped (h : Good f g a) (l : a n < x) (r : x < a (n+1)) :
    By f a n x ∨ By g a n x := by
  have nn : 1 ≤ n := by
    by_contra fail
    rw [show n = 0 by omega,Nat.zero_add,first h] at r
    omega
  have ok (p : Rule) (miss : ¬ By p a n x) : p.form.Allowed a n x := by
    have go := p.ahead (nn.trans (h.index_le n)) x
    refine ⟨l,fun old => miss ((by_iff _ _ _ _).mpr old),ne_of_gt go,?_⟩
    intro j _ le
    have := h.inc.monotone le
    omega
  by_contra fail
  apply not_le.mpr r
  apply h.least n x l
  intro i _
  rcases choose_rule f g i with e | e
  · rw [e]; exact ok f (fun hit => fail (.inl hit))
  · rw [e]; exact ok g (fun hit => fail (.inr hit))

theorem bracket (h : Good f g a) (pos : 1 ≤ x) :
    ∃ n, a n < x ∧ x ≤ a (n+1) := by
  have ex : ∃ i, x ≤ a i := ⟨x,h.index_le x⟩
  let i := Nat.find ex
  have ge : x ≤ a i := Nat.find_spec ex
  have nz : i ≠ 0 := by
    intro e
    rw [e,h.zero] at ge
    omega
  refine ⟨i-1,?_,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]⟩
  exact lt_of_not_ge (Nat.find_min ex (show i-1 < i by omega))

theorem By.hit (t : By p a n x) : Hit p a x := by
  obtain ⟨i,lo,_,eq⟩ := t
  exact ⟨i,lo,eq⟩

theorem holes (h : Good f g a) (pos : 1 ≤ x) :
    ¬ InA a x ↔ Hit f a x ∨ Hit g a x := by
  constructor
  · intro miss
    obtain ⟨n,l,r⟩ := bracket h pos
    have lt : x < a (n+1) := lt_of_le_of_ne r fun e => miss ⟨n+1,by omega,e.symm⟩
    exact (skipped h l lt).imp By.hit By.hit
  · rintro (e | e)
    · exact forbidden h (.inl rfl) e
    · exact forbidden h (.inr rfl) e

/-- Adjacent output values are separated by at least the coefficient sum. -/
theorem spacing (h : Good f g a) (p : Rule) (ij : i < j) :
    p.eval a i + p.total ≤ p.eval a j := by
  have l := Nat.mul_le_mul_left p.u (show a i+1 ≤ a j from h.inc ij)
  have r := Nat.mul_le_mul_left p.v (show a (i+1)+1 ≤ a (j+1) from h.inc (by omega))
  rw [Nat.mul_add,Nat.mul_one] at l r
  unfold Rule.total Rule.eval
  omega

theorem distance (h : Good f g a) (l : By p a n x) (r : By p a n y) (xy : x < y) :
    x+p.total ≤ y := by
  obtain ⟨i,_,_,e⟩ := l
  obtain ⟨j,_,_,e'⟩ := r
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact e ▸ e' ▸ spacing h p lt
  · subst j; omega
  · have := spacing h p gt; omega

/-- Three successive holes, when the second list has spacing at least
    three, force the first list to provide the two outer values. -/
theorem sandwich (h : Good f g a) (high : 3 ≤ g.total)
    (l : a n < x) (r : x+2 < a (n+1)) :
    By f a n x ∧ By g a n (x+1) ∧ By f a n (x+2) := by
  have left := skipped h l (by omega)
  have mid := skipped h (n := n) (x := x+1) (by omega) (by omega)
  have right := skipped h (n := n) (x := x+2) (by omega) r
  have low := f.ge_two
  have m : By g a n (x+1) := by
    apply mid.resolve_left
    intro m
    have l' := left.resolve_left (fun e => by have := distance h e m (by omega); omega)
    have r' := right.resolve_left (fun e => by have := distance h m e (by omega); omega)
    have := distance h l' r' (by omega)
    omega
  exact ⟨left.resolve_right (fun e => by have := distance h e m (by omega); omega),m,
    right.resolve_right (fun e => by have := distance h m e (by omega); omega)⟩

theorem two_large (h : Good f g a) (left : 3 ≤ f.total) (right : 3 ≤ g.total)
    (n : ℕ) : gap a n ≤ 3 := by
  by_contra big
  unfold gap at big
  obtain ⟨l,_,r⟩ := sandwich h right (n := n) (x := a n+1) (by omega) (by omega)
  have := distance h l r (by omega)
  omega

theorem sum_eval (two : f.total = 2) (a : Stream) (i : ℕ) :
    f.eval a i = a i + a (i+1) := by
  have p := f.left
  have q := f.right
  unfold Rule.total at two
  rw [Rule.eval,show f.u = 1 by omega,show f.v = 1 by omega,one_mul,one_mul]

/-- Two outputs of the sum rule at distance two force three consecutive
    input integers, symmetric about half the intervening value. -/
theorem consecutive (h : Good f g a) (two : f.total = 2)
    (l : By f a n x) (r : By f a n (x+2)) :
    ∃ i, 1 ≤ i ∧ a (i+1) = a i+1 ∧ a (i+2) = a i+2 ∧ x = 2*a i+1 := by
  obtain ⟨i,ii,_,ei⟩ := l
  obtain ⟨j,_,_,ej⟩ := r
  rw [sum_eval two] at ei ej
  have le : i < j := by
    by_contra fail
    have t := h.inc.monotone (show j ≤ i by omega)
    have u := h.inc.monotone (show j+1 ≤ i+1 by omega)
    omega
  have l₁ := h.inc (show i < i+1 by omega)
  have l₂ := h.inc (show i+1 < i+2 by omega)
  have m := h.inc.monotone (show i+1 ≤ j by omega)
  have q := h.inc.monotone (show i+2 ≤ j+1 by omega)
  exact ⟨i,ii,by omega,by omega,by omega⟩

/-- The two outputs on a common input pair differ by at most one gap,
    after doubling the smaller rule's output. -/
theorem near_double (h : Good f g a) (two : f.total = 2) (four : g.total = 4)
    (j : ℕ) :
    g.eval a j ≤ 2*f.eval a j + gap a j ∧ 2*f.eval a j ≤ g.eval a j + gap a j := by
  have pos := g.left
  have pos' := g.right
  unfold Rule.total at four
  have diff := h.inc (show j < j+1 by omega)
  have e : a (j+1) = a j + gap a j := by unfold gap; omega
  have lo := Nat.le_mul_of_pos_left (gap a j) pos'
  have hi := Nat.mul_le_mul_right (gap a j) (show g.v ≤ 3 by omega)
  rw [sum_eval two,Rule.eval,e,Nat.mul_add g.v,← Nat.add_assoc,← Nat.add_mul,four]
  omega

/-- A first gap larger than three would make an earlier sum both
    present and forbidden. This works for every positive split of four. -/
theorem two_four (h : Good f g a) (two : f.total = 2) (four : g.total = 4)
    (n : ℕ) : gap a n ≤ 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_contra big
    unfold gap at big
    obtain ⟨l,⟨j,jj,jp,ej⟩,r⟩ :=
      sandwich h (by omega) (n := n) (x := a n+1) (by omega) (by omega)
    obtain ⟨i,ii,first',second',x⟩ := consecutive h two l r
    have prev := ih j (by omega)
    obtain ⟨up,down⟩ := near_double h two four j
    have blocked := forbidden h (.inl rfl) (show Hit f a (f.eval a j) from ⟨j,jj,rfl⟩)
    apply blocked
    have lo : a i ≤ f.eval a j := by omega
    have hi : f.eval a j ≤ a (i+2) := by omega
    let t := i+(f.eval a j-a i)
    have left := h.spacing (show i ≤ t by unfold t; omega)
    have right := h.spacing (show t ≤ i+2 by unfold t; omega)
    refine ⟨t,by unfold t; omega,?_⟩
    unfold t at *
    omega


/-- Two adjacent forbidden values witness sharpness of an upper bound. -/
theorem sharp (h : Good f g a) (upper : ∀ n, gap a n ≤ 3)
    (pos : 2 ≤ x) (one : ¬ InA a x) (two : ¬ InA a (x+1)) : MaxGap a 3 := by
  refine ⟨fun n _ => upper n,?_⟩
  obtain ⟨n,l,r⟩ := bracket h (x := x) (by omega)
  have nn : 1 ≤ n := by
    by_contra fail
    rw [show n = 0 by omega,Nat.zero_add,first h] at r
    omega
  have e : a (n+1) ≠ x := fun eq => one ⟨n+1,by omega,eq⟩
  have d : a (n+1) ≠ x+1 := fun eq => two ⟨n+1,by omega,eq⟩
  have t := upper n
  refine ⟨n,nn,?_⟩
  unfold gap at *
  omega

theorem second (h : Good f g a) : a 2 = 2 := by
  have le := h.index_le 2
  by_contra fail
  have m : a 1 < 2 := by rw [first h]; omega
  rcases skipped h m (show 2 < a 2 by omega) with ⟨i,l,r,_⟩ | ⟨i,l,r,_⟩ <;> omega

theorem third_le (h : Good f g a) (l : f.u + 2*f.v ≠ x) (r : g.u + 2*g.v ≠ x)
    (pos : 2 < x) : a 3 ≤ x := by
  have aux (p : Rule) (ne : p.u+2*p.v ≠ x) : ¬ By p a 2 x := by
    rintro ⟨i,ii,small,eq⟩
    rw [show i = 1 by omega,Rule.eval,first h,show 1+1=2 from rfl,second h] at eq
    rw [Nat.mul_one,Nat.mul_comm] at eq
    exact ne eq
  by_contra fail
  have k := skipped h (n := 2) (x := x) (by rw [second h]; omega) (show x < a 3 by omega)
  exact k.elim (aux f l) (aux g r)

def r11 : Rule := ⟨1,1,by omega,by omega⟩
def r12 : Rule := ⟨1,2,by omega,by omega⟩
def r13 : Rule := ⟨1,3,by omega,by omega⟩
def r44 : Rule := ⟨4,4,by omega,by omega⟩

theorem third11 (h : Good r11 r13 a) : a 3 = 4 := by
  have le := third_le h (x := 4) (by norm_num [r11]) (by norm_num [r13]) (by omega)
  have low := h.index_le 3
  have ban : ¬ InA a 3 :=
    forbidden h (.inl rfl) ⟨1,le_rfl,by norm_num [Rule.eval,r11,first h,second h]⟩
  have ne : a 3 ≠ 3 := fun e => ban ⟨3,by omega,e⟩
  omega

/-- The witnesses are 2+4 and 1+3·2. -/
theorem sharp11_13 (h : Good r11 r13 a) : MaxGap a 3 := by
  apply sharp h (two_four h rfl rfl) (x := 6) (by omega)
  · exact forbidden h (.inl rfl) ⟨2,by omega,by norm_num [Rule.eval,r11,second h,third11 h]⟩
  · exact forbidden h (.inr rfl) ⟨1,by omega,by norm_num [Rule.eval,r13,first h,second h]⟩

/-- The witnesses are 2+3·3 and 4·(1+2). -/
theorem sharp13_44 (h : Good r13 r44 a) : MaxGap a 3 := by
  have upp := third_le h (x := 3) (by norm_num [r13]) (by norm_num [r44]) (by omega)
  have three := le_antisymm upp (h.index_le 3)
  apply sharp h (two_large h (by norm_num [Rule.total,r13]) (by norm_num [Rule.total,r44]))
    (x := 11) (by omega)
  · exact forbidden h (.inl rfl) ⟨2,by omega,by norm_num [Rule.eval,r13,second h,three]⟩
  · exact forbidden h (.inr rfl) ⟨1,by omega,by norm_num [Rule.eval,r44,first h,second h]⟩

/-- The witnesses are 1+3·2 and 2+2·3. -/
theorem sharp12_13 (h : Good r12 r13 a) : MaxGap a 3 := by
  have upp := third_le h (x := 3) (by norm_num [r12]) (by norm_num [r13]) (by omega)
  have three := le_antisymm upp (h.index_le 3)
  apply sharp h (two_large h (by norm_num [Rule.total,r12]) (by norm_num [Rule.total,r13]))
    (x := 7) (by omega)
  · exact forbidden h (.inr rfl) ⟨1,by omega,by norm_num [Rule.eval,r13,first h,second h]⟩
  · exact forbidden h (.inl rfl) ⟨2,by omega,by norm_num [Rule.eval,r12,second h,three]⟩

theorem three_examples :
    MaxGap (duo r11 r13).generate 3 ∧ MaxGap (duo r13 r44).generate 3 ∧
      MaxGap (duo r12 r13).generate 3 :=
  ⟨sharp11_13 (infinite _ _),sharp13_44 (infinite _ _),sharp12_13 (infinite _ _)⟩

end Pair

#print axioms Pair.infinite
#print axioms Pair.holes
#print axioms Pair.two_large
#print axioms Pair.near_double
#print axioms Pair.two_four
#print axioms Pair.sharp11_13
#print axioms Pair.sharp13_44
#print axioms Pair.sharp12_13
#print axioms Pair.three_examples

end
end Gaps
