/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Congruence classes forced by simultaneous avoidance of x+y and x+3y.
  All arguments use identities for adjacent terms, with symbolic indices.
-/
module
public import ThreeGaps

@[expose] public section
namespace Gaps
open Pair Form
noncomputable section
namespace Residue

abbrev SeqOK (a : Stream) := Good r11 r13 a
abbrev A (a : Stream) (x : ℕ) := InA a x
def Adj (a : Stream) (x y : ℕ) := ∃ j, 1 ≤ j ∧ a j = x ∧ a (j+1) = y
def Iso (a : Stream) (x : ℕ) := A a (x-1) ∧ ¬ A a x ∧ A a (x+1)

variable {a : Stream} {x y z n m k : ℕ}

theorem Adj.left (e : Adj a x y) : A a x := by
  obtain ⟨j,hj,l,_⟩ := e
  exact ⟨j,hj,l⟩

theorem Adj.right (e : Adj a x y) : A a y := by
  obtain ⟨j,_,_,r⟩ := e
  exact ⟨j+1,by omega,r⟩

theorem Adj.miss (e : Adj a x y) (h : SeqOK a) (l : x < z) (r : z < y) : ¬ A a z := by
  obtain ⟨j,_,left,right⟩ := e
  rintro ⟨i,_,eq⟩
  by_cases le : i ≤ j
  · have := h.inc.monotone le; omega
  · have := h.inc.monotone (show j+1 ≤ i by omega); omega

theorem adj_of (h : SeqOK a) (l : A a x) (r : A a y) (lt : x < y)
    (empty : ∀ z, x < z → z < y → ¬ A a z) : Adj a x y := by
  obtain ⟨i,ii,ei⟩ := l
  obtain ⟨j,_,ej⟩ := r
  have ij : i < j := by
    by_contra fail
    have := h.inc.monotone (show j ≤ i by omega)
    omega
  have t := h.inc.monotone (show i+1 ≤ j by omega)
  have u := h.inc (show i < i+1 by omega)
  have lb : y ≤ a (i+1) := by
    by_contra fail
    exact empty _ (by rw [← ei]; exact u) (by omega) ⟨i+1,by omega,rfl⟩
  exact ⟨i,ii,ei,by omega⟩

theorem adjacent (h : SeqOK a) (l : A a x) (r : A a (x+1)) : Adj a x (x+1) :=
  adj_of h l r (by omega) (fun _ lo hi => by omega)

theorem iso_adj (h : SeqOK a) (pos : 1 ≤ x) : Iso a x ↔ Adj a (x-1) (x+1) := by
  constructor
  · rintro ⟨l,b,r⟩
    exact adj_of h l r (by omega) (fun z lo hi => by rw [show z = x by omega]; exact b)
  · intro e
    exact ⟨e.left,e.miss h (by omega) (by omega),e.right⟩

theorem double_hole (h : SeqOK a) (pos : 1 ≤ x) (l : ¬ A a x) (r : ¬ A a (x+1)) :
    Adj a (x-1) (x+2) := by
  obtain ⟨i,left,right⟩ := bracket h pos
  have near := two_four h rfl rfl i
  unfold gap at near
  have ne : a (i+1) ≠ x := fun e => l ⟨i+1,by omega,e⟩
  have ne' : a (i+1) ≠ x+1 := fun e => r ⟨i+1,by omega,e⟩
  have ii : 1 ≤ i := by
    by_contra fail
    rw [show i = 0 by omega,Nat.zero_add,first h] at ne right
    omega
  exact ⟨i,ii,by omega,by omega⟩

theorem Adj.sum (e : Adj a x y) (h : SeqOK a) : ¬ A a (x+y) := by
  obtain ⟨i,ii,l,r⟩ := e
  exact forbidden h (.inl rfl) ⟨i,ii,by simp [Rule.eval,r11,l,r]⟩

theorem Adj.weighted (e : Adj a x y) (h : SeqOK a) : ¬ A a (x+3*y) := by
  obtain ⟨i,ii,l,r⟩ := e
  exact forbidden h (.inr rfl) ⟨i,ii,by simp [Rule.eval,r13,l,r]⟩

theorem represent (h : SeqOK a) (pos : 1 ≤ x) (e : ¬ A a x) :
    ∃ b c, Adj a b c ∧ b < c ∧ c ≤ b+3 ∧ (b+c=x ∨ b+3*c=x) := by
  have get (i : ℕ) (ii : 1 ≤ i) :
      Adj a (a i) (a (i+1)) ∧ a i < a (i+1) ∧ a (i+1) ≤ a i+3 := by
    have t := two_four h rfl rfl i
    unfold gap at t
    exact ⟨⟨i,ii,rfl,rfl⟩,h.inc (by omega),by omega⟩
  rcases (holes h pos).mp e with ⟨i,ii,hf⟩ | ⟨i,ii,hg⟩
  · obtain ⟨ad,l,r⟩ := get i ii
    exact ⟨_,_,ad,l,r,.inl (by simpa only [Rule.eval,r11,one_mul] using hf)⟩
  · obtain ⟨ad,l,r⟩ := get i ii
    exact ⟨_,_,ad,l,r,.inr (by simpa only [Rule.eval,r13,one_mul] using hg)⟩

/-- Only a gap of two can give an even sum. -/
theorem even_sum (h : SeqOK a) (ad : Adj a x y) (l : x < y)
    (r : y ≤ x+3) (eq : x+y=2*n) : Iso a n := by
  rw [iso_adj h (by omega),show n-1=x by omega,show n+1=y by omega]
  exact ad

theorem Iso.sum (e : Iso a x) (h : SeqOK a) (pos : 1 ≤ x) : ¬ A a (2*x) := by
  have t := ((iso_adj h pos).mp e).sum h
  rwa [show x-1+(x+1)=2*x by omega] at t

theorem Iso.weighted (e : Iso a x) (h : SeqOK a) (pos : 1 ≤ x) : ¬ A a (4*x+2) := by
  have t := ((iso_adj h pos).mp e).weighted h
  rwa [show x-1+3*(x+1)=4*x+2 by omega] at t

theorem four (h : SeqOK a) (pos : 1 ≤ n) : ¬ A a (4*n) ↔ Iso a (2*n) := by
  constructor
  · intro miss
    obtain ⟨b,c,ad,l,r,e⟩ := represent h (by omega) miss
    exact even_sum h ad l r (by omega)
  · intro e
    simpa only [show 2*(2*n)=4*n by omega] using e.sum h (by omega)

theorem four_two (h : SeqOK a) (pos : 1 ≤ n) :
    ¬ A a (4*n+2) ↔ Iso a (2*n+1) ∨ Iso a n := by
  constructor
  · intro miss
    obtain ⟨b,c,ad,l,r,e⟩ := represent h (by omega) miss
    rcases e with eq | eq
    · exact .inl (even_sum h ad l r (by omega))
    · right
      rw [iso_adj h pos,show n-1=b by omega,show n+1=c by omega]
      exact ad
  · rintro (e | e)
    · simpa only [show 2*(2*n+1)=4*n+2 by omega] using e.sum h (by omega)
    · exact e.weighted h pos

theorem exclusive (h : SeqOK a) (pos : 1 ≤ n) :
    ¬ (Iso a (2*n+1) ∧ Iso a n) := by
  rintro ⟨⟨l,_,_⟩,e⟩
  rw [Nat.add_sub_cancel] at l
  exact e.sum h pos l

/-- The sum list forbids 2x+1 exactly at matches, including two holes. -/
theorem match_sum (h : SeqOK a) (pos : 1 ≤ x) (same : A a x ↔ A a (x+1)) :
    ¬ A a (2*x+1) := by
  by_cases l : A a x
  · have e := (adjacent h l (same.mp l)).sum h
    rwa [show x+(x+1)=2*x+1 by omega] at e
  · have e := (double_hole h pos l (fun r => l (same.mpr r))).sum h
    rwa [show x-1+(x+2)=2*x+1 by omega] at e

theorem sum_match (h : SeqOK a) (ad : Adj a x y) (l : x < y)
    (r : y ≤ x+3) (eq : x+y = 2*n+1) : A a n ↔ A a (n+1) := by
  by_cases left : x = n
  · rw [show y=n+1 by omega,left] at ad
    exact iff_of_true ad.left ad.right
  exact iff_of_false (ad.miss h (by omega) (by omega)) (ad.miss h (by omega) (by omega))

theorem four_three (h : SeqOK a) (n : ℕ) :
    ¬ A a (4*n+3) ↔
      (A a (2*n+1) ↔ A a (2*n+2)) ∨ (A a n ∧ A a (n+1)) := by
  constructor
  · intro miss
    obtain ⟨b,c,ad,l,r,eq⟩ := represent h (by omega) miss
    rcases eq with e | e
    · exact .inl (sum_match h ad l r (by omega))
    · rw [show b=n by omega,show c=n+1 by omega] at ad
      exact .inr ⟨ad.left,ad.right⟩
  · rintro (same | ⟨l,r⟩)
    · have e := match_sum h (x := 2*n+1) (by omega) same
      rwa [show 2*(2*n+1)+1=4*n+3 by omega] at e
    · have e := (adjacent h l r).weighted h
      rwa [show n+3*(n+1)=4*n+3 by omega] at e

theorem four_one (h : SeqOK a) (pos : 1 ≤ n) :
    ¬ A a (4*n+1) ↔
      (A a (2*n) ↔ A a (2*n+1)) ∨ (¬ A a (n-1) ∧ ¬ A a n) := by
  constructor
  · intro miss
    obtain ⟨b,c,ad,l,r,eq⟩ := represent h (by omega) miss
    rcases eq with e | e
    · exact .inl (sum_match h ad l r (by omega))
    · exact .inr ⟨ad.miss h (by omega) (by omega),ad.miss h (by omega) (by omega)⟩
  · rintro (same | ⟨l,r⟩)
    · have e := match_sum h (x := 2*n) (by omega) same
      rwa [show 2*(2*n)+1=4*n+1 by omega] at e
    · have big : 2 ≤ n := by
        by_contra fail
        exact r ⟨1,by omega,by rw [first h]; omega⟩
      have adj := double_hole h (x := n-1) (by omega) l (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)])
      have e := adj.weighted h
      rwa [show n-1-1+3*(n-1+2)=4*n+1 by omega] at e

/-- Every missing multiple of four has both neighbours present. -/
theorem isolated_four (h : SeqOK a) (pos : 1 ≤ n) (miss : ¬ A a (4*n)) :
    Iso a (4*n) := by
  obtain ⟨l,m,r⟩ := (four h pos).mp miss
  refine ⟨?_,miss,?_⟩
  · by_contra absent
    rw [show 4*n-1=4*(n-1)+3 by omega] at absent
    have t := (four_three h _).mp absent
    rw [show 2*(n-1)+1=2*n-1 by omega,show 2*(n-1)+2=2*n by omega,
      Nat.sub_add_cancel pos] at t
    rcases t with eq | ⟨a₁,a₂⟩
    · exact m (eq.mp l)
    · have e := (adjacent h a₁ (by rwa [Nat.sub_add_cancel pos])).sum h
      rw [show n-1+(n-1+1)=2*n-1 by omega] at e
      exact e l
  · by_contra absent
    rcases (four_one h pos).mp absent with eq | ⟨a₁,a₂⟩
    · exact m (eq.mpr r)
    · have large : 2 ≤ n := by
        by_contra fail
        exact a₂ ⟨1,by omega,by rw [first h]; omega⟩
      have e := match_sum h (x := n-1) (by omega)
        (iff_of_false a₁ (by rwa [Nat.sub_add_cancel pos]))
      rw [show 2*(n-1)+1=2*n-1 by omega] at e
      exact e l

/-- Once a value is a multiple of four, doubling preserves membership. -/
theorem doubling (h : SeqOK a) (pos : 1 ≤ n) : A a (8*n) ↔ A a (4*n) := by
  constructor
  · intro e
    by_contra miss
    have t := (isolated_four h pos miss).sum h (by omega)
    rw [show 2*(4*n)=8*n by omega] at t
    exact t e
  · intro e
    by_contra miss
    rw [show 8*n=4*(2*n) by omega] at miss
    have bad := (four h (by omega : 1 ≤ 2*n)).mp miss
    rw [show 2*(2*n)=4*n by omega] at bad
    exact bad.2.1 e


/-- An isolated 4c+2 needs both neighbouring odd sums to escape.
    Their middle inputs must therefore alternate in membership. -/
theorem alternate (h : SeqOK a) (pos : 1 ≤ k) (e : Iso a (4*k+2)) :
    (A a (2*k) ↔ A a (2*k+2)) ∧ (A a (2*k) ↔ ¬ A a (2*k+1)) := by
  obtain ⟨l,_,r⟩ := e
  have eq₁ : ¬ (A a (2*k) ↔ A a (2*k+1)) := by
    intro b
    apply match_sum h (by omega) b
    rw [show 2*(2*k)+1=4*k+2-1 by omega]
    exact l
  have eq₂ : ¬ (A a (2*k+1) ↔ A a (2*k+2)) := by
    intro b
    apply match_sum h (x := 2*k+1) (by omega) b
    rw [show 2*(2*k+1)+1=4*k+2+1 by omega]
    exact r
  constructor
  · constructor
    · intro u
      by_contra v
      exact eq₂ (iff_of_false (fun p => eq₁ (iff_of_true u p)) v)
    · intro v
      by_contra u
      exact eq₁ (iff_of_false u (fun p => eq₂ (iff_of_true p v)))
  · constructor
    · intro p q; exact eq₁ (iff_of_true p q)
    · intro q; by_contra p; exact eq₁ (iff_of_false p q)

theorem no_right_pair (h : SeqOK a) (e : Iso a (4*k+2)) :
    ¬ (A a k ∧ A a (k+1)) := by
  rintro ⟨l,r⟩
  exact (four_three h k).mpr (.inr ⟨l,r⟩) e.2.2

theorem no_left_pair (h : SeqOK a) (pos : 2 ≤ k) (e : Iso a (4*k+2)) :
    ¬ (¬ A a (k-1) ∧ ¬ A a k) := by
  intro bad
  apply (four_one h (by omega : 1 ≤ k)).mpr (.inr bad)
  rw [show 4*k+1=4*k+2-1 by omega]
  exact e.1

/-- For odd k the only possible isolated hole at 4k+2 requires two
    adjacent holes starting at k. -/
theorem odd_center (h : SeqOK a) (m : ℕ) (e : Iso a (4*(2*m+1)+2)) :
    ¬ A a (2*m+1) ∧ ¬ A a (2*m+2) := by
  let k := 2*m+1
  have pos : 1 ≤ k := by unfold k; omega
  change Iso a (4*k+2) at e
  have alt := (alternate h pos e).1
  have center : Iso a (2*k+1) := by
    apply ((four_two h pos).mp e.2.1).resolve_right
    intro bad
    have r := (four h (by omega : 1 ≤ m+1)).mp
    rw [show 4*(m+1) = 2*k+2 by unfold k; omega,
      show 2*(m+1) = k+1 by unfold k; omega] at r
    exact (r (fun t => bad.sum h pos (alt.mpr t))).2.1 bad.2.2
  have left : ¬ A a k := by
    intro c
    have mid := center.2.1
    rw [show 2*k+1=4*m+3 by unfold k; omega] at mid
    rcases (four_three h m).mp mid with he | ⟨u,v⟩
    · exact no_right_pair h e ⟨c,he.mp c⟩
    · have s := (adjacent h u v).sum h
      rw [show m+(m+1)=k by unfold k; omega] at s
      exact s c
  have big : 2 ≤ k := by
    by_contra fail
    exact left ⟨1,by omega,by rw [first h]; omega⟩
  have l : A a (k-1) := by
    by_contra miss
    exact no_left_pair h big e ⟨miss,left⟩
  have s : A a (2*k) := by simpa only [Nat.add_sub_cancel] using center.1
  exact ⟨left,fun right => Iso.sum ⟨l,left,right⟩ h pos s⟩

theorem no_isolated_14 (h : SeqOK a) (q : ℕ) : ¬ Iso a (16*q+14) := by
  intro e
  rw [show 16*q+14=4*(2*(2*q+1)+1)+2 by omega] at e
  obtain ⟨l,r⟩ := odd_center h _ e
  rw [show 2*(2*q+1)+2 = 4*(q+1) by omega] at r
  have b := (isolated_four h (by omega : 1 ≤ q+1) r).1
  rw [show 4*(q+1)-1=2*(2*q+1)+1 by omega] at b
  exact l b

theorem class28 (h : SeqOK a) (q : ℕ) : A a (32*q+28) := by
  by_contra fail
  rw [show 32*q+28=4*(8*q+7) by omega] at fail
  have e := (four h (by omega : 1 ≤ 8*q+7)).mp fail
  rw [show 2*(8*q+7)=16*q+14 by omega] at e
  exact no_isolated_14 h q e

theorem tower (h : SeqOK a) {n : ℕ} (pos : 1 ≤ n) (k : ℕ) :
    A a (2^k * (4*n)) ↔ A a (4*n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := doubling h (show 1 ≤ 2^k * n from Nat.mul_pos (by positivity) pos)
    rw [show 2^(k+1) * (4*n) = 8*(2^k*n) by ring, t,
        show 4*(2^k*n) = 2^k*(4*n) by ring]
    exact ih

theorem family28 (h : SeqOK a) (q k : ℕ) : A a (2^k * (32*q+28)) := by
  have t := tower h (n := 8*q+7) (by omega) k
  rw [show 4*(8*q+7)=32*q+28 by omega] at t
  exact t.mpr (class28 h q)


/-- Multiples of four cannot be one half of a pair of adjacent holes. -/
theorem no_pair_after_four (h : SeqOK a) (pos : 1 ≤ n)
    (l : ¬ A a (4*n)) : A a (4*n+1) :=
  (isolated_four h pos l).2.2

theorem no_pair_before_four (h : SeqOK a) (pos : 1 ≤ n)
    (l : ¬ A a (4*n)) : A a (4*n-1) :=
  (isolated_four h pos l).1

theorem at_one (h : SeqOK a) : A a 1 := ⟨1,by omega,first h⟩
theorem at_two (h : SeqOK a) : A a 2 := ⟨2,by omega,second h⟩

/-- If 16q+2 is missing, the number on its left is present. -/
theorem left16 (h : SeqOK a) (q : ℕ) (e : ¬ A a (16*q+2)) : A a (16*q+1) := by
  have qp : 1 ≤ q := by
    by_contra fail
    rw [show 16*q+2=2 by omega] at e
    exact e (at_two h)
  rw [show 16*q+2=4*(4*q)+2 by omega] at e
  rw [show 16*q+1=4*(4*q)+1 by omega]
  by_contra miss
  rcases (four_one h (by omega : 1 ≤ 4*q)).mp miss with same | ⟨l,r⟩
  · rcases (four_two h (by omega : 1 ≤ 4*q)).mp e with i | i
    · have b := i.1
      rw [Nat.add_sub_cancel] at b
      exact i.2.1 (same.mp b)
    · have l := i.sum h (by omega)
      have r := no_pair_after_four h (by omega : 1 ≤ 2*q)
        (by rwa [show 4*(2*q)=2*(4*q) by omega])
      rw [show 4*(2*q)=2*(4*q) by omega] at r
      exact l (same.mpr r)
  · exact l (no_pair_before_four h qp r)

theorem class12 (h : SeqOK a) (q : ℕ) : A a (128*q+12) := by
  by_contra fail
  rw [show 128*q+12=4*(32*q+3) by omega] at fail
  have b := (four h (by omega : 1 ≤ 32*q+3)).mp fail
  rw [show 2*(32*q+3)=4*(2*(8*q)+1)+2 by omega] at b
  obtain ⟨l,r⟩ := odd_center h _ b
  rw [show 2*(8*q)=16*q by omega] at l r
  exact l (left16 h q r)


/-- Isolated holes at x and 2x cannot coexist for x equal to 1 mod 8. -/
theorem no_double_iso (h : SeqOK a) (q : ℕ) (l : Iso a (8*q+1)) :
    ¬ Iso a (16*q+2) := by
  intro r
  have big : 1 ≤ q := by
    by_contra fail
    rw [show 8*q+1=1 by omega] at l
    exact l.2.1 (at_one h)
  have not_both : ¬ (A a (4*q) ∧ A a (4*q+1)) := by
    intro b
    have z := (four_three h (4*q)).mpr (.inr b)
    rw [show 4*(4*q)+3=16*q+2+1 by omega] at z
    exact z r.2.2
  have d : ¬ A a (2*q-1) ∧ ¬ A a (2*q) := by
    have miss := l.2.1
    rw [show 8*q+1=4*(2*q)+1 by omega] at miss
    apply ((four_one h (by omega : 1 ≤ 2*q)).mp miss).resolve_left
    rw [show 2*(2*q)=4*q by omega]
    intro same
    have ab : ¬ A a (4*q) := fun t => not_both ⟨t,same.mp t⟩
    exact ab (same.mpr (no_pair_after_four h (by omega : 1 ≤ q) ab))
  have u : A a (4*q) := by
    by_contra miss
    exact d.1 ((four h (by omega : 1 ≤ q)).mp miss).1
  have v : ¬ A a (4*q+1) := fun good => not_both ⟨u,good⟩
  have t := (double_hole h (x := 2*q-1) (by omega) d.1
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*q)]; exact d.2)).right
  rw [show 2*q-1+2=2*q+1 by omega] at t
  have w : A a (4*q+2) := by
    by_contra miss
    rcases (four_two h (by omega : 1 ≤ q)).mp miss with iso | iso
    · exact iso.2.1 t
    · rcases (four_one h big).mp v with same | bad
      · exact d.2 (same.mpr t)
      · exact bad.1 iso.1
  have iso : Iso a (4*q+1) := ⟨by rwa [Nat.add_sub_cancel],v,w⟩
  have out := iso.sum h (by omega)
  rw [show 2*(4*q+1)=8*q+1+1 by omega] at out
  exact out l.2.2

theorem right16 (h : SeqOK a) (q : ℕ) (l : ¬ A a (16*q+2))
    (r : ¬ A a (16*q+3)) : Iso a (8*q+1) := by
  have qp : 1 ≤ q := by
    by_contra fail
    rw [show 16*q+2=2 by omega] at l
    exact l (at_two h)
  rw [show 16*q+2=4*(4*q)+2 by omega] at l
  rw [show 16*q+3=4*(4*q)+3 by omega] at r
  rw [show 8*q=2*(4*q) by omega]
  apply ((four_two h (by omega : 1 ≤ 4*q)).mp l).resolve_right
  intro e
  have left : A a (2*(4*q)+1) := by
    rw [show 2*(4*q)=4*(2*q) by omega]
    exact no_pair_after_four h (by omega) (by
      rw [show 4*(2*q)=2*(4*q) by omega]
      exact e.sum h (by omega))
  have right := ((four h qp).mp e.2.1).weighted h (by omega)
  rw [show 4*(2*q)+2=2*(4*q)+2 by omega] at right
  rcases (four_three h _).mp r with same | both
  · exact right (same.mp left)
  · exact e.2.1 both.1

theorem class20 (h : SeqOK a) (q : ℕ) : A a (128*q+20) := by
  by_contra fail
  rw [show 128*q+20=4*(32*q+5) by omega] at fail
  have e := (four h (by omega : 1 ≤ 32*q+5)).mp fail
  let k := 16*q+2
  have kp : 2 ≤ k := by unfold k; omega
  rw [show 2*(32*q+5)=4*k+2 by unfold k; omega] at e
  have alt := (alternate h (by omega) e).1
  have not_both := no_right_pair h e
  rcases (four_two h (by omega : 1 ≤ k)).mp e.2.1 with center | ik
  · have lk : ¬ A a k := by
      intro left
      have m := center.2.1
      rw [show 2*k+1=4*(8*q+1)+1 by unfold k; omega] at m
      rcases (four_one h (by omega : 1 ≤ 8*q+1)).mp m with same | bad
      · rw [show 2*(8*q+1)=k by unfold k; omega] at same
        exact not_both ⟨left,same.mp left⟩
      · have qp : 1 ≤ q := by
          by_contra fail
          have d := bad.2
          rw [show 8*q+1=1 by omega] at d
          exact d (at_one h)
        rw [Nat.add_sub_cancel,show 8*q=4*(2*q) by omega] at bad
        exact bad.2 (no_pair_after_four h (by omega) bad.1)
    have rk : ¬ A a (k+1) := by
      intro right
      have before : A a (k-1) := by
        by_contra no
        exact no_left_pair h kp e ⟨no,lk⟩
      have left := center.1
      rw [Nat.add_sub_cancel] at left
      exact Iso.sum ⟨before,lk,right⟩ h (by omega) left
    have b := (right16 h q lk rk).weighted h (by omega)
    rw [show 4*(8*q+1)+2=2*k+1+1 by unfold k; omega] at b
    exact b center.2.2
  · have miss : ¬ A a (2*k+2) := fun t => ik.sum h (by omega) (alt.mpr t)
    rw [show 2*k+2=4*(8*q+1)+2 by unfold k; omega] at miss
    rcases (four_two h (by omega : 1 ≤ 8*q+1)).mp miss with bad | bad
    · rw [show 2*(8*q+1)+1=k+1 by unfold k; omega] at bad
      exact bad.2.1 ik.2.2
    · exact no_double_iso h q bad ik


theorem family12 (h : SeqOK a) (q k : ℕ) : A a (2^k * (128*q+12)) := by
  have t := tower h (n := 32*q+3) (by omega) k
  rw [show 4*(32*q+3)=128*q+12 by omega] at t
  exact t.mpr (class12 h q)

theorem family20 (h : SeqOK a) (q k : ℕ) : A a (2^k * (128*q+20)) := by
  have t := tower h (n := 32*q+5) (by omega) k
  rw [show 4*(32*q+5)=128*q+20 by omega] at t
  exact t.mpr (class20 h q)

/-- The nine listed progressions follow by substitution in three identities.
    The assertion is inclusion, with no lower cutoff on q. -/
theorem classes128 (h : SeqOK a) (q : ℕ) :
    A a (128*q+12) ∧ A a (128*q+20) ∧ A a (128*q+28) ∧
    A a (128*q+56) ∧ A a (128*q+60) ∧ A a (128*q+92) ∧
    A a (128*q+112) ∧ A a (128*q+120) ∧ A a (128*q+124) := by
  refine ⟨class12 h q,class20 h q,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show 128*q+28=32*(4*q)+28 by ring]; exact class28 h _
  · rw [show 128*q+56=2^1*(32*(2*q)+28) by ring]; exact family28 h _ _
  · rw [show 128*q+60=32*(4*q+1)+28 by ring]; exact class28 h _
  · rw [show 128*q+92=32*(4*q+2)+28 by ring]; exact class28 h _
  · rw [show 128*q+112=2^2*(32*q+28) by ring]; exact family28 h _ _
  · rw [show 128*q+120=2^1*(32*(2*q+1)+28) by ring]; exact family28 h _ _
  · rw [show 128*q+124=32*(4*q+3)+28 by ring]; exact class28 h _

theorem generated (q k : ℕ) :
    let a := (duo r11 r13).generate
    A a (2^k*(32*q+28)) ∧ A a (2^k*(128*q+12)) ∧ A a (2^k*(128*q+20)) :=
  ⟨family28 (Pair.infinite _ _) q k,family12 (Pair.infinite _ _) q k,
    family20 (Pair.infinite _ _) q k⟩

end Residue

#print axioms Residue.four
#print axioms Residue.four_one
#print axioms Residue.four_two
#print axioms Residue.four_three
#print axioms Residue.exclusive
#print axioms Residue.isolated_four
#print axioms Residue.doubling
#print axioms Residue.class28
#print axioms Residue.class12
#print axioms Residue.class20
#print axioms Residue.classes128
#print axioms Residue.generated

end
end Gaps
