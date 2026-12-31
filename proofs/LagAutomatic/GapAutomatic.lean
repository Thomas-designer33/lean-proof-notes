/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A finite automaton for the greedy set of any surviving signed form
  of coefficient sum at least two. A continuation of BoundedGaps.
  Digits are read most significant first, allowing leading zeros.
-/
module
public import BoundedGaps
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace Gaps
open Finset
noncomputable section

/-- Membership on all of Z, with the sentinel omitted. -/
def Term (a : Stream) (z : ℤ) := ∃ i : ℕ, 1 ≤ i ∧ (a i:ℤ) = z

/-- A deterministic finite automaton with Boolean output, specified on
    every finite word in base b. The empty word has value zero. -/
def Automatic (b : ℕ) (a : Stream) : Prop :=
  2 ≤ b ∧ ∃ (Q : Type) (_ : Finite Q) (start : Q) (step : Q → Fin b → Q)
    (out : Q → Bool), ∀ w : List (Fin b),
    out (w.foldl step start) = true ↔
    Term a ((w.foldl (fun n d => b*n+d.val) 0 : ℕ) : ℤ)

namespace Form

def base (c : Form) := c.S.toNat
def Block (c : Form) (a : Stream) (z : ℤ) := ∃ j : ℕ, c.m ≤ j ∧ c.old a j = z

variable {a : Stream} {c : Form} {j k i n p q t W : ℕ} {z u v : ℤ}

theorem base_large (c : Form) : 2 ≤ c.base := by
  have : 2 ≤ c.S := c.expanding
  unfold base
  omega

theorem cast_base (c : Form) : (c.base:ℤ) = c.S := by
  have : 2 ≤ c.S := c.expanding
  unfold base
  omega

theorem Greedy.disjoint (h : c.Greedy a) (p : Term a z) : ¬ c.Block a z := by
  rintro ⟨j,hj,e⟩
  obtain ⟨i,hi,l⟩ := p
  have eq : c.old a j = (a i:ℤ) := e.trans l.symm
  have lower : c.r+1 ≤ j := hj
  by_cases early : i ≤ j
  · have admitJ := h.accepts (j-1) (by omega)
    rw [show j-1+1=j by omega] at admitJ
    by_cases same : i=j
    · subst i
      exact admitJ.2.2.1 eq
    exact admitJ.2.2.2 i hi (by omega) eq
  · have admitI := h.accepts (i-1) (by omega)
    rw [show i-1+1=i by omega] at admitI
    exact admitI.2.1 ⟨j,hj,by omega,eq⟩

/-- The forward default is acceptance. Every sufficiently late exception
    has a witness among the linear expressions on consecutive terms. -/
theorem Greedy.hole (h : c.Greedy a) (large : (a (2*c.N):ℤ) < z)
    (missing : ¬ Term a z) : c.Block a z := by
  let x := z.toNat
  have xz : (x:ℤ) = z := by unfold x; omega
  have above : a (2*c.N) < x := by omega
  have ex : ∃ n, x < a n := ⟨x+1,by have := h.index_le (x+1); omega⟩
  let i := Nat.find ex
  have after : x < a i := Nat.find_spec ex
  have high : 2*c.N < i := by
    by_contra neg
    have := h.inc.monotone (show i ≤ 2*c.N by omega)
    omega
  have before : a (i-1) ≤ x := by
    by_contra neg
    have t : i ≤ i-1 := Nat.find_min' ex (show x < a (i-1) by omega)
    omega
  have strict : a (i-1) < x := by
    by_contra wrong
    have ne : i-1 ≠ 0 := by
      intro e
      rw [e,h.start 0 (by omega)] at wrong
      omega
    exact missing ⟨i-1,by omega,by omega⟩
  have other : x < a (i-1+1) := by rwa [show i-1+1=i by omega]
  obtain ⟨j,lo,_,eq⟩ := h.eventual_old (n := i-1) (by omega) strict other
  exact ⟨j,lo,eq.trans xz⟩

/-- The two membership windows agree after translation by q-p. -/
def Near (a : Stream) (p q W : ℕ) :=
  ∀ z : ℤ, |z-p| ≤ (W:ℤ) → (Term a z ↔ Term a (z+((q:ℤ)-p)))

theorem Near.symm (h : Near a p q W) : Near a q p W := by
  intro z b
  have t := h (z+((p:ℤ)-q)) (by rwa [show z+((p:ℤ)-q)-p=z-q by ring])
  rw [show z+((p:ℤ)-q)+((q:ℤ)-p)=z by ring] at t
  exact t.symm

theorem Greedy.no_middle (h : c.Greedy a) (mid : Term a z)
    (l : (a i:ℤ) < z) (r : z < (a (i+1):ℤ)) : False := by
  obtain ⟨u,_,e⟩ := mid
  by_cases step : u ≤ i
  · have := h.inc.monotone step
    omega
  · have := h.inc.monotone (show i+1 ≤ u by omega)
    omega

theorem Greedy.slide_predecessor (h : c.Greedy a) (agree : Near a p q W)
    (pos : 1 ≤ i) (l : |(a i:ℤ)-p| ≤ W) (r : |(a (i+1):ℤ)-p| ≤ W)
    (eq : (a j:ℤ) = a (i+1) + ((q:ℤ)-p)) :
    1 ≤ j-1 ∧ (a (j-1):ℤ) = a i + ((q:ℤ)-p) := by
  obtain ⟨k,hk,ek⟩ := (agree (a i) l).mp ⟨i,pos,rfl⟩
  have inc := h.inc (show i < i+1 by omega)
  have kj : k < j := by
    by_contra neg
    have := h.inc.monotone (show j ≤ k by omega)
    omega
  have next : j = k+1 := by
    by_contra notNext
    have low := h.inc (show k < k+1 by omega)
    have high := h.inc (show k+1 < j by omega)
    let y : ℤ := (a (k+1):ℤ) - ((q:ℤ)-p)
    have left : (a i:ℤ) < y := by unfold y; omega
    have right : y < (a (i+1):ℤ) := by unfold y; omega
    have inside : |y-p| ≤ W := by
      rw [abs_le] at l r ⊢
      omega
    have term := (agree y inside).mpr ⟨k+1,by omega,by unfold y; omega⟩
    exact h.no_middle term left right
  rw [next,Nat.add_sub_cancel]
  exact ⟨hk,ek⟩

theorem Greedy.slide (h : c.Greedy a) (agree : Near a p q W) (jm : c.m ≤ j)
    (inside : ∀ i, i < c.m → |(a (j-i):ℤ)-p| ≤ W) :
    ∃ k : ℕ, c.m ≤ k ∧ ∀ i, i < c.m →
      (a (k-i):ℤ) = a (j-i) + ((q:ℤ)-p) := by
  have jpos : 1 ≤ j := le_trans c.m_pos jm
  obtain ⟨k,hk,ek⟩ := (agree (a j) (inside 0 c.m_pos)).mp ⟨j,jpos,rfl⟩
  have all (i : ℕ) (lt : i < c.m) :
      1 ≤ k-i ∧ (a (k-i):ℤ) = a (j-i) + ((q:ℤ)-p) := by
    induction i with
    | zero => exact ⟨hk,ek⟩
    | succ i ih =>
      have prev := ih (show i < c.m by omega)
      have succ : j-(i+1)+1=j-i := by omega
      have t := h.slide_predecessor (j := k-i) (i := j-(i+1)) agree (by omega)
        (inside (i+1) lt) (by rw [succ]; exact inside _ (by omega : i < c.m))
        (by rw [succ]; exact prev.2)
      rw [Nat.sub_sub] at t
      exact t
  have pos := (all c.r (by unfold m; omega)).1
  exact ⟨k,by unfold m; omega,fun i lt => (all i lt).2⟩

theorem translate_old (c : Form) (a : Stream) (d : ℤ)
    (eq : ∀ i, i < c.m → (a (k-i):ℤ) = a (j-i) + d) :
    c.old a k = c.old a j + c.S*d := by
  have first : (a k:ℤ) = a j + d := eq 0 c.m_pos
  have sum : (∑ i ∈ range c.r, c.w i * (a (k-1-i):ℤ)) =
      ∑ i ∈ range c.r, c.w i * ((a (j-1-i):ℤ)+d) := by
    apply sum_congr rfl
    intro i hi
    congr 1
    rw [Nat.sub_sub,Nat.sub_sub]
    exact eq (1+i) (by have := mem_range.mp hi; unfold m; omega)
  unfold old value S
  rw [first,sum]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  ring

def width (c : Form) := c.m*c.bound
def radius (c : Form) := c.L*c.width + c.base + c.base*c.width
def cutoff (c : Form) (a : Stream) := c.radius + a (2*c.N) + 1

theorem Greedy.span_bound (h : c.Greedy a) (j : ℕ) : c.span a j ≤ c.width := by
  have t := walk a (mul := 1) (B := c.bound) (show j-c.m ≤ j by omega)
    (fun k _ _ => by rw [one_mul]; exact h.bounded k)
  rw [one_mul] at t
  exact t.trans (Nat.mul_le_mul_right _ (show j-(j-c.m) ≤ c.m by omega))

theorem Greedy.term_bound (h : c.Greedy a) (j : ℕ) (hi : i < c.m) :
    (a (j-i):ℤ) ≤ a j ∧ (a j:ℤ) ≤ a (j-i) + (c.width:ℤ) := by
  have l := h.inc.monotone (show j-c.m ≤ j-i by omega)
  have r := h.inc.monotone (show j-i ≤ j by omega)
  have s := h.span_bound j
  unfold span at s
  omega

theorem Greedy.inside (h : c.Greedy a) (digit : t < c.base)
    (close : |c.old a j - (↑(c.base*p+t) : ℤ)| ≤ c.radius)
    (hi : i < c.m) : |(a (j-i):ℤ)-p| ≤ c.radius := by
  let b : ℤ := c.base
  let w : ℤ := c.width
  let R : ℤ := c.radius
  let E : ℤ := c.L * w
  have b2 : 2 ≤ b := by unfold b; exact_mod_cast c.base_large
  have pos : 0 < b := by omega
  have radix : R = E + b + b*w := by
    unfold R E b w radius
    simp only [Nat.cast_add,Nat.cast_mul]
  have room : 2*R ≤ b*R := mul_le_mul_of_nonneg_right b2 (by unfold R; omega)
  have apr : |c.old a j - b*a j| ≤ E := by
    change |c.old a j - (c.base:ℤ)*a j| ≤ (c.L:ℤ)*c.width
    rw [cast_base]
    exact (h.old_approx j).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h.span_bound j) (by omega))
  obtain ⟨lo,up⟩ := h.term_bound j hi
  have low := mul_le_mul_of_nonneg_left lo pos.le
  have high := mul_le_mul_of_nonneg_left up pos.le
  rw [abs_le] at apr close ⊢
  rw [Nat.cast_add,Nat.cast_mul] at close
  change -(R) ≤ c.old a j - (b*p+(t:ℤ)) ∧ c.old a j - (b*p+(t:ℤ)) ≤ R at close
  have dt : (t:ℤ) < b := by unfold b; exact_mod_cast digit
  have ds : (0:ℤ) ≤ t := by omega
  change b * (a j:ℤ) ≤ b * (a (j-i) + w) at high
  constructor
  · apply le_of_mul_le_mul_left _ pos
    change b * (-R) ≤ _
    linarith
  · apply le_of_mul_le_mul_left _ pos
    change _ ≤ b * R
    linarith


/-- A missing bit of the next state transports to a missing bit. -/
theorem Greedy.move_hole (h : c.Greedy a) (agree : Near a p q c.radius)
    (far : c.cutoff a ≤ p) (digit : t < c.base)
    (close : |z - (↑(c.base*p+t) : ℤ)| ≤ c.radius) (missing : ¬ Term a z) :
    ¬ Term a (z + ((↑(c.base*q+t):ℤ) - (↑(c.base*p+t):ℤ))) := by
  have rise := Nat.le_mul_of_pos_left p (show 0 < c.base by have := c.base_large; omega)
  have large : (a (2*c.N):ℤ) < z := by
    unfold cutoff at far
    have := (abs_le.mp close).1
    omega
  obtain ⟨j,jm,eq⟩ := h.hole large missing
  rw [← eq] at close
  obtain ⟨k,km,shift⟩ := h.slide agree jm (fun i hi => h.inside digit close hi)
  intro target
  apply h.disjoint target
  refine ⟨k,km,?_⟩
  rw [translate_old c a _ shift,eq]
  simp only [Nat.cast_add,Nat.cast_mul,cast_base]
  ring

theorem Greedy.next_near (h : c.Greedy a) (agree : Near a p q c.radius)
    (fp : c.cutoff a ≤ p) (fq : c.cutoff a ≤ q) (digit : t < c.base) :
    Near a (c.base*p+t) (c.base*q+t) c.radius := by
  intro z close
  have right := h.move_hole agree fp digit close
  let d : ℤ := (↑(c.base*q+t):ℤ) - (↑(c.base*p+t):ℤ)
  have translated : |z+d-(↑(c.base*q+t):ℤ)| ≤ c.radius := by
    unfold d
    rw [show z+((↑(c.base*q+t):ℤ)-(↑(c.base*p+t):ℤ))-(↑(c.base*q+t):ℤ) =
        z-(↑(c.base*p+t):ℤ) by ring]
    exact close
  have left := h.move_hole agree.symm fq digit translated
  have cancel : z+d+((↑(c.base*p+t):ℤ)-(↑(c.base*q+t):ℤ))=z := by unfold d; ring
  rw [cancel] at left
  exact ⟨fun yes => Classical.byContradiction (fun no => left no yes),
    fun yes => Classical.byContradiction (fun no => right no yes)⟩

/-- Small inputs retain their exact value. All other inputs remember
    a bounded window around the integer already read. -/
abbrev State (c : Form) (a : Stream) :=
  Fin (c.cutoff a + 1) × (Fin (2*c.radius+1) → Bool)

open Classical in
def state (c : Form) (a : Stream) (p : ℕ) : c.State a :=
  (⟨min p (c.cutoff a),by omega⟩, fun i =>
    decide (Term a ((p:ℤ) + (i.val:ℤ) - c.radius)))

theorem state_near (e : c.state a p = c.state a q) : Near a p q c.radius := by
  classical
  intro z close
  have bound := abs_le.mp close
  let i : Fin (2*c.radius+1) := ⟨(z-p+c.radius).toNat,by omega⟩
  have h := congrFun (congrArg Prod.snd e) i
  have idx : (i.val:ℤ) = z-p+c.radius := by unfold i; simp; omega
  change decide (Term a ((p:ℤ)+i.val-c.radius)) =
    decide (Term a ((q:ℤ)+i.val-c.radius)) at h
  rw [idx,show (p:ℤ)+(z-p+c.radius)-c.radius = z by ring,
      show (q:ℤ)+(z-p+c.radius)-c.radius = z+((q:ℤ)-p) by ring] at h
  simpa using h

theorem agree_state (fp : c.cutoff a ≤ p) (fq : c.cutoff a ≤ q)
    (agree : Near a p q c.radius) : c.state a p = c.state a q := by
  classical
  apply Prod.ext
  · apply Fin.ext
    exact (min_eq_right fp).trans (min_eq_right fq).symm
  · funext i
    let z : ℤ := (p:ℤ) + i.val - c.radius
    have close : |z-p| ≤ c.radius := by unfold z; rw [abs_le]; have := i.isLt; omega
    have e := agree z close
    rw [show z+((q:ℤ)-p) = (q:ℤ)+i.val-c.radius by unfold z; ring] at e
    change decide (Term a z) = decide (Term a ((q:ℤ)+i.val-c.radius))
    simp only [e]

theorem Greedy.compatible (h : c.Greedy a) (digit : t < c.base)
    (e : c.state a p = c.state a q) :
    c.state a (c.base*p+t) = c.state a (c.base*q+t) := by
  have cap : min p (c.cutoff a) = min q (c.cutoff a) :=
    congrArg (fun s : c.State a => s.1.val) e
  by_cases eq : p = q
  · rw [eq]
  have fp : c.cutoff a ≤ p := by omega
  have fq : c.cutoff a ≤ q := by omega
  have pos : 0 < c.base := by have := c.base_large; omega
  apply agree_state
  · have := Nat.le_mul_of_pos_left p pos; omega
  · have := Nat.le_mul_of_pos_left q pos; omega
  exact h.next_near (state_near e) fp fq digit

/- This transition table is specified by a representative of each reachable
    state. Compatibility makes it independent of the representative. -/
open Classical in
def representative (c : Form) (a : Stream) (s : c.State a) : ℕ :=
  if h : ∃ p, c.state a p = s then choose h else 0

def step (c : Form) (a : Stream) (s : c.State a) (t : Fin c.base) :=
  c.state a (c.base * c.representative a s + t.val)

def read (c : Form) (a : Stream) (s : c.State a) : Bool :=
  s.2 ⟨c.radius,by omega⟩

theorem Greedy.transition (h : c.Greedy a) (p : ℕ) (t : Fin c.base) :
    c.step a (c.state a p) t = c.state a (c.base*p+t.val) := by
  apply h.compatible t.isLt
  have ex : ∃ j, c.state a j = c.state a p := ⟨p,rfl⟩
  rw [representative,dite_eq_left ex]
  exact Classical.choose_spec ex

theorem Greedy.word (h : c.Greedy a) (w : List (Fin c.base)) (p : ℕ) :
    w.foldl (c.step a) (c.state a p) =
    c.state a (w.foldl (fun n d => c.base*n+d.val) p) := by
  induction w generalizing p with
  | nil => rfl
  | cons t w ih => rw [List.foldl_cons,List.foldl_cons,h.transition,ih]

theorem read_state (c : Form) (a : Stream) (p : ℕ) :
    c.read a (c.state a p) = true ↔ Term a p := by
  simp [read,state]

/-- The base-S automaticity conjecture for one signed expression. -/
theorem Greedy.automatic (h : c.Greedy a) : Automatic c.base a := by
  refine ⟨c.base_large,c.State a,inferInstance,c.state a 0,c.step a,c.read a,?_⟩
  intro w
  rw [h.word,read_state]

end Form

#print axioms Form.Greedy.hole
#print axioms Form.Greedy.next_near
#print axioms Form.Greedy.compatible
#print axioms Form.Greedy.word
#print axioms Form.Greedy.automatic

end
end Gaps

