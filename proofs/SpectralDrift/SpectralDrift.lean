/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A unit eigenvalue in modulus does not imply bounded discrepancy.
  For the greedy form (2,1), prove exact index recursions, unbounded
  affine error, and the spectral bound for every finite local window.
  Hoang Xuan Thanh, Volume I v2.1, Chapter 1, spectral criterion.
-/
module
public import MixedScales
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Drift
open Mixed Finset

def rule : Form := ⟨2,1,1⟩
abbrev Greedy (a : Stream) := Run {rule} a

variable {a : Stream} {i j k n m d t x y p q r b N : ℕ}

theorem hole (h : Greedy a) (pos : 0<x) : ¬In a x ↔ ∃ i, 2*a i+a (i+1)=x := by
  constructor
  · intro no
    obtain ⟨f,mem,u,eq⟩ := h.witness pos no
    rw [Finset.mem_singleton] at mem
    subst f
    simp only [Form.val,rule,one_mul] at eq
    exact ⟨u,eq⟩
  · rintro ⟨u,eq⟩
    apply h.reject (Finset.mem_singleton_self rule) (by simp [Form.valid,rule])
    exact ⟨u,by simpa only [Form.val,rule,one_mul] using eq⟩

theorem isolated (h : Greedy a) (no : ¬In a x) : In a (x+1) := by
  by_cases zero : x=0
  · exact ⟨0,by rw [zero,h.start]⟩
  by_contra next
  obtain ⟨i,ei⟩ := (hole h (by omega)).mp no
  obtain ⟨j,ej⟩ := (hole h (by omega)).mp next
  have lt : i<j := by
    by_contra! le
    have := h.inc.monotone le
    have := h.inc.monotone (by omega : j+1 ≤ i+1)
    omega
  have := h.inc lt
  have := h.inc (by omega : i+1 < j+1)
  omega

theorem gap (h : Greedy a) (i : ℕ) : a (i+1)=a i+1 ∨ a (i+1)=a i+2 := by
  have hi (x : ℕ) (lt : a i<x) (inA : In a x) : a (i+1)≤x := by
    obtain ⟨j,rfl⟩ := inA
    exact h.inc.monotone (h.inc.lt_iff_lt.mp lt)
  have lt := h.inc (show i < i+1 by omega)
  by_cases next : In a (a i+1)
  · have := hi _ (by omega : a i<a i+1) next; omega
  · have := hi _ (by omega : a i<a i+1+1) (isolated h next); omega

theorem skip (h : Greedy a) (eq : a (i+1)=a i+2) : ¬In a (a i+1) := by
  rintro ⟨j,ej⟩
  have := h.inc.lt_iff_lt.mp (by omega : a i<a j)
  have := h.inc.lt_iff_lt.mp (by omega : a j<a (i+1))
  omega

theorem zero_digit (h : Greedy a) (pos : 0<n) : In a (3*n) := by
  by_contra no
  obtain ⟨i,eq⟩ := (hole h (by omega)).mp no
  rcases gap h i with v|v <;> omega

theorem one_digit (h : Greedy a) (n : ℕ) :
    In a (3*n+1) ↔ ¬(In a n ∧ In a (n+1)) := by
  constructor
  · rintro hx ⟨lo,hi⟩
    obtain ⟨i,l,r⟩ := h.next lo hi
    exact (hole h (by omega)).mpr ⟨i,by omega⟩ hx
  · intro no
    by_contra miss
    obtain ⟨i,eq⟩ := (hole h (by omega)).mp miss
    rcases gap h i with v|v
    · exact no ⟨⟨i,by omega⟩,⟨i+1,by omega⟩⟩
    · omega

theorem two_digit (h : Greedy a) (n : ℕ) : In a (3*n+2) ↔ In a (n+1) := by
  constructor
  · intro hx
    by_contra no
    have lo : In a n := by by_contra miss; exact no (isolated h miss)
    obtain ⟨i,rfl⟩ := lo
    rcases gap h i with v|v
    · exact no ⟨i+1,v⟩
    · exact (hole h (by omega)).mpr ⟨i,by omega⟩ hx
  · intro hi
    by_contra miss
    obtain ⟨i,eq⟩ := (hole h (by omega)).mp miss
    rcases gap h i with v|v
    · omega
    · rw [show n=a i by omega] at hi
      exact skip h v hi

open Classical in
noncomputable def bit (a : Stream) (x : ℕ) := if In a x then (1:ℕ) else 0

noncomputable def count (a : Stream) (x : ℕ) := ∑ i ∈ range x, bit a i

theorem step (a : Stream) (x : ℕ) : count a (x+1)=count a x+bit a x :=
  Finset.sum_range_succ _ _

theorem count_at (h : Greedy a) (i : ℕ) : count a (a i)=i := by
  induction i with
  | zero =>
    rw [h.start,step]
    simp [count,bit,h.no_zero]
  | succ i ih =>
    have yes : bit a (a i)=1 := ite_eq_left ⟨i,rfl⟩
    rcases gap h i with g|g
    · rw [g,step,yes,ih]
    · have no : bit a (a i+1)=0 := ite_eq_right (skip h g)
      rw [g,step,step,yes,no,ih,Nat.add_zero]

theorem index_at (h : Greedy a) (mem : In a x) : a (count a x)=x := by
  obtain ⟨i,rfl⟩ := mem
  rw [count_at h]

theorem triple (h : Greedy a) (pos : 0<n) :
    bit a (3*n)+bit a (3*n+1)+bit a (3*n+2)+bit a n=3 := by
  by_cases yes : In a n
  · by_cases next : In a (n+1) <;>
      simp [bit,zero_digit h pos,one_digit h,two_digit h,yes,next]
  · have next := isolated h yes
    simp [bit,zero_digit h pos,one_digit h,two_digit h,yes,next]

theorem count_triple (h : Greedy a) (pos : 0<n) :
    count a (3*n)+count a n+1=3*n := by
  induction n,pos using Nat.le_induction with
  | base =>
    have one : In a 1 := ⟨0,h.start⟩
    have two' : In a 2 := (two_digit h 0).mpr one
    change count a 3+count a 1+1=3
    rw [step a 2,step a 1,step a 0]
    simp [count,bit,h.no_zero,one,two']
  | succ n hn ih =>
    rw [show 3*(n+1)=3*n+1+1+1 by omega,step,step,step,step a n]
    have := triple h hn
    omega

/-- Two branches of the index recursion. -/
theorem indices (h : Greedy a) (i : ℕ) :
    a (i+6*a i)=9*a i ∧ a (i+6*a i+2)=9*a i+3 := by
  have pos : 0<a i := by have := h.low i; omega
  have l := count_triple h pos
  rw [count_at h] at l
  have r := count_triple h (show 0<3*a i by omega)
  have t := count_triple h (show 0<3*a i+1 by omega)
  rw [step a (3*a i),show bit a (3*a i)=1 from ite_eq_left (zero_digit h pos)] at t
  have b := index_at h (zero_digit h (show 0<3*a i by omega))
  have c := index_at h (zero_digit h (show 0<3*a i+1 by omega))
  rw [show count a (3*(3*a i))=i+6*a i by omega] at b
  rw [show count a (3*(3*a i+1))=i+6*a i+2 by omega] at c
  exact ⟨by omega,by omega⟩

theorem drift (h : Greedy a) (N k : ℕ) :
    ∃ i, N ≤ i ∧ 3*a i+4*N=4*i+3*a N+k := by
  induction k with
  | zero => exact ⟨N,le_rfl,by omega⟩
  | succ k ih =>
    obtain ⟨i,hi,e⟩ := ih
    have := (indices h i).2
    exact ⟨i+6*a i+2,by omega,by omega⟩

theorem no_affine (h : Greedy a) (s c K : ℝ) (N : ℕ) :
    ∃ i, N ≤ i ∧ K < |(a i:ℝ)-(s*i+c)| := by
  by_contra! bound
  have slope : 8-6*s=0 := by
    by_contra ne
    have pos := abs_pos.mpr ne
    obtain ⟨m,big⟩ := exists_nat_gt (2*K/|8-6*s|)
    let i := N+m
    have hi : N ≤ i := by unfold i; omega
    have lt : 2*K < (a i:ℝ)*|8-6*s| := by
      have im : m≤a i := by have := h.low i; unfold i at *; omega
      exact (div_lt_iff₀ pos).mp (big.trans_le (by exact_mod_cast im))
    have b := bound (i+6*a i) (by omega)
    rw [(indices h i).1] at b
    push_cast at b
    have u := abs_le.mp b
    have v := abs_le.mp (bound i hi)
    rcases le_total 0 (8-6*s) with e|e
    · rw [abs_of_nonneg e] at lt
      linarith
    · rw [abs_of_nonpos e] at lt
      linarith
  have se : s=4/3 := by linarith
  obtain ⟨k,gt⟩ := exists_nat_gt (6*K)
  obtain ⟨i,le,eq⟩ := drift h N k
  have r : 3*(a i:ℝ)+4*N=4*(i:ℝ)+3*(a N:ℝ)+k := by exact_mod_cast eq
  subst s
  have u := abs_le.mp (bound i le)
  have v := abs_le.mp (bound N le_rfl)
  linarith

/-- Same predicate on an interval from n-r to n+r+1.
    This covers symmetric as well as asymmetric finite windows. -/
def Agree (a : Stream) (r n m : ℕ) :=
  ∀ i, i≤2*r+1 → (In a (n-r+i) ↔ In a (m-r+i))

def Same (a : Stream) (n m : ℕ) := (In a n ↔ In a m) ∧ (In a (n+1) ↔ In a (m+1))

def Local (a : Stream) (N r : ℕ) (v : ℕ → ℂ) :=
  ∀ n m, N≤n → N≤m → Agree a r n m → v n=v m

def Eigen (N : ℕ) (v : ℕ → ℂ) (z : ℂ) :=
  ∀ n, N≤n → z*v n=v (3*n)+v (3*n+1)+v (3*n+2)

theorem output_equal (h : Greedy a) (hn : 0<n) (hm : 0<m)
    (eq : Same a n m) (lt : d<3) : In a (3*n+d) ↔ In a (3*m+d) := by
  rcases show d=0 ∨ d=1 ∨ d=2 by omega with rfl|rfl|rfl
  · exact iff_of_true (zero_digit h hn) (zero_digit h hm)
  · rw [one_digit h,one_digit h,eq.1,eq.2]
  · rw [two_digit h,two_digit h,eq.2]

theorem wider (h : Greedy a) (pos : 0<r) (hn : r<n) (hm : r<m)
    (eq : Agree a r n m) (lt : d<3) : Agree a (r+1) (3*n+d) (3*m+d) := by
  intro i hi
  let t := 3*r+d+i-(r+1)
  have low : t/3≤2*r := by unfold t; omega
  have pair : Same a (n-r+t/3) (m-r+t/3) := by
    refine ⟨eq _ (by omega),?_⟩
    rw [Nat.add_assoc,Nat.add_assoc (m-r)]
    exact eq _ (by omega)
  rw [show 3*n+d-(r+1)+i=3*(n-r+t/3)+t%3 by unfold t; omega,
      show 3*m+d-(r+1)+i=3*(m-r+t/3)+t%3 by unfold t; omega]
  exact output_equal h (by omega) (by omega) pair (by omega)

variable {v : ℕ → ℂ} {z : ℂ}

/-- For a nonzero eigenvalue larger windows can be contracted. -/
theorem shrink (h : Greedy a) (ev : Eigen N v z) (nz : z≠0) (large : r+1<N)
    (loc : Local a N (r+1) v) : Local a N 1 v := by
  induction r with
  | zero => exact loc
  | succ r ih =>
    apply ih (by omega)
    intro n m hn hm eq
    have child (d : ℕ) (lt : d<3) : v (3*n+d)=v (3*m+d) :=
      loc _ _ (by omega) (by omega) (wider h (by omega) (by omega) (by omega) eq lt)
    apply mul_left_cancel₀ nz
    have c : v (3*n)=v (3*m) := child 0 (by omega)
    rw [ev n hn,ev m hm,c,child 1 (by omega),child 2 (by omega)]

theorem four (h₁ : 0<n) (h₂ : 0<m)
    (left : In a (n-1) ↔ In a (m-1)) (center : In a n ↔ In a m)
    (right : In a (n+1) ↔ In a (m+1)) (last : In a (n+2) ↔ In a (m+2)) :
    Agree a 1 n m := by
  intro i hi
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl
  · exact left
  · rw [Nat.sub_add_cancel h₁,Nat.sub_add_cancel h₂]; exact center
  · rw [show n-1+2=n+1 by omega,show m-1+2=m+1 by omega]; exact right
  · rw [show n-1+3=n+2 by omega,show m-1+3=m+2 by omega]; exact last

def T (n : ℕ) := 3*n+2

theorem back (h : Greedy a) (pos : 0<n) : In a (3*n-1) ↔ In a n := by
  rw [show 3*n-1=3*(n-1)+2 by omega,two_digit h,Nat.sub_add_cancel pos]

theorem nextT (h : Greedy a) (n : ℕ) : In a (T n+1) := by
  rw [T,show 3*n+2+1=3*(n+1) by omega]
  exact zero_digit h (by omega)

theorem lastT (h : Greedy a) (n : ℕ) :
    In a (T n+2) ↔ ¬(In a (n+1) ∧ In a (n+2)) := by
  rw [T,show 3*n+2+2=3*(n+1)+1 by omega,one_digit h]

theorem sameT (h : Greedy a) (e : Same a n m) : Same a (T n) (T m) :=
  ⟨(two_digit h n).trans (e.2.trans (two_digit h m).symm),
    iff_of_true (nextT h n) (nextT h m)⟩

theorem difference (h : Greedy a) (pos : 0<N) (ev : Eigen N v z) (loc : Local a N 1 v)
    (hn : N≤n) (hm : N≤m) (e : Same a n m) :
    z*(v n-v m)=v (T n)-v (T m) := by
  have mid := (one_digit h n).trans
    ((not_congr (and_congr e.1 e.2)).trans (one_digit h m).symm)
  have right := (two_digit h n).trans (e.2.trans (two_digit h m).symm)
  have center := iff_of_true (zero_digit h (by omega : 0<n)) (zero_digit h (by omega : 0<m))
  have left := (back h (by omega : 0<n)).trans (e.1.trans (back h (by omega : 0<m)).symm)
  have a₀ := loc (3*n) (3*m) (by omega) (by omega) (four (by omega) (by omega) left center mid right)
  have a₁ := loc (3*n+1) (3*m+1) (by omega) (by omega)
    (four (by omega) (by omega) (by simpa only [Nat.add_sub_cancel] using center) mid right
      (iff_of_true (nextT h n) (nextT h m)))
  rw [mul_sub,ev n hn,ev m hm,a₀,a₁,T,T]
  ring

theorem pairT (h : Greedy a) (p : In a (n+1)) : Pair a (T n) :=
  ⟨(two_digit h n).mpr p,nextT h n⟩

theorem periodT (h : Greedy a) (p : Pair a n) :
    Agree a 1 (T (T (T n))) (T n) := by
  have a₁ := pairT h p.2
  have a₂ := pairT h a₁.2
  have a₃ := pairT h a₂.2
  have flip (m : ℕ) (ok : In a (m+1)) : In a (T m+2) ↔ ¬In a (m+2) := by
    simp only [lastT h,ok,true_and]
  refine four (by unfold T; omega) (by unfold T; omega) ?_ (iff_of_true a₃.1 a₁.1)
    (iff_of_true a₃.2 a₁.2) ?_
  · have miss (k : ℕ) (pk : Pair a k) : ¬In a (T k-1) := by
      rw [T,show 3*k+2-1=3*k+1 by omega,one_digit h,not_not]; exact pk
    exact iff_of_false (miss _ a₂) (miss _ p)
  · rw [flip _ a₂.2,flip _ a₁.2,not_not]

theorem collapse (h : Greedy a) (pos : 0<N) (ev : Eigen N v z) (loc : Local a N 1 v)
    (nz : z≠0) (unit : z^2≠1) (hn : N≤n) (hm : N≤m) (e : Same a n m) :
    v n=v m := by
  have big (i : ℕ) (b : N ≤ i) : N≤T i := by unfold T; omega
  have D := fun {i j : ℕ} (u : N ≤ i) (w : N≤j) (l : Same a i j) =>
    difference h pos ev loc u w l
  have down {i j : ℕ} (u : N ≤ i) (w : N≤j) (l : Same a i j)
      (eq : v (T i)=v (T j)) : v i=v j := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ nz
    rw [D u w l,eq,sub_self,mul_zero]
  have stop {i j : ℕ} (u : N ≤ i) (w : N≤j) (l : Same a i j)
      (pi : Pair a i) (pj : Pair a j) : v i=v j := by
    have a₁ := big i u
    have b₁ := big j w
    have eq₁ := sameT h l
    have eq : z^2*(v (T i)-v (T j))=1*(v (T i)-v (T j)) := by
      rw [sq,mul_assoc,D a₁ b₁ eq₁,D (big _ a₁) (big _ b₁) (sameT h eq₁),
        loc _ _ (big _ (big _ a₁)) a₁ (periodT h pi),
        loc _ _ (big _ (big _ b₁)) b₁ (periodT h pj),one_mul]
    apply down u w l
    exact sub_eq_zero.mp (by
      by_contra ne
      exact unit (mul_right_cancel₀ ne eq))
  exact down hn hm e (down (big _ hn) (big _ hm) (sameT h e)
    (stop (big _ (big _ hn)) (big _ (big _ hm)) (sameT h (sameT h e))
      (pairT h (nextT h n)) (pairT h (nextT h m))))

/-- Evaluate the three possible right pairs.  The two selected
    cases give permutations of the same three terms. -/
theorem spectrum (h : Greedy a) (large : r+1<N) (ev : Eigen N v z)
    (loc : Local a N (r+1) v) (nonzero : ∃ n, N≤n ∧ v n≠0) :
    z=3 ∨ z=0 ∨ z=1 ∨ z= -1 := by
  by_cases nz : z=0
  · exact .inr (.inl nz)
  by_cases root : z^2=1
  · have mul : (z-1)*(z+1)=0 := by linear_combination root
    rcases mul_eq_zero.mp mul with f|f
    · exact .inr (.inr (.inl (sub_eq_zero.mp f)))
    · exact .inr (.inr (.inr (by linear_combination f)))
  have L := shrink h ev nz large loc
  have val {i j : ℕ} (u : N ≤ i) (w : N≤j) (l : Same a i j) :=
    collapse h (by omega) ev L nz root u w l
  let x := T (T N)
  have hx : N≤x := by unfold x T; omega
  have a₀ : Pair a x := pairT h (nextT h N)
  have b₀ : In a (3*x) := zero_digit h (by omega)
  have c₀ : ¬In a (3*x+1) := by rw [one_digit h,not_not]; exact a₀
  have d₀ := (two_digit h x).mpr a₀.2
  let A := v x
  let B := v (3*x)
  let C := v (3*x+1)
  have aa (n : ℕ) (hn : N≤n) (yes : In a n) (yes' : In a (n+1)) : v n=A :=
    val hn hx ⟨iff_of_true yes a₀.1,iff_of_true yes' a₀.2⟩
  have bb (n : ℕ) (hn : N≤n) (yes : In a n) (no : ¬In a (n+1)) : v n=B :=
    val hn (by omega) ⟨iff_of_true yes b₀,iff_of_false no c₀⟩
  have cc (n : ℕ) (hn : N≤n) (no : ¬In a n) : v n=C :=
    val hn (by omega) ⟨iff_of_false no c₀,iff_of_true (isolated h no) d₀⟩
  have selected (n : ℕ) (hn : N≤n) (yes : In a n) : z*v n=B+C+A := by
    rw [ev n hn]
    have l := zero_digit h (by omega : 0<n)
    by_cases next : In a (n+1)
    · have k : ¬In a (3*n+1) := by rw [one_digit h,not_not]; exact ⟨yes,next⟩
      rw [bb _ (by omega) l k,cc _ (by omega) k,
        aa _ (by omega) ((two_digit h n).mpr next) (nextT h n)]
    · have k := (one_digit h n).mpr (fun bad => next bad.2)
      have no : ¬In a (3*n+2) := fun b => next ((two_digit h _).mp b)
      rw [aa _ (by omega) l k,bb _ (by omega) k no,cc _ (by omega) no]
      ring
  have unselected (n : ℕ) (hn : N≤n) (no : ¬In a n) : z*v n=A+A+A := by
    have l := zero_digit h (by omega : 0<n)
    have k := (one_digit h n).mpr (fun bad => no bad.1)
    have y := (two_digit h n).mpr (isolated h no)
    rw [ev n hn,aa _ (by omega) l k,aa _ (by omega) k y,aa _ (by omega) y (nextT h n)]
  have e : z*A=B+C+A := selected x hx a₀.1
  have f : z*B=B+C+A := selected _ (by omega) b₀
  have g : z*C=A+A+A := unselected _ (by omega) c₀
  have eq : B=A := mul_left_cancel₀ nz (f.trans e.symm)
  rw [eq] at e
  have az : A≠0 := by
    intro zer
    have cz : C=0 := by rw [zer] at e; simpa using e.symm
    obtain ⟨n,hn,ne⟩ := nonzero
    by_cases yes : In a n
    · by_cases next : In a (n+1)
      · exact ne ((aa n hn yes next).trans zer)
      · exact ne ((bb n hn yes next).trans (eq.trans zer))
    · exact ne ((cc n hn yes).trans cz)
  have pol : (z-3)*(z+1)*A=0 := by linear_combination z*e+g
  have p := (mul_eq_zero.mp pol).resolve_right az
  rcases mul_eq_zero.mp p with a₁|a₂
  · exact .inl (sub_eq_zero.mp a₁)
  · exact .inr (.inr (.inr (by linear_combination a₂)))

/-- The actual window on n-r,...,n+r+1 is a state in a finite type. -/
abbrev Word (r : ℕ) := Fin (2*r+2) → Bool

open Classical in
noncomputable def window (a : Stream) (r n : ℕ) : Word r :=
  fun i => decide (In a (n-r+i.val))

theorem window_eq : window a r n=window a r m ↔ Agree a r n m := by
  constructor
  · intro eq i hi
    have b := congrFun eq (⟨i,by omega⟩ : Fin (2*r+2))
    apply Bool.eq_iff_iff.mp at b
    simpa only [window,decide_eq_true_eq] using b
  · intro e
    funext j
    apply Bool.eq_iff_iff.mpr
    simpa only [window,decide_eq_true_eq] using e j.val (by omega)

theorem deterministic (h : Greedy a) (pos : 0<r) (hn : r<n) (hm : r<m)
    (same : window a r n=window a r m) (d : Fin 3) :
    window a r (3*n+d.val)=window a r (3*m+d.val) := by
  rw [window_eq] at same ⊢
  intro i hi
  have s := wider h pos hn hm same d.isLt (i+1) (by omega)
  rw [show 3*n+d.val-(r+1)+(i+1)=3*n+d.val-r+i by omega,
    show 3*m+d.val-(r+1)+(i+1)=3*m+d.val-r+i by omega] at s
  exact s

/-- Eigenvalues on reachable windows, written as functions on their
   occurrences. The matrix acts by summing over all three digits. -/
def IsValue (a : Stream) (N r : ℕ) (z : ℂ) :=
  ∃ v : ℕ → ℂ, Local a N r v ∧ Eigen N v z ∧ ∃ n, N≤n ∧ v n≠0

theorem perron (a : Stream) (r N : ℕ) : IsValue a N r 3 := by
  exact ⟨fun _ => 1,fun _ _ _ _ _ => rfl,fun _ _ => by norm_num,N,le_rfl,one_ne_zero⟩

open Classical in
noncomputable def test (a : Stream) (n : ℕ) : ℂ := if In a n then 1 else -3

theorem minus_one (h : Greedy a) (large : r<N) : IsValue a N r (-1) := by
  refine ⟨test a,?_,?_,N,le_rfl,?_⟩
  · intro n m hn hm eq
    have v := eq r (by omega)
    rw [Nat.sub_add_cancel (by omega : r≤n),Nat.sub_add_cancel (by omega : r≤m)] at v
    by_cases left : In a n
    · simp [test,left,v.mp left]
    · simp [test,left,mt v.mpr left]
  · intro n hn
    have zero := zero_digit h (by omega : 0<n)
    by_cases yes : In a n
    · by_cases next : In a (n+1) <;>
        norm_num [test,zero,one_digit h,two_digit h,yes,next]
    · have next := isolated h yes
      norm_num [test,zero,one_digit h,two_digit h,yes,next]
  · unfold test; split <;> norm_num

theorem spectral_counterexample :
    (∃! a, Greedy a) ∧
    ∀ a, Greedy a →
      (∀ s c K : ℝ, ∀ N : ℕ, ∃ i, N ≤ i ∧ K < |(a i:ℝ)-(s*i+c)|) ∧
      ∀ r N : ℕ, 0<r → r<N →
        Finite (Word r) ∧
        (∀ n m, N≤n → N≤m → window a r n=window a r m → ∀ d : Fin 3,
          window a r (3*n+d.val)=window a r (3*m+d.val)) ∧
        IsValue a N r 3 ∧ IsValue a N r (-1) ∧
        (∀ z : ℂ, IsValue a N r z → z=3 ∨ ‖z‖≤1) := by
  refine ⟨⟨build {rule},infinite _,fun _ h => h.unique (infinite _)⟩,?_⟩
  intro a h
  refine ⟨no_affine h,?_⟩
  intro r N pos large
  refine ⟨inferInstance,fun _ _ hn hm => deterministic h pos (by omega) (by omega),
    perron _ _ _,minus_one h large,?_⟩
  rintro z ⟨v,loc,ev,ne⟩
  cases r with
  | zero => omega
  | succ r =>
    rcases spectrum h large ev loc ne with e|e|e|e
    · exact .inl e
    · right; simp [e]
    · right; simp [e]
    · right; simp [e]

#print axioms indices
#print axioms drift
#print axioms no_affine
#print axioms deterministic
#print axioms spectrum
#print axioms minus_one
#print axioms spectral_counterexample
end Drift
