/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  First deviation from the block pattern for ascending Chebyshev
  vectors of degrees 4k and 4k+1, k positive. The formulas are
  from Hoang Xuan Thanh, Volume I, version 2.1, Chapter 6, Question 6.
  Actual terms start at 1. Indices and row/column numbers start at 0.
-/
module
public import ChebyshevBlocks

@[expose] public section
namespace Departure
open Finset
open Pivot (Form)
open Forward (Stream gap)
open HalfBlock (tail moment)
noncomputable section

variable {c : Form} {a b : Stream} {L D Y W Q B p q n m u v i j k d r : ℕ}

def plan (L D n : ℕ) := n+1+D*(n/L)
def col (c : Form) (u : ℕ) := 1-tail c u

structure Rows (c : Form) (L D : ℕ) : Prop where
  pos : 0 < D
  size : c.W+D=L
  weighted : moment c = -(D:ℤ)

theorem Rows.lp (s : Rows c L D) : 0 < L := by have := s.pos; have := s.size; omega
theorem Rows.width (s : Rows c L D) : c.W < L := by have := s.pos; have := s.size; omega

theorem inc (L D : ℕ) : StrictMono (plan L D) := by
  intro i j lt
  have : D*(i/L) ≤ D*(j/L) := Nat.mul_le_mul_left D (Nat.div_le_div_right lt.le)
  unfold plan
  omega

theorem adds (L D n : ℕ) : plan L D n + gap (plan L D) n = plan L D (n+1) :=
  Nat.add_sub_of_le (inc L D (Nat.lt_succ_self n)).le

theorem line (L D n : ℕ) : plan L D n = (L+D)*(n/L)+n%L+1 := by
  have := Nat.mod_add_div n L
  rw [plan,Nat.add_mul]
  omega

theorem at_row (pos : 0 < L) (D q : ℕ) (lt : u < L) :
    plan L D (L*q+u)=(L+D)*q+u+1 := by
  rw [plan,Nat.add_comm (L*q),Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt]
  ring

theorem membership (pos : 0 < L) (D n : ℕ) :
    (∃ i, plan L D i=n+1) ↔ n%(L+D)<L := by
  constructor
  · rintro ⟨i,eq⟩
    rw [line] at eq
    have lt := Nat.mod_lt i pos
    have e : n=(L+D)*(i/L)+i%L := by omega
    rw [e,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : i%L<L+D)]
    exact lt
  · intro lt
    refine ⟨L*(n/(L+D))+n%(L+D),?_⟩
    rw [at_row pos _ _ lt,Nat.add_comm ((L+D)*(n/(L+D))),Nat.mod_add_div]

theorem gap_row (pos : 0 < L) (D q : ℕ) (lt : u < L) :
    gap (plan L D) (L*q+u) = if u+1=L then D+1 else 1 := by
  have add := adds L D (L*q+u)
  rw [at_row pos D q lt] at add
  split
  next eq =>
    rw [Nat.add_assoc (L*q),eq,← Nat.mul_add_one L q,show L*(q+1)=L*(q+1)+0 by omega,
      at_row pos D _ pos,Nat.mul_add,Nat.mul_one] at add
    omega
  next ne =>
    rw [Nat.add_assoc (L*q),at_row pos D q (show u+1 < L by omega)] at add
    omega

theorem behind (pos : 0 < L) (within : i < L) (past : i < n) (D : ℕ) :
    (plan L D (n-(i+1)):ℤ) - plan L D n =
      -((i:ℤ)+1) - D*(if n%L ≤ i then 1 else 0 : ℤ) := by
  have eq := congrArg (fun x => D*x) (HalfBlock.divided pos within past)
  rw [Nat.mul_add] at eq
  unfold plan
  by_cases le : n%L ≤ i
  · rw [ite_eq_left le,Nat.mul_one] at eq
    rw [ite_eq_left le,mul_one]
    omega
  · rw [ite_eq_right le,Nat.mul_zero] at eq
    rw [ite_eq_right le,mul_zero]
    omega

theorem Rows.mark (s : Rows c L D) (enough : c.r ≤ n) :
    c.old (plan L D) n = (plan L D (n+1):ℤ)+D*col c ((n+1)%L) := by
  have add : (plan L D n:ℤ)+gap (plan L D) n=plan L D (n+1) := by
    exact_mod_cast adds L D n
  have h := c.centered (plan L D) n (gap (plan L D) n) (plan L D (n+1))
  rw [add,sub_self,mul_zero,zero_add] at h
  have f : c.old (plan L D) n-(plan L D (n+1):ℤ) =
      -moment c - D*tail c ((n+1)%L) := by
    rw [Form.old,h,moment,tail,Finset.mul_sum,← sum_neg_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    have ip : i < n+1 := by omega
    have eq := behind s.lp (lt.trans s.width) ip D
    rw [show n-i=n+1-(i+1) by omega,eq]
    split <;> ring
  rw [s.weighted] at f
  unfold col
  linarith

theorem Rows.end_mark (s : Rows c L D) (enough : c.r ≤ n)
    (eq : n+1=L*q+u) (lt : u < L) :
    c.old (plan L D) n = (((L+D)*q+u+1:ℕ):ℤ)+D*col c u := by
  rw [s.mark enough,eq,at_row s.lp D q lt,Nat.add_comm (L*q),
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

theorem Rows.cover (s : Rows c L D) (q : ℕ) (last : n+1=L) (pos : 0 < d)
    (small : d ≤ D) : c.Hit (plan L D) (L*q+n) d := by
  have sz : c.r+1+D=L := s.size
  let u := c.W+d-1
  have ueq : u=c.r+d := by unfold u Form.W; omega
  have w : c.W ≤ u := by unfold u; omega
  have lt : u < L := by omega
  let j := L*q+u-1
  have endpt : j+1=L*q+u := by unfold j; omega
  have en : c.r ≤ j := by omega
  refine ⟨j,en,by omega,?_⟩
  rw [s.end_mark en endpt lt,col,HalfBlock.tail_zero w,sub_zero,mul_one,
    at_row s.lp D q (show n < L by omega)]
  omega

theorem Rows.minimal (s : Rows c L D) (n d : ℕ) (ok : c.Allowed (plan L D) n d) :
    gap (plan L D) n ≤ d := by
  have pos := ok.1
  have sz : c.r+1+D=L := s.size
  let q := n/L
  let u := n%L
  have eq : L*q+u=n := (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  have lt : u < L := Nat.mod_lt n s.lp
  rw [← eq,gap_row s.lp D q lt]
  split
  next endrow =>
    by_contra! small
    apply (ok.2 (by omega)).1
    rw [← eq]
    exact s.cover q endrow pos (by omega)
  next => omega

def Safe (c : Form) (L D Y : ℕ) :=
  ∀ n i, c.r ≤ n → plan L D (n+1)<Y → plan L D i<Y →
    c.old (plan L D) n ≠ (plan L D i:ℤ)

theorem Safe.accepts (h : Safe c L D Y) (lt : plan L D (n+1)<Y) :
    c.Allowed (plan L D) n (gap (plan L D) n) := by
  have eq : (plan L D n:ℤ) + gap (plan L D) n = (plan L D (n+1):ℤ) := by
    exact_mod_cast adds L D n
  refine ⟨Nat.sub_pos_of_lt (inc L D (Nat.lt_succ_self n)),fun enough => ⟨?_,?_,?_⟩⟩
  · rintro ⟨j,hj,jl,hit⟩
    exact h j _ hj (lt_of_le_of_lt ((inc L D).monotone (by omega)) lt) lt (hit.trans eq)
  · rw [eq]
    exact h n _ enough lt lt
  · exact fun i le => h n i enough lt ((inc L D (by omega : i<n+1)).trans lt)

theorem allowed_same (c : Form) (eq : ∀ i ≤ n, a i=b i) (d : ℕ) :
    c.Allowed a n d ↔ c.Allowed b n d := by
  have same : Form.past a n=Form.past b n := by
    funext i
    unfold Form.past
    split
    · exact eq i (by assumption)
    · rfl
  rw [← Form.past_allowed, same, Form.past_allowed]

theorem Rows.before (s : Rows c L D) (safe : Safe c L D Y) (run : c.Run a)
    (lt : plan L D n<Y) : a n=plan L D n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [run.start]; simp [plan]
    | succ n =>
      have eq (i : ℕ) (le : i ≤ n) : a i=plan L D i := by
        have h : i < n+1 := by omega
        exact ih _ h ((inc L D h).trans lt)
      have one := run.least n _ ((allowed_same c eq _).mpr (safe.accepts lt))
      have two := s.minimal n _ ((allowed_same c eq _).mp (run.accepts n))
      rw [← run.add,← adds,eq n le_rfl,Nat.le_antisymm one two]

theorem old_same (c : Form) (eq : ∀ i ≤ n+1, a i=b i) : c.old a n=c.old b n := by
  rw [Form.old,Form.old,Form.value,Form.value,gap,gap,eq (n+1) le_rfl,eq n (by omega)]
  congr 1
  exact sum_congr rfl fun i _ => by rw [eq (n-i) (by omega)]


/-- The first difference concerns integer Y itself. The indicator
    at all positive integers below Y is part of the statement. -/
def First (a : Stream) (L D Y : ℕ) :=
  0<Y ∧ (Y-1)%(L+D)<L ∧ (∀ i, a i ≠ Y) ∧
    ∀ n, n+1<Y → ((∃ i, a i=n+1) ↔ n%(L+D)<L)

theorem Rows.collision (s : Rows c L D) (safe : Safe c L D Y) (run : c.Run a)
    (en : c.r ≤ n) (endpt : plan L D (n+1)=Y)
    (hit : c.old (plan L D) n=(plan L D i:ℤ)) (li : i ≤ n+1) : First a L D Y := by
  have eq (k : ℕ) (le : k ≤ n) : a k=plan L D k :=
    s.before safe run ((inc L D (by omega : k<n+1)).trans_eq endpt)
  have minGap := s.minimal n _ ((allowed_same c eq _).mp (run.accepts n))
  have lb := run.add n
  have old := eq n le_rfl
  have add := adds L D n
  have greater : Y < a (n+1) := by
    by_contra! le
    have full (k : ℕ) (lk : k ≤ n+1) : a k=plan L D k := by
      by_cases l : k ≤ n
      · exact eq k l
      rw [show k=n+1 by omega]
      omega
    apply run.disjoint en
    exact ⟨i,by rw [old_same c full,hit,full i li]⟩
  have pos : 0 < Y := by rw [← endpt,plan]; omega
  refine ⟨pos,(membership s.lp D _).mp ⟨n+1,by omega⟩,?_,?_⟩
  · intro k
    rcases lt_or_ge k (n+1) with lo | hi
    · have := inc L D lo
      rw [eq k (by omega)]
      omega
    · have := run.inc.monotone hi
      omega
  · intro m small
    rw [← membership s.lp]
    constructor
    · rintro ⟨k,hk⟩
      have low : k ≤ n := by
        by_contra! more
        have := run.inc.monotone (show n+1 ≤ k by omega)
        omega
      exact ⟨k,(eq k low).symm.trans hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,(s.before safe run (hk.trans_lt small)).trans hk⟩

/-- A certificate isolating a collision in the last two columns
    of the crossing windows. -/
structure Cut (c : Form) (L D Q B Y : ℕ) : Prop extends Rows c L D where
  two : 2 ≤ c.W
  qp : 0 < Q
  target : Y=(L+D)*Q+(c.W-2)+1
  boundary : ∀ u, c.W-2 ≤ u → u<c.W → col c u = -(B:ℤ)
  reach : (Q=1 ∧ B=0) ∨ (D*B<Y ∧ Y ≤ D*B+L)
  remote : ∀ u, u+2<c.W → (Y:ℤ) ≤ D*|col c u|

theorem Rows.inner (s : Rows c L D) (en : c.r ≤ n) (outside : c.W ≤ (n+1)%L) (i : ℕ) :
    c.old (plan L D) n ≠ (plan L D i:ℤ) := by
  intro eq
  rw [s.mark en,col,HalfBlock.tail_zero outside,sub_zero,mul_one] at eq
  have h := (membership s.lp D (plan L D (n+1)+D-1)).mp ⟨i,by unfold plan at *; omega⟩
  rw [line] at h
  have lt := Nat.mod_lt (n+1) s.lp
  have sz := s.size
  let u := (n+1)%L
  have e : (L+D)*((n+1)/L)+u+1+D-1=(u+D)+(L+D)*((n+1)/L) := by omega
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold u; omega : u+D<L+D)] at h
  unfold u at h
  omega


theorem Cut.safe (e : Cut c L D Q B Y) : Safe c L D Y := by
  intro n i en small earlier eq
  let q := (n+1)/L
  let u := (n+1)%L
  have ul : u < L := Nat.mod_lt _ e.lp
  have row : L*q+u=n+1 := (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  have val : plan L D (n+1)=(L+D)*q+u+1 := line _ _ _
  have pos : 0 < plan L D i := by unfold plan; omega
  have size := e.size
  by_cases inside : c.W ≤ u
  · exact e.inner en inside i eq
  have bound : c.r+1 ≤ n+1 := by omega
  have pw : 0 < q := by
    by_contra! z
    rw [show q=0 from Nat.le_antisymm z (Nat.zero_le _),Nat.mul_zero] at row
    change ¬ c.r+1 ≤ u at inside
    omega
  rw [e.mark en] at eq
  by_cases far : u+2<c.W
  · have high := e.remote u far
    have diff : (D:ℤ)*col c u=(plan L D i:ℤ)-plan L D (n+1) := by
      change (plan L D (n+1):ℤ)+D*col c u=_ at eq
      omega
    rw [← abs_of_nonneg (Int.natCast_nonneg D),← abs_mul,diff] at high
    have vpos : 0 < plan L D (n+1) := by unfold plan; omega
    exact (not_lt.mpr high) (abs_lt.mpr ⟨by omega,by omega⟩)
  have w := e.two
  have y := e.target
  have low : c.W-2 ≤ u := by omega
  have lt : q<Q := by
    by_contra! le
    have := Nat.mul_le_mul_left (L+D) le
    omega
  rcases e.reach with ⟨x,_⟩ | ⟨_,cap⟩
  · omega
  have prev := Nat.mul_le_mul_left (L+D) (show q+1 ≤ Q by omega)
  rw [Nat.mul_add,Nat.mul_one] at prev
  have := e.pos
  have smallVal : plan L D (n+1) ≤ D*B := by omega
  rw [e.boundary u low (by omega),mul_neg,← Nat.cast_mul] at eq
  omega

theorem Cut.first (e : Cut c L D Q B Y) (run : c.Run a) : First a L D Y := by
  let u := c.W-2
  let n := L*Q+u-1
  have w := e.two
  have width := e.width
  have lt : u<c.W := by unfold u; omega
  have big := Nat.le_mul_of_pos_right L e.qp
  have endpt : n+1=L*Q+u := by unfold n; omega
  have en : c.r ≤ n := by change c.r+1<L at width; omega
  have val : plan L D (n+1)=Y := by
    rw [endpt,at_row e.lp _ _ (lt.trans width)]
    exact e.target.symm
  have mark := e.end_mark en endpt (lt.trans width)
  rw [e.boundary u le_rfl lt,mul_neg,← Nat.cast_mul] at mark
  have f : c.old (plan L D) n=(Y:ℤ)-↑(D*B) := by
    rw [mark,e.target]; rfl
  rcases e.reach with ⟨_,zero⟩ | ⟨lo,hi⟩
  · exact e.collision e.safe run en val (i:=n+1) (by rw [f,val,zero]; simp) le_rfl
  let i := Y-D*B-1
  have il : i<L := by unfold i; omega
  have h : plan L D i=Y-D*B := by
    rw [plan,Nat.div_eq_of_lt il,Nat.mul_zero]
    unfold i; omega
  exact e.collision e.safe run en val (i:=i) (by rw [f,h]; omega) (by omega)


/- Identities for the actual first-kind polynomials in mathlib. -/
open Polynomial Polynomial.Chebyshev

def A (j k : ℕ) : ℤ := (T ℤ j).coeff k

theorem coeff_at_origin (j k : ℕ) :
    (derivative^[k] (T ℤ j)).eval 0 = (k.factorial:ℤ)*A j k := by
  rw [← coeff_zero_eq_eval_zero,coeff_iterate_derivative,Nat.zero_add,
    Nat.descFactorial_self,nsmul_eq_mul]
  rfl

theorem recurrence (j k : ℕ) :
    ((k:ℤ)+1)*(k+2)*A j (k+2) = -((j:ℤ)^2-(k:ℤ)^2)*A j k := by
  have h := iterate_derivative_T_eval_zero_recurrence (R:=ℤ) j k
  rw [coeff_at_origin,coeff_at_origin,Nat.factorial_succ,Nat.factorial_succ] at h
  push_cast at h
  have nz : (k.factorial:ℤ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  apply mul_left_cancel₀ nz
  linear_combination h

theorem top (j : ℕ) : A j j = (2:ℤ)^(j-1) := by
  have eq := leadingCoeff_T ℤ j
  rw [Polynomial.leadingCoeff,HalfBlock.cheb_degree] at eq
  simpa [A] using eq

theorem at_one (j : ℕ) : A j 1 = (j:ℤ)*(U ℤ ((j:ℤ)-1)).eval 0 := by
  have h := coeff_at_origin j 1
  rw [Function.iterate_one,T_derivative_eq_U,eval_mul] at h
  simpa using h.symm

/-- The offset r is the number of missing low coefficients. -/
structure Degree (j r : ℕ) : Prop where
  offset : r ≤ 1
  large : r+4 ≤ j
  rem : 4 ∣ j-r

theorem Degree.parity (g : Degree j r) : ∃ m : ℕ, j=4*m+r := by
  obtain ⟨m,e⟩ := g.rem
  have := g.large
  exact ⟨m,by omega⟩

theorem Degree.zero (g : Degree j r) (low : i < r) : A j i = 0 := by
  have := g.offset
  rw [show i=0 by omega,A,coeff_zero_eq_eval_zero]
  obtain ⟨m,h⟩ := g.parity
  exact T_eval_zero_of_odd ℤ ⟨2*m,by omega⟩

theorem Degree.start (g : Degree j r) :
    (r=0 ∧ A j r = 1) ∨ (r=1 ∧ A j r = (j:ℤ)) := by
  have := g.offset
  rcases Nat.eq_or_lt_of_le this with one | zero
  · right
    refine ⟨one,?_⟩
    obtain ⟨m,h⟩ := g.parity
    rw [one,at_one,show (j:ℤ)-1=2*(2*(m:ℤ)) by omega,U_eval_two_mul_zero,
      Int.negOnePow_two_mul]
    simp
  · left
    have r0 : r=0 := by omega
    refine ⟨r0,?_⟩
    rw [r0]
    exact HalfBlock.cheb_constant (by simpa [r0] using g.rem)


theorem opposite_parity (le : u ≤ j) (odd : u%2=1) : A j (j-u)=0 := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    have lo : j-u < j := by omega
    have eq := recurrence j (j-u)
    have prev : A j (j-u+2)=0 := by
      by_cases two : 2 ≤ u
      · rw [show j-u+2=j-(u-2) by omega]
        exact ih _ (by omega) (by omega) (by omega)
      · exact coeff_eq_zero_of_natDegree_lt (by rw [HalfBlock.cheb_degree]; omega)
    rw [prev,mul_zero,eq_comm] at eq
    have high : ((j-u:ℕ):ℤ)^2 < (j:ℤ)^2 := by
      have l : ((j-u:ℕ):ℤ) < (j:ℤ) := by omega
      have h := Int.natCast_nonneg (j-u)
      nlinarith
    exact (mul_eq_zero.mp eq).resolve_left (neg_ne_zero.mpr (ne_of_gt (sub_pos.mpr high)))

theorem Degree.reflect (g : Degree j r) (f : ℕ → ℤ) :
    A j j*f 0+(∑ i ∈ range (j-r), A j (j-1-i)*f (i+1)) =
      ∑ k ∈ range (j+1), A j k*f (j-k) := by
  rw [← sum_range_reflect _ (j+1),sum_range_succ',Nat.add_sub_cancel,Nat.sub_zero,
    Nat.sub_self,add_comm]
  congr 1
  calc
    _ = ∑ i ∈ range j, A j (j-1-i)*f (i+1) := by
      apply sum_subset (range_mono (by omega))
      intro i hi outside
      simp only [mem_range] at hi outside
      rw [g.zero (i:=j-1-i) (by omega),zero_mul]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show j-(j-(i+1))=i+1 by omega,show j-(i+1)=j-1-i by omega]

theorem total (j : ℕ) : ∑ i ∈ range (j+1), A j i = 1 := by
  have h := T_eval_one ℤ j
  rw [eval_eq_sum_range,HalfBlock.cheb_degree] at h
  simpa [A] using h

theorem derivative_one (j : ℕ) :
    ∑ i ∈ range (j+1), A j i*(i:ℤ)=(j:ℤ)^2 := by
  have h := derivative_T_eval_one (R:=ℤ) j
  rw [derivative_eval,sum_over_range _ (by simp),HalfBlock.cheb_degree] at h
  simpa [A] using h

theorem Degree.index (g : Degree j r) : 0<j-r := by have := g.large; omega

def Degree.asc (g : Degree j r) : Form where
  r := j-r-1
  t := A j j
  w i := A j (j-1-i)
  active := by rw [top]; positivity
  total := by
    rw [Nat.sub_add_cancel g.index]
    simpa [total] using g.reflect (fun _ => 1)

theorem Degree.width (g : Degree j r) : g.asc.W=j-r := Nat.sub_add_cancel g.index

theorem Degree.weighted (g : Degree j r) :
    moment g.asc=(j:ℤ)-(j:ℤ)^2 := by
  have eq := g.reflect (fun i => (i:ℤ))
  simp only [Nat.cast_zero,mul_zero,zero_add,Nat.cast_add,Nat.cast_one] at eq
  rw [moment,g.width]
  refine eq.trans ?_
  calc
    _ = ∑ k ∈ range (j+1), (A j k*(j:ℤ)-A j k*(k:ℤ)) := by
      apply sum_congr rfl
      intro k hk
      have := mem_range.mp hk
      rw [Nat.cast_sub (by omega : k ≤ j),mul_sub]
    _ = _ := by rw [sum_sub_distrib,← sum_mul,total,one_mul,derivative_one]

theorem Degree.exists_run (g : Degree j r) : ∃ a, g.asc.Run a := by
  have ne : g.asc.t ≠ 1 := by
    change A j j ≠ 1
    rw [top]
    have := g.large
    exact ne_of_gt (one_lt_pow₀ (by norm_num) (by omega))
  exact ⟨_,g.asc.infinite ne⟩


theorem Degree.w4 (g : Degree j r) : 4 ≤ g.asc.W := by
  rw [g.width]; have := g.large; omega

theorem Degree.even (g : Degree j r) : g.asc.W%2=0 := by
  rw [g.width]
  obtain ⟨m,e⟩ := g.parity
  omega

theorem col_zero (c : Form) : col c 0 = c.t := by
  have := c.total
  simp only [col,tail,Nat.zero_le,↓reduceIte,Form.W]
  omega

theorem Degree.next (g : Degree j r) (lt : u < g.asc.W) :
    col g.asc (u+1) = col g.asc u + A j (j-(u+1)) := by
  have c : g.asc.w u = A j (j-(u+1)) := by
    change A j (j-1-u) = _
    rw [show j-1-u=j-(u+1) by omega]
  rw [col,col,HalfBlock.tail_step lt,c]
  ring

theorem Degree.flat (g : Degree j r) (lt : u < g.asc.W) (even : u%2=0) :
    col g.asc (u+1) = col g.asc u := by
  rw [g.next lt]
  rw [g.width] at lt
  rw [opposite_parity (by omega : u+1 ≤ j) (by omega),add_zero]

theorem Degree.two_step (g : Degree j r) (le : u+2 ≤ g.asc.W) (even : u%2=0) :
    col g.asc (u+2) = col g.asc u + A j (j-(u+2)) := by
  rw [g.next (show u+1<g.asc.W by omega),g.flat (by omega) even]

theorem Degree.end_pair (g : Degree j r) (lo : g.asc.W-2 ≤ u) (lt : u < g.asc.W) :
    col g.asc u=1-A j r := by
  have w := g.w4
  have ev := g.even
  have e := g.next (show g.asc.W-1<g.asc.W by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤g.asc.W),col,HalfBlock.tail_zero le_rfl] at e
  have eq : j-g.asc.W=r := by rw [g.width]; have := g.large; omega
  rw [eq] at e
  have same := g.flat (show g.asc.W-2<g.asc.W by omega) (by omega)
  rw [show g.asc.W-2+1=g.asc.W-1 by omega] at same
  rcases eq_or_lt_of_le lo with ueq | le
  · rw [← ueq]; omega
  · rw [show u=g.asc.W-1 by omega]; omega


/- A short invariant for alternating sums. With signed last
   summand x and partial sum y, keep both margins at least j. -/
def Margin (j : ℕ) (x y : ℤ) :=
  ((j:ℤ) ≤ y ∧ y+j ≤ x) ∨ (x+j ≤ y ∧ y ≤ -(j:ℤ))

theorem Margin.next {x y z a b : ℤ} (h : Margin j x y) (bp : 0<b)
    (le : b ≤ a) (ratio : b*z= -a*x) : Margin j z (y+z) := by
  rcases h with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · have bound : z ≤ -x := by
      apply le_of_mul_le_mul_left _ bp
      rw [ratio]
      nlinarith [mul_le_mul_of_nonneg_right le (by omega : 0 ≤ x)]
    right; omega
  · have bound : -x ≤ z := by
      apply le_of_mul_le_mul_left _ bp
      rw [ratio]
      nlinarith [mul_le_mul_of_nonneg_right le (by omega : 0 ≤ -x)]
    left; omega

theorem Margin.large {x y : ℤ} (h : Margin j x y) : (j:ℤ) ≤ |y| := by
  rcases h with h | h
  · exact h.1.trans (le_abs_self _)
  · exact (show (j:ℤ) ≤ -y by omega).trans (neg_le_abs _)

def num (j k : ℕ) := (j:ℤ)^2-(k:ℤ)^2
def den (k : ℕ) := ((k:ℤ)+1)*(k+2)

theorem den_pos (k : ℕ) : 0 < den k := by unfold den; positivity
theorem num_pos (lt : k < j) : 0 < num j k := by
  unfold num
  have l : (k:ℤ) < (j:ℤ) := by omega
  nlinarith [Int.natCast_nonneg k]

theorem ratio_up (j k : ℕ) : den k*A j (k+2) = -num j k*A j k :=
  recurrence _ _

theorem ratio_down (j k : ℕ) : num j k*A j k = -den k*A j (k+2) := by
  have h := ratio_up j k
  rw [neg_mul] at h ⊢
  omega

theorem num_anti (j : ℕ) (le : m ≤ n) : num j n ≤ num j m := by
  unfold num
  have h : (m:ℤ) ≤ (n:ℤ) := by omega
  nlinarith [Int.natCast_nonneg m]

theorem den_mono (le : m ≤ n) : den m ≤ den n := by
  unfold den
  have h : (m:ℤ) ≤ (n:ℤ) := by omega
  nlinarith [Int.natCast_nonneg m]

theorem top_large (h : 1 ≤ j) : (j:ℤ) ≤ A j j := by
  rw [top]
  induction j, h using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [show j+1-1=j-1+1 by omega,pow_succ]
    omega

theorem second_top (h : 2 ≤ j) : 4*A j (j-2) = -(j:ℤ)*A j j := by
  have eq := recurrence j (j-2)
  rw [Nat.sub_add_cancel h,Nat.cast_sub h] at eq
  push_cast at eq
  apply mul_left_cancel₀ (show (j:ℤ)-1 ≠ 0 by omega)
  linear_combination eq

theorem top_margin (h : 6 ≤ j) :
    Margin j (A j (j-2)) (A j j+A j (j-2)) := by
  have big : 2*(j:ℤ) ≤ A j j := by
    rw [top]
    induction j, h using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [show j+1-1=j-1+1 by omega,pow_succ]
      omega
  have := second_top (show 2 ≤ j by omega)
  have mul := mul_le_mul_of_nonneg_right (show 6 ≤ (j:ℤ) by omega) (show 0 ≤ A j j by omega)
  right
  constructor
  · omega
  · linarith


/-- Sum downwards from the leading term while this increases
    the absolute values of the summands. -/
theorem Degree.high (g : Degree j r) (room : u+2 < g.asc.W) (two : 2 ≤ u) (ev : u%2=0)
    (side : num j (j-(u+2)) ≤ den (j-(u+2))) :
    Margin j (A j (j-u)) (col g.asc u) := by
  have w := g.width
  have parity := g.even
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases first : u=2
    · subst u
      rw [g.two_step (u:=0) (by omega) (by omega),col_zero]
      exact top_margin (by omega)
    have p : 2 ≤ u-2 := by omega
    have le : num j (j-u) ≤ den (j-u) :=
      (num_anti j (show j-(u+2) ≤ j-u by omega)).trans
        (side.trans (den_mono (by omega)))
    have prev := ih (u-2) (by omega) (by omega) p (by omega) (by rwa [Nat.sub_add_cancel two])
    rw [show j-(u-2)=j-u+2 by omega] at prev
    have step := g.two_step (u:=u-2) (by omega) (by omega)
    rw [Nat.sub_add_cancel two] at step
    rw [step]
    exact prev.next (num_pos (by omega : j-u<j)) le (ratio_down j _)

theorem Degree.first_low (g : Degree j r) : A j (r+2) ≤ -2*(j:ℤ) := by
  have large := g.large
  have h := recurrence j r
  rcases g.start with ⟨rfl,h0⟩ | ⟨rfl,h1⟩
  · rw [h0] at h
    norm_num at h
    have big : 4 ≤ (j:ℤ) := by omega
    nlinarith
  · rw [h1] at h
    norm_num at h
    have big : 5 ≤ (j:ℤ) := by omega
    have sq : 25 ≤ (j:ℤ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right sq (Int.natCast_nonneg j)]

theorem Degree.low_once (g : Degree j r) :
    col g.asc (g.asc.W-4) = 1-A j r-A j (r+2) := by
  have := g.w4
  have step := g.two_step (u:=g.asc.W-4) (by omega) (by have := g.even; omega)
  have endpt := g.end_pair (u:=g.asc.W-2) le_rfl (by omega)
  rw [show g.asc.W-4+2=g.asc.W-2 by omega,endpt,
    show j-(g.asc.W-2)=r+2 by have := g.width; omega] at step
  omega

theorem Degree.low_large (g : Degree j r) : (j:ℤ) ≤ col g.asc (g.asc.W-4) := by
  rw [g.low_once]
  have := g.first_low
  rcases g.start with ⟨_,h⟩ | ⟨_,h⟩ <;> omega

theorem Degree.low_margin (g : Degree j r) (wide : 6 ≤ g.asc.W) :
    Margin j (A j (r+4)) (-col g.asc (g.asc.W-6)) := by
  have w := g.width
  have step := g.two_step (u:=g.asc.W-6) (by omega) (by have := g.even; omega)
  rw [show g.asc.W-6+2=g.asc.W-4 by omega,show j-(g.asc.W-4)=r+4 by omega] at step
  have left := g.first_low
  have pd := den_pos (r+2)
  have ratio := ratio_up j (r+2)
  have scale : 2*den (r+2) ≤ num j (r+2) := by
    unfold den num
    rcases g.start with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · have : 6 ≤ (j:ℤ) := by omega
      push_cast
      nlinarith
    · have : 7 ≤ (j:ℤ) := by omega
      push_cast
      nlinarith
  have large : -2*A j (r+2) ≤ A j (r+4) := by
    apply le_of_mul_le_mul_left _ pd
    rw [ratio]
    nlinarith [mul_le_mul_of_nonneg_right scale (by omega : 0 ≤ -A j (r+2))]
  left
  have := g.low_large
  have := g.low_once
  rcases g.start with ⟨_,h⟩ | ⟨_,h⟩ <;> constructor <;> omega


/-- At the other end, subtract the excluded sum from the known
    total 1 and work upwards in degree. -/
theorem Degree.low (g : Degree j r) (room : u+6 ≤ g.asc.W) (ev : u%2=0)
    (side : den (j-(u+2)) ≤ num j (j-(u+2))) :
    Margin j (A j (j-(u+2))) (-col g.asc u) := by
  have w := g.width
  have parity := g.even
  generalize cnt : g.asc.W-u=m
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    by_cases first : u+6=g.asc.W
    · rw [show j-(u+2)=r+4 by omega,show u=g.asc.W-6 by omega]
      exact g.low_margin (by omega)
    have ord : j-(u+2+2) ≤ j-(u+2) := by omega
    have le : den (j-(u+2+2)) ≤ num j (j-(u+2+2)) :=
      (den_mono ord).trans (side.trans (num_anti j ord))
    have prev := ih (g.asc.W-(u+2)) (by omega) (u:=u+2) (by omega) (by omega) le rfl
    have rstep := ratio_up j (j-(u+2+2))
    rw [show j-(u+2+2)+2=j-(u+2) by omega] at rstep
    have next := prev.next (den_pos _) le rstep
    rw [g.two_step (u:=u) (by omega) ev,show -(col g.asc u+A j (j-(u+2)))+A j (j-(u+2))= -col g.asc u by ring] at next
    exact next

theorem Degree.remote_even (g : Degree j r) (room : u+2 < g.asc.W) (ev : u%2=0) :
    (j:ℤ) ≤ |col g.asc u| := by
  have parity := g.even
  have w := g.width
  by_cases fst : u=0
  · rw [fst,col_zero]
    exact (top_large (by omega : 1 ≤ j)).trans (le_abs_self _)
  by_cases last : u+4=g.asc.W
  · rw [show u=g.asc.W-4 by omega]
    exact g.low_large.trans (le_abs_self _)
  rcases le_total (num j (j-(u+2))) (den (j-(u+2))) with hi | lo
  · exact (g.high room (by omega) ev hi).large
  · simpa only [abs_neg] using (g.low (by omega) ev lo).large

theorem Degree.remote (g : Degree j r) (room : u+2 < g.asc.W) :
    (j:ℤ) ≤ |col g.asc u| := by
  by_cases ev : u%2=0
  · exact g.remote_even room ev
  have flat := g.flat (u:=u-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤u)] at flat
  rw [flat]
  exact g.remote_even (by omega) (by omega)


/- Assemble the two first-deviation formulas. -/
theorem Degree.rows (g : Degree j r) : Rows g.asc (j^2-r) (j*(j-1)) := by
  have big := g.large
  have sq := Nat.le_mul_of_pos_right j (show 0 < j by omega)
  have h : j*(j-1)+j=j*j := by rw [← Nat.mul_add_one,Nat.sub_add_cancel (by omega : 1 ≤ j)]
  refine ⟨Nat.mul_pos (by omega) (by omega),?_,?_⟩
  · rw [g.width,pow_two]; omega
  · rw [g.weighted,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]; ring

theorem Degree.cut (g : Degree j r) (qp : 0<Q)
    (endA : A j r = (B:ℤ)+1)
    (target : Y=(j^2-r+j*(j-1))*Q+(g.asc.W-2)+1)
    (reach : (Q=1 ∧ B=0) ∨ (j*(j-1)*B<Y ∧ Y ≤ j*(j-1)*B+(j^2-r)))
    (far : Y ≤ j*(j-1)*j) :
    Cut g.asc (j^2-r) (j*(j-1)) Q B Y := by
  refine ⟨g.rows,by have := g.w4; omega,qp,target,?_,reach,?_⟩
  · intro u lo lt
    rw [g.end_pair lo lt,endA]; ring
  · intro u left
    have sm : (Y:ℤ) ≤ (↑(j*(j-1)):ℤ)*j := by exact_mod_cast far
    exact sm.trans (mul_le_mul_of_nonneg_left (g.remote left) (Int.natCast_nonneg _))

theorem Degree.even_cut (g : Degree j 0) :
    Cut g.asc (j^2) (j*(j-1)) 1 0 (2*j^2-1) := by
  have big := g.large
  have sq := Nat.le_mul_of_pos_right j (show 0 < j by omega)
  have h : j*(j-1)+j=j*j := by rw [← Nat.mul_add_one,Nat.sub_add_cancel (by omega : 1 ≤ j)]
  apply g.cut (Q:=1) (B:=0) (by omega)
  · rcases g.start with ⟨_,v⟩ | ⟨bad,_⟩ <;> omega
  · rw [g.width,pow_two,Nat.mul_one]
    omega
  · exact .inl ⟨rfl,rfl⟩
  · have l := Nat.mul_le_mul_left (j*j) (show 2 ≤ j-1 by omega)
    rw [show j*(j-1)*j=j*j*(j-1) by ring,pow_two]
    omega

def cubic (j : ℕ) := (2*j^3+2*j-(3*j^2+3))/2

theorem Degree.cubic_eq (g : Degree j 1) :
    cubic j=(j^2-1+j*(j-1))*((j-1)/2)+(j-2) ∧
    2*cubic j+3*j^2+3=2*j^3+2*j := by
  obtain ⟨k,h⟩ := g.parity
  have p : 2*j^3+2*j = 3*j^2+3+2*((j^2-1+j*(j-1))*((j-1)/2)+(j-2)) := by
    have big := g.large
    have ne : 1 ≤ j := by omega
    have sq := Nat.le_mul_of_pos_right j (show 0 < j by omega)
    have : 2*((j^2-1+j*(j-1))*((j-1)/2))=(j^2-1+j*(j-1))*(j-1) := by
      rw [mul_left_comm,show 2*((j-1)/2)=j-1 by omega]
    rw [Nat.mul_add 2 ((j^2-1+j*(j-1))*((j-1)/2)),this]
    have largeSq : 1 ≤ j^2 := by rw [pow_two]; omega
    zify [ne,largeSq,show 2 ≤ j by omega]
    ring
  unfold cubic
  omega


theorem Degree.odd_cut (g : Degree j 1) :
    Cut g.asc (j^2-1) (j*(j-1)) ((j-1)/2) (j-1) (cubic j) := by
  have big := g.large
  have base : 5 ≤ j := by omega
  have le := Nat.le_mul_of_pos_right j (show 0<j by omega)
  have sq : j ≤ j^2 := by rw [pow_two]; exact le
  have h := g.cubic_eq.2
  have f : 2*(j*(j-1)*(j-1))+j^2=2*cubic j+3 := by
    zify [show 1 ≤ j by omega] at h ⊢
    linarith
  apply g.cut (Q:=(j-1)/2) (B:=j-1) (by omega)
  · rcases g.start with ⟨bad,_⟩ | ⟨_,v⟩ <;> omega
  · rw [g.width,g.cubic_eq.1]
    omega
  · exact .inr (by constructor <;> omega)
  · have shift : j*(j-1)*j=j*(j-1)*(j-1)+j*(j-1) := by
      rw [← Nat.mul_add_one,Nat.sub_add_cancel (show 1 ≤ j by omega)]
    have half : j*(j-1)+j=j^2 := by
      rw [← Nat.mul_add_one,Nat.sub_add_cancel (show 1 ≤ j by omega),pow_two]
    have two : 2*j ≤ j^2 := by
      rw [pow_two,Nat.mul_comm 2]
      exact Nat.mul_le_mul_left j (by omega)
    omega

theorem fourth (j : ℕ) (large : 4 ≤ j) (mult : 4 ∣ j) :
    let g : Degree j 0 := ⟨by omega,large,mult⟩
    (∃ a, g.asc.Run a) ∧
    ∀ a, g.asc.Run a → First a (j^2) (j*(j-1)) (2*j^2-1) := by
  have g : Degree j 0 := ⟨by omega,large,mult⟩
  exact ⟨g.exists_run,fun _ h => g.even_cut.first h⟩

theorem fourth_plus_one (j : ℕ) (large : 5 ≤ j) (mult : 4 ∣ j-1) :
    let g : Degree j 1 := ⟨by omega,large,mult⟩
    (∃ a, g.asc.Run a) ∧
    ∀ a, g.asc.Run a → First a (j^2-1) (j*(j-1)) (cubic j) := by
  have g : Degree j 1 := ⟨by omega,large,mult⟩
  exact ⟨g.exists_run,fun _ h => g.odd_cut.first h⟩

#print axioms Rows.mark
#print axioms Rows.collision
#print axioms Cut.first
#print axioms recurrence
#print axioms Degree.weighted
#print axioms Degree.remote
#print axioms Degree.cubic_eq
#print axioms fourth
#print axioms fourth_plus_one

end
end Departure

