/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The next two crossing columns in ascending Chebyshev vectors.
  Exact fourth- and fifth-degree families and a lower bound in
  the complementary cases. Hoang Xuan Thanh, Volume I, version 2.1,
  Chapter 6, Question 6. Convention as in ChebyshevExit.
-/
module
public import ChebyshevExit

@[expose] public section
namespace Later
open Finset
open Pivot (Form)
open Forward (Stream gap)
open Polynomial Polynomial.Chebyshev
open HalfBlock (tail moment)
open Departure
noncomputable section

variable {c : Form} {a : Stream} {L D Y W Q B p q n m u v i j k d r H K E : ℕ}

structure Late (j r : ℕ) : Prop where
  offset : r ≤ 1
  large : r+10 ≤ j
  rem : 4 ∣ j-r-2

theorem Late.parity (g : Late j r) : ∃ m : ℕ, j=4*m+2+r := by
  obtain ⟨m,e⟩ := g.rem
  have := g.large
  exact ⟨m,by omega⟩

theorem Late.zero (g : Late j r) (low : i < r) : Departure.A j i = 0 := by
  have := g.offset
  rw [show i=0 by omega,A,coeff_zero_eq_eval_zero]
  obtain ⟨m,h⟩ := g.parity
  exact T_eval_zero_of_odd ℤ ⟨2*m+1,by omega⟩

theorem Late.start (g : Late j r) :
    (r=0 ∧ A j r = -1) ∨ (r=1 ∧ A j r = -(j:ℤ)) := by
  have := g.offset
  obtain ⟨m,h⟩ := g.parity
  rcases Nat.eq_or_lt_of_le this with one | zero
  · right
    refine ⟨one,?_⟩
    rw [one,at_one,show (j:ℤ)-1=2*(2*(m:ℤ)+1) by omega,U_eval_two_mul_zero,
      Int.negOnePow_two_mul_add_one]
    simp
  · left
    have r0 : r=0 := by omega
    refine ⟨r0,?_⟩
    rw [r0,A,coeff_zero_eq_eval_zero,show (j:ℤ)=2*(2*(m:ℤ)+1) by omega,T_eval_two_mul_zero,
      Int.negOnePow_two_mul_add_one]
    rfl

theorem Late.reflect (g : Late j r) (f : ℕ → ℤ) :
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

theorem Late.index (g : Late j r) : 0<j-r := by have := g.large; omega

def Late.asc (g : Late j r) : Form where
  r := j-r-1
  t := A j j
  w i := A j (j-1-i)
  active := by rw [top]; positivity
  total := by
    rw [Nat.sub_add_cancel g.index]
    simpa [total] using g.reflect (fun _ => 1)

theorem Late.width (g : Late j r) : g.asc.W=j-r := Nat.sub_add_cancel g.index

theorem Late.weighted (g : Late j r) :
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

theorem Late.exists_run (g : Late j r) : ∃ a, g.asc.Run a := by
  have ne : g.asc.t ≠ 1 := by
    change A j j ≠ 1
    rw [top]
    have := g.large
    exact ne_of_gt (one_lt_pow₀ (by norm_num) (by omega))
  exact ⟨_,g.asc.infinite ne⟩


theorem Late.w4 (g : Late j r) : 4 ≤ g.asc.W := by
  rw [g.width]; have := g.large; omega

theorem Late.even (g : Late j r) : g.asc.W%2=0 := by
  rw [g.width]
  obtain ⟨m,e⟩ := g.parity
  omega

theorem Late.next (g : Late j r) (lt : u < g.asc.W) :
    col g.asc (u+1) = col g.asc u + A j (j-(u+1)) := by
  have c : g.asc.w u = A j (j-(u+1)) := by
    change A j (j-1-u) = _
    rw [show j-1-u=j-(u+1) by omega]
  rw [col,col,HalfBlock.tail_step lt,c]
  ring

theorem Late.flat (g : Late j r) (lt : u < g.asc.W) (even : u%2=0) :
    col g.asc (u+1) = col g.asc u := by
  rw [g.next lt]
  rw [g.width] at lt
  rw [opposite_parity (by omega : u+1 ≤ j) (by omega),add_zero]

theorem Late.two_step (g : Late j r) (le : u+2 ≤ g.asc.W) (even : u%2=0) :
    col g.asc (u+2) = col g.asc u + A j (j-(u+2)) := by
  rw [g.next (show u+1<g.asc.W by omega),g.flat (by omega) even]

theorem Late.end_pair (g : Late j r) (lo : g.asc.W-2 ≤ u) (lt : u < g.asc.W) :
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

theorem Late.low_once (g : Late j r) :
    col g.asc (g.asc.W-4) = 1-A j r-A j (r+2) := by
  have := g.w4
  have step := g.two_step (u:=g.asc.W-4) (by omega) (by have := g.even; omega)
  have endpt := g.end_pair (u:=g.asc.W-2) le_rfl (by omega)
  rw [show g.asc.W-4+2=g.asc.W-2 by omega,endpt,
    show j-(g.asc.W-2)=r+2 by have := g.width; omega] at step
  omega

theorem Late.rows (g : Late j r) : Rows g.asc (j^2-r) (j*(j-1)) := by
  have big := g.large
  have sq := Nat.le_mul_of_pos_right j (show 0 < j by omega)
  have h : j*(j-1)+j=j*j := by rw [← Nat.mul_add_one,Nat.sub_add_cancel (by omega : 1 ≤ j)]
  refine ⟨Nat.mul_pos (by omega) (by omega),?_,?_⟩
  · rw [g.width,pow_two]; omega
  · rw [g.weighted,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]; ring

def height (j r : ℕ) := (1-A j r).toNat
def amount (j r : ℕ) := (A j (r+2)+A j r-1).toNat
def reserve (j r : ℕ) :=
  min (2^(j-1)) ((-A j (r+4)-amount j r).toNat)

theorem Late.wide (g : Late j r) : 10 ≤ g.asc.W := by
  rw [g.width]; have := g.large; omega

theorem Late.height_val (g : Late j r) :
    (height j r:ℤ)=1-A j r ∧ 2 ≤ height j r ∧ height j r ≤ j+r ∧ height j r%2=0 := by
  have := g.large
  obtain ⟨m,e⟩ := g.parity
  unfold height
  rcases g.start with ⟨rfl,t⟩ | ⟨rfl,t⟩ <;> omega

theorem Late.low_val (g : Late j r) :
    (r=0 ∧ 2*A j (r+2)=(j:ℤ)^2) ∨
    (r=1 ∧ 6*A j (r+2)=(j:ℤ)*((j:ℤ)^2-1)) := by
  have h := recurrence j r
  rcases g.start with ⟨rfl,v⟩ | ⟨rfl,v⟩
  · left
    rw [v] at h
    norm_num at h
    exact ⟨rfl,by linarith⟩
  · right
    rw [v] at h
    norm_num at h
    exact ⟨rfl,by linarith⟩

theorem Late.low_range (g : Late j r) :
    (j:ℤ)+2 ≤ A j (r+2) ∧ 6*A j (r+2) ≤ (j:ℤ)^3 := by
  have big : 10 ≤ (j:ℤ) := by have := g.large; omega
  have sq : 100 ≤ (j:ℤ)^2 := by nlinarith
  rcases g.low_val with ⟨_,h⟩ | ⟨_,h⟩
  · constructor
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg (j:ℤ))]
  · constructor
    · nlinarith [mul_le_mul_of_nonneg_right sq (Int.natCast_nonneg j)]
    · linarith

theorem Late.amount_val (g : Late j r) :
    (amount j r:ℤ)=A j (r+2)+A j r-1 ∧ 0 < amount j r ∧
    (amount j r:ℤ) ≤ A j (r+2) := by
  have := g.low_range.1
  have := g.height_val
  have := g.offset
  unfold amount
  omega

theorem Late.fourth (g : Late j r) : A j (r+4) ≤ -4*A j (r+2) := by
  have pd := den_pos (r+2)
  have ratio := ratio_up j (r+2)
  have scale : 4*den (r+2) ≤ num j (r+2) := by
    unfold den num
    have big : 10 ≤ (j:ℤ) := by have := g.large; omega
    rcases g.start with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> push_cast <;> nlinarith
  apply le_of_mul_le_mul_left _ pd
  rw [ratio]
  have := g.low_range
  nlinarith [mul_le_mul_of_nonneg_right scale (by omega : 0 ≤ A j (r+2))]

theorem Late.sixth (g : Late j r) : -2*A j (r+4) ≤ A j (r+6) := by
  have pd := den_pos (r+4)
  have ratio := ratio_up j (r+4)
  have scale : 2*den (r+4) ≤ num j (r+4) := by
    unfold den num
    have big := g.large
    rcases g.start with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · have : 10 ≤ (j:ℤ) := by omega
      push_cast
      nlinarith
    · have : 11 ≤ (j:ℤ) := by omega
      push_cast
      nlinarith
  apply le_of_mul_le_mul_left _ pd
  rw [ratio]
  have := g.low_range
  have := g.fourth
  nlinarith [mul_le_mul_of_nonneg_right scale (by omega : 0 ≤ -A j (r+4))]

theorem cube_bound (h : 10 ≤ j) : (j:ℤ)^3 ≤ 2*2^(j-1) := by
  induction j, h using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [show j+1-1=j-1+1 by omega,pow_succ (2:ℤ) (j-1)]
    push_cast
    have big : 10 ≤ (j:ℤ) := by omega
    nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg (j:ℤ))]

theorem Late.reserve_val (g : Late j r) :
    3*amount j r ≤ reserve j r ∧ (reserve j r:ℤ) ≤ A j j ∧
    (reserve j r:ℤ) ≤ -A j (r+4)-amount j r := by
  have cap := cube_bound (show 10 ≤ j by have := g.large; omega)
  have := g.low_range
  have := g.fourth
  have := g.amount_val
  rw [top]
  have eq : (2:ℤ)^(j-1)=((2^(j-1):ℕ):ℤ) := by push_cast; rfl
  rw [eq] at cap ⊢
  unfold reserve
  omega


theorem Late.second_pair (g : Late j r) (lo : g.asc.W-4 ≤ u) (hi : u+2<g.asc.W) :
    col g.asc u= -(amount j r:ℤ) := by
  have w := g.wide
  have ev := g.even
  have val := g.amount_val.1
  have eq := g.low_once
  have pair := g.flat (u:=g.asc.W-4) (by omega) (by omega)
  rcases eq_or_lt_of_le lo with h | h
  · rw [← h]; omega
  · rw [show u=g.asc.W-4+1 by omega,pair]; omega

theorem Late.top_margin (g : Late j r) :
    Margin (reserve j r) (A j (j-2)) (A j j+A j (j-2)) := by
  have h := g.large
  have big := g.reserve_val.2.1
  have two := second_top (show 2 ≤ j by omega)
  have mul := mul_le_mul_of_nonneg_right (show 8 ≤ (j:ℤ) by omega) (show 0 ≤ A j j by omega)
  right
  constructor
  · omega
  · linarith
theorem Late.high (g : Late j r) (room : u+2 < g.asc.W) (two : 2 ≤ u) (ev : u%2=0)
    (side : num j (j-(u+2)) ≤ den (j-(u+2))) :
    Margin (reserve j r) (A j (j-u)) (col g.asc u) := by
  have w := g.width
  have parity := g.even
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases first : u=2
    · subst u
      rw [g.two_step (u:=0) (by omega) (by omega),col_zero]
      exact g.top_margin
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

theorem Late.col_six (g : Late j r) :
    col g.asc (g.asc.W-6) = -A j (r+4)-amount j r := by
  have w := g.wide
  have step := g.two_step (u:=g.asc.W-6) (by omega) (by have := g.even; omega)
  rw [show g.asc.W-6+2=g.asc.W-4 by omega,
    show j-(g.asc.W-4)=r+4 by have := g.width; omega,
    g.second_pair le_rfl (by omega)] at step
  omega

theorem Late.low_margin (g : Late j r) :
    Margin (reserve j r) (A j (r+6)) (-col g.asc (g.asc.W-8)) := by
  have w := g.wide
  have step := g.two_step (u:=g.asc.W-8) (by omega) (by have := g.even; omega)
  rw [show g.asc.W-8+2=g.asc.W-6 by omega,
    show j-(g.asc.W-6)=r+6 by have := g.width; omega,g.col_six] at step
  have := g.sixth
  have := g.reserve_val.2.2
  left
  constructor <;> omega

theorem Late.low (g : Late j r) (room : u+8 ≤ g.asc.W) (ev : u%2=0)
    (side : den (j-(u+2)) ≤ num j (j-(u+2))) :
    Margin (reserve j r) (A j (j-(u+2))) (-col g.asc u) := by
  have w := g.width
  have parity := g.even
  generalize cnt : g.asc.W-u=m
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    by_cases first : u+8=g.asc.W
    · rw [show j-(u+2)=r+6 by omega,show u=g.asc.W-8 by omega]
      exact g.low_margin
    have ord : j-(u+2+2) ≤ j-(u+2) := by omega
    have le : den (j-(u+2+2)) ≤ num j (j-(u+2+2)) :=
      (den_mono ord).trans (side.trans (num_anti j ord))
    have prev := ih (g.asc.W-(u+2)) (by omega) (u:=u+2) (by omega) (by omega) le rfl
    have rstep := ratio_up j (j-(u+2+2))
    rw [show j-(u+2+2)+2=j-(u+2) by omega] at rstep
    have next := prev.next (den_pos _) le rstep
    rw [g.two_step (u:=u) (by omega) ev,show -(col g.asc u+A j (j-(u+2)))+A j (j-(u+2))= -col g.asc u by ring] at next
    exact next

theorem Late.remote_even (g : Late j r) (room : u+4 < g.asc.W) (ev : u%2=0) :
    (reserve j r:ℤ) ≤ |col g.asc u| := by
  have parity := g.even
  have w := g.width
  by_cases fst : u=0
  · rw [fst,col_zero]
    exact g.reserve_val.2.1.trans (le_abs_self _)
  by_cases last : u+6=g.asc.W
  · rw [show u=g.asc.W-6 by omega,g.col_six]
    exact g.reserve_val.2.2.trans (le_abs_self _)
  rcases le_total (num j (j-(u+2))) (den (j-(u+2))) with hi | lo
  · exact (g.high (by omega) (by omega) ev hi).large
  · simpa only [abs_neg] using (g.low (by omega) ev lo).large

theorem Late.remote (g : Late j r) (room : u+4 < g.asc.W) :
    (reserve j r:ℤ) ≤ |col g.asc u| := by
  by_cases ev : u%2=0
  · exact g.remote_even room ev
  have flat := g.flat (u:=u-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤u)] at flat
  rw [flat]
  exact g.remote_even (by omega) (by omega)


/- The arithmetic deciding whether the second pair can collide. -/

def R (m B : ℕ) := (m*B)%(2*m-1)
def Qrow (m B : ℕ) := B-(m*B)/(2*m-1)

theorem divide (mm : 2 ≤ m) (bp : 0 < B) :
    0<Qrow m B ∧ R m B<2*m-1 ∧
    (2*m-1)*Qrow m B=(m-1)*B+R m B := by
  have small := (Nat.div_lt_iff_lt_mul (by omega : 0<2*m-1)).mpr
    (show m*B<B*(2*m-1) by
      rw [Nat.mul_comm B]; exact Nat.mul_lt_mul_of_pos_right (by omega) bp)
  have bound := Nat.mod_lt (m*B) (show 0<2*m-1 by omega)
  have sum := Nat.mod_add_div (m*B) (2*m-1)
  have id : (2*m-1)*B=m*B+(m-1)*B := by rw [← Nat.add_mul,show 2*m-1=m+(m-1) by omega]
  unfold Qrow R
  refine ⟨by omega,bound,?_⟩
  rw [Nat.mul_sub,id]
  omega

theorem identify (mm : 2 ≤ m) (bp : 0 < B)
    (lt : E<2*m-1) (eq : (2*m-1)*Q=(m-1)*B+E) : Qrow m B=Q ∧ R m B=E := by
  obtain ⟨_,lt',eq'⟩ := divide mm bp
  have same : Qrow m B=Q := by
    rcases lt_trichotomy (Qrow m B) Q with lo | e | hi
    · have h := Nat.mul_le_mul_left (2*m-1) (show Qrow m B+1 ≤ Q by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
    · exact e
    · have h := Nat.mul_le_mul_left (2*m-1) (show Q+1 ≤ Qrow m B by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
  rw [same] at eq'
  exact ⟨same,by omega⟩

structure Pattern (c : Form) (L D m H B K : ℕ) : Prop extends Rows c L D where
  wide : 4 ≤ c.W
  mm : 2 ≤ m
  gap : D=(m-1)*c.W
  ht : 2 ≤ H ∧ H ≤ m ∧ H%2=0
  bp : 0 < B
  more : 3*B ≤ K
  edge : ∀ u, c.W-2 ≤ u → u<c.W → col c u = (H:ℤ)
  pair : ∀ u, c.W-4 ≤ u → u+2<c.W → col c u = -(B:ℤ)
  remote : ∀ u, u+4<c.W → (K:ℤ) ≤ |col c u|

theorem Late.pattern (g : Late j r) :
    Pattern g.asc (j^2-r) (j*(j-1)) (j+r) (height j r) (amount j r) (reserve j r) := by
  have := g.large
  refine ⟨g.rows,by have := g.wide; omega,by omega,?_,g.height_val.2,g.amount_val.2.1,
    g.reserve_val.1,?_,fun _ lo hi => g.second_pair lo hi,fun _ room => g.remote room⟩
  · rw [g.width]
    rcases g.start with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rw [add_zero,Nat.sub_zero,Nat.mul_comm]
    · rw [Nat.add_sub_cancel]
  · exact fun _ lo hi => (g.end_pair lo hi).trans g.height_val.1.symm

theorem Pattern.full (p : Pattern c L D m H B K) : L=m*c.W := by
  have := p.size
  have := p.mm
  calc
    L = c.W+D := p.size.symm
    _ = _ := by rw [p.gap,Nat.add_comm,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ m)]

theorem Pattern.span (p : Pattern c L D m H B K) : L+D=(2*m-1)*c.W := by
  have := p.mm
  rw [p.full,p.gap,← Nat.add_mul,show m+(m-1)=2*m-1 by omega]

theorem Pattern.balance (p : Pattern c L D m H B K) :
    (L+D)*Qrow m B=D*B+R m B*c.W := by
  obtain ⟨_,_,eq⟩ := divide p.mm p.bp
  rw [p.span,p.gap,Nat.mul_right_comm _ c.W (Qrow m B),eq,Nat.add_mul]
  ring

theorem Pattern.short (p : Pattern c L D m H B K) : L ≤ 2*D := by
  have le := Nat.le_mul_of_pos_left c.W (show 0<m-1 by have := p.mm; omega)
  rw [← p.gap] at le
  have := p.size
  omega


/-- A point in the gap of any row, even allowing signed row numbers,
    cannot coincide with a selected position of the proposed pattern. -/
theorem in_gap (pos : 0<L) {M : ℕ} (span : M=L+D)
    (z : ℤ) (lo : L ≤ v) (hi : v < M) (i : ℕ) :
    M*z+v+1 ≠ (plan L D i:ℤ) := by
  intro eq
  rw [line,← span,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at eq
  have lt := Nat.mod_lt i pos
  have diff : (M:ℤ)*(z-↑(i/L))=(↑(i%L):ℤ)-v := by linarith
  by_cases neg : z < ↑(i/L)
  · have := mul_le_mul_of_nonneg_left (show z-↑(i/L) ≤ -1 by omega) (Int.natCast_nonneg M)
    rw [mul_neg_one] at this
    omega
  · have := mul_nonneg (Int.natCast_nonneg M) (show 0 ≤ z-↑(i/L) by omega)
    omega

theorem Pattern.edge_safe (p : Pattern c L D m H B K) (q i : ℕ) (lt : u<c.W) :
    (↑((L+D)*q+u+1):ℤ)+D*H ≠ (plan L D i:ℤ) := by
  let h := H/2
  have hh : h*2=H := by unfold h; have := p.ht; omega
  have hp : 1 ≤ h := by have := p.ht; omega
  have hl : h ≤ m-1 := by have := p.mm; have := p.ht; omega
  have le := Nat.mul_le_mul_right c.W hl
  rw [← p.gap] at le
  have more := Nat.le_mul_of_pos_left c.W hp
  let v := L+D-h*c.W+u
  have lo : L ≤ v := by unfold v; omega
  have hi : v < L+D := by unfold v; omega
  have sub : (↑v:ℤ)=L+D-(h:ℤ)*c.W+u := by
    unfold v
    rw [Nat.cast_add,Nat.cast_sub (by omega : h*c.W ≤ L+D),Nat.cast_add,Nat.cast_mul]
  have sz : (L:ℤ)=c.W+D := by exact_mod_cast p.size.symm
  have h2 : (H:ℤ)=h*2 := by omega
  have eq : (↑((L+D)*q+u+1):ℤ)+D*H=(↑(L+D):ℤ)*((q:ℤ)+h-1)+v+1 := by
    rw [sub,h2]
    push_cast
    rw [sz]; ring
  rw [eq]
  exact in_gap p.lp rfl _ lo hi i

theorem Pattern.pair_mark (p : Pattern c L D m H B K) (q u : ℕ) :
    (↑((L+D)*q+u+1):ℤ)+D*(-(B:ℤ))=
      (↑(L+D):ℤ)*((q:ℤ)-Qrow m B)+↑(R m B*c.W+u)+1 := by
  rw [mul_sub,← Nat.cast_mul,← Nat.cast_mul,p.balance]
  push_cast
  ring

theorem Pattern.pair_safe (p : Pattern c L D m H B K) (large : m ≤ R m B)
    (q i : ℕ) (lt : u<c.W) :
    (↑((L+D)*q+u+1):ℤ)+D*(-(B:ℤ)) ≠ (plan L D i:ℤ) := by
  have lo := Nat.mul_le_mul_right c.W large
  rw [← p.full] at lo
  have hi := Nat.mul_le_mul_right c.W (show R m B+1 ≤ 2*m-1 from (divide p.mm p.bp).2.1)
  rw [Nat.add_mul,Nat.one_mul,← p.span] at hi
  rw [p.pair_mark]
  exact in_gap p.lp rfl _ (by omega) (by omega) i


def target (L D W m B : ℕ) := (L+D)*Qrow m B+(W-4)+1

theorem Pattern.lands (p : Pattern c L D m H B K) (low : R m B < m) :
    D*B < target L D c.W m B ∧ target L D c.W m B ≤ D*B+L := by
  have hi := Nat.mul_le_mul_right c.W (show R m B+1 ≤ m from low)
  rw [Nat.add_mul,Nat.one_mul,← p.full] at hi
  unfold target
  rw [p.balance]
  have := p.wide
  omega

theorem Pattern.safe (p : Pattern c L D m H B K) (bound : Y ≤ D*K)
    (whenLow : R m B<m → Y ≤ target L D c.W m B) : Safe c L D Y := by
  intro n i en small earlier eq
  let q := (n+1)/L
  let u := (n+1)%L
  have ul : u < L := Nat.mod_lt _ p.lp
  have row : L*q+u=n+1 := (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  have val : plan L D (n+1)=(L+D)*q+u+1 := line _ _ _
  have ip : 0 < plan L D i := by unfold plan; omega
  by_cases inside : c.W ≤ u
  · exact p.inner en inside i eq
  rw [p.mark en] at eq
  by_cases far : u+4<c.W
  · have high : (Y:ℤ) ≤ D*|col c u| :=
      le_trans (show (Y:ℤ) ≤ (D:ℤ)*K by exact_mod_cast bound)
        (mul_le_mul_of_nonneg_left (p.remote _ far) (Int.natCast_nonneg _))
    have diff : (D:ℤ)*col c u=(plan L D i:ℤ)-plan L D (n+1) := by
      change (plan L D (n+1):ℤ)+D*col c u=_ at eq
      omega
    rw [← abs_of_nonneg (Int.natCast_nonneg D),← abs_mul,diff] at high
    have vpos : 0 < plan L D (n+1) := by unfold plan; omega
    exact (not_lt.mpr high) (abs_lt.mpr ⟨by omega,by omega⟩)
  have w := p.wide
  change (plan L D (n+1):ℤ)+D*col c u=_ at eq
  rw [val] at eq
  by_cases edge : c.W-2 ≤ u
  · rw [p.edge u edge (by omega)] at eq
    exact p.edge_safe q i (by omega) eq
  rw [p.pair u (by omega) (by omega)] at eq
  rcases lt_or_ge (R m B) m with lt | large
  · have lim := whenLow lt
    have hi := (p.lands lt).2
    unfold target at lim hi
    have past : q < Qrow m B := by
      by_contra! le
      have := Nat.mul_le_mul_left (L+D) le
      omega
    have prev := Nat.mul_le_mul_left (L+D) (show q+1 ≤ Qrow m B from past)
    rw [Nat.mul_add,Nat.mul_one] at prev
    have := p.pos
    have smallVal : (L+D)*q+u+1 ≤ D*B := by omega
    rw [mul_neg,← Nat.cast_mul] at eq
    omega
  · exact p.pair_safe large q i (by omega) eq

theorem Pattern.first (p : Pattern c L D m H B K) (low : R m B<m) (run : c.Run a) :
    First a L D (target L D c.W m B) := by
  have ⟨lo,hi⟩ := p.lands low
  have ub : target L D c.W m B ≤ D*K := by
    have h := Nat.mul_le_mul_left D p.more
    rw [show D*(3*B)=3*(D*B) by ring] at h
    have := Nat.le_mul_of_pos_right D p.bp
    have := p.short
    omega
  have safe := p.safe ub (fun _ => le_rfl)
  let q := Qrow m B
  let u := c.W-4
  let n := L*q+u-1
  have w := p.wide
  have width := p.width
  have lt : u<c.W := by unfold u; omega
  have big := Nat.le_mul_of_pos_right L (show 0 < q from (divide p.mm p.bp).1)
  have endpt : n+1=L*q+u := by unfold n; omega
  have en : c.r ≤ n := by change c.r+1<L at width; omega
  have val : plan L D (n+1)=target L D c.W m B := by
    rw [endpt,at_row p.lp _ _ (lt.trans width)]
    rfl
  have mark := p.end_mark en endpt (lt.trans width)
  rw [p.pair u le_rfl (by unfold u; omega),mul_neg,← Nat.cast_mul] at mark
  let Y := target L D c.W m B
  have f : c.old (plan L D) n=(Y:ℤ)-↑(D*B) := mark
  let i := Y-D*B-1
  have il : i<L := by unfold i Y; omega
  have h : plan L D i=Y-D*B := by
    rw [plan,Nat.div_eq_of_lt il,Nat.mul_zero]
    unfold i Y; omega
  exact p.collision safe run en val (i:=i) (by rw [f,h]; unfold Y; omega) (by omega)


def Agree (a : Stream) (L D Y : ℕ) :=
  ∀ n, n+1<Y → ((∃ i, a i=n+1) ↔ n%(L+D)<L)

theorem safe_agree (s : Rows c L D) (safe : Safe c L D Y) (run : c.Run a) :
    Agree a L D Y := by
  have before (i : ℕ) (lt : a i < Y) : a i=plan L D i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero => rw [run.start]; simp [plan]
      | succ i =>
        have eq (k : ℕ) (le : k ≤ i) : a k=plan L D k := by
          have h : k < i+1 := by omega
          exact ih _ h ((run.inc h).trans lt)
        have minGap := s.minimal i _ ((allowed_same c eq _).mp (run.accepts i))
        have bound := run.add i
        have prev := eq i le_rfl
        have step := adds L D i
        exact s.before safe run (by omega)
  intro n small
  rw [← membership s.lp]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,(before i (h.trans_lt small)).symm.trans h⟩
  · rintro ⟨i,h⟩
    exact ⟨i,(s.before safe run (h.trans_lt small)).trans h⟩

theorem Pattern.waits (p : Pattern c L D m H B K) (large : m ≤ R m B) (run : c.Run a) :
    Agree a L D (D*K) := by
  exact safe_agree p.toRows (p.safe le_rfl (fun _ => by omega)) run

/-- All remaining degrees at least ten, with a threshold determined
    by one ordinary remainder and the first three coefficients. -/
theorem Late.dichotomy (g : Late j r) :
    let m := j+r
    let L := j^2-r
    let D := j*(j-1)
    let B := amount j r
    (∃ a, g.asc.Run a) ∧ 3*B ≤ reserve j r ∧
    ∀ a, g.asc.Run a →
      (R m B < m → First a L D (target L D g.asc.W m B)) ∧
      (m ≤ R m B → Agree a L D (D*reserve j r)) :=
  ⟨g.exists_run,g.reserve_val.1,
    fun _ run => ⟨fun h => g.pattern.first h run,fun h => g.pattern.waits h run⟩⟩

/- The even case becomes a closed quartic. -/
theorem even_amount (g : Late j 0) : 2*amount j 0+4=j^2 := by
  have v := g.amount_val
  have a : A j 0 = -1 := g.start.resolve_right (by rintro ⟨e,_⟩; omega) |>.2
  have b : 2*A j (0+2) = (j:ℤ)^2 := g.low_val.resolve_right (by rintro ⟨e,_⟩; omega) |>.2
  zify
  omega

theorem eight_two (k : ℕ) (pos : 0<k) : Late (8*k+2) 0 := by
  refine ⟨by omega,by omega,2*k,by omega⟩

theorem eight_six (k : ℕ) (pos : 0<k) : Late (8*k+6) 0 := by
  refine ⟨by omega,by omega,2*k+1,by omega⟩

theorem quartic_row (k : ℕ) (pos : 0<k) :
    let j := 8*k+2
    Qrow j (amount j 0)=16*k^2+7*k ∧ R j (amount j 0)=5*k := by
  have g := eight_two k pos
  have h := even_amount g
  have a : amount (8*k+2) 0=32*k^2+16*k := by
    rw [show (8*k+2)^2=2*(32*k^2+16*k)+4 by ring] at h
    omega
  apply identify (by omega) g.amount_val.2.1 (by omega)
  rw [a,show 2*(8*k+2)-1=16*k+3 by omega,show 8*k+2-1=8*k+1 by omega]
  ring

theorem even_later_row (k : ℕ) (pos : 0<k) :
    let j := 8*k+6
    Qrow j (amount j 0)=16*k^2+23*k+8 ∧ R j (amount j 0)=13*k+8 := by
  have g := eight_six k pos
  have h := even_amount g
  have a : amount (8*k+6) 0=32*k^2+48*k+16 := by
    rw [show (8*k+6)^2=2*(32*k^2+48*k+16)+4 by ring] at h
    omega
  apply identify (by omega) g.amount_val.2.1 (by omega)
  rw [a,show 2*(8*k+6)-1=16*k+11 by omega,show 8*k+6-1=8*k+5 by omega]
  ring

theorem quartic (k : ℕ) (pos : 0<k) :
    let j := 8*k+2
    let g := eight_two k pos
    let Y := j*(2*j-1)*(16*k^2+7*k)+(j-3)
    (∃ a, g.asc.Run a) ∧ ∀ a, g.asc.Run a → First a (j^2) (j*(j-1)) Y := by
  let j := 8*k+2
  have g := eight_two k pos
  obtain ⟨q,e⟩ := quartic_row k pos
  have h := g.large
  have low : R j (amount j 0)<j := by unfold j; omega
  refine ⟨g.exists_run,fun _ run => ?_⟩
  have z := g.pattern.first low run
  rw [target,g.width,Nat.add_zero,Nat.sub_zero,Nat.sub_zero,q] at z
  have eq : j^2+j*(j-1)=j*(2*j-1) := by
    rw [pow_two,← Nat.mul_add,show j+(j-1)=2*j-1 by unfold j; omega]
  rw [eq,Nat.add_assoc,show j-4+1=j-3 by unfold j; omega] at z
  exact z

theorem even_later (k : ℕ) (pos : 0<k) :
    let j := 8*k+6
    let g := eight_six k pos
    (∃ a, g.asc.Run a) ∧ ∀ a, g.asc.Run a →
      Agree a (j^2) (j*(j-1)) (j*(j-1)*reserve j 0) := by
  have g := eight_six k pos
  have h := (even_later_row k pos).2
  exact ⟨g.exists_run,fun _ run => g.pattern.waits (by rw [Nat.add_zero]; omega) run⟩


/- Odd degrees. One residue of a cubic modulo 96 distinguishes
   the two outcomes. No list of degree classes is needed. -/
def poly (j : ℕ) := 8*(j:ℤ)^3-4*(j:ℤ)^2-54*(j:ℤ)-21
def gamma (j : ℕ) := (-poly j)%96
def oddRow (j : ℕ) := ((poly j+gamma j)/96).toNat

theorem odd_amount (g : Late j 1) :
    6*(amount j 1:ℤ)=(j:ℤ)^3-7*(j:ℤ)-6 := by
  have a := (g.start.resolve_left (by rintro ⟨e,_⟩; omega)).2
  have b := (g.low_val.resolve_left (by rintro ⟨e,_⟩; omega)).2
  rw [g.amount_val.1,a]
  linarith

theorem gamma_mod (g : Late j 1) : gamma j%8=3 := by
  obtain ⟨k,e⟩ := g.parity
  have h : -poly j=8*(-64*(k:ℤ)^3-136*(k:ℤ)^2-69*(k:ℤ))+3 := by
    unfold poly
    rw [e]
    push_cast
    ring
  unfold gamma
  omega

theorem odd_balance (g : Late j 1) :
    Qrow (j+1) (amount j 1)=oddRow j ∧
    (2*(j:ℤ)+1)*gamma j=96*(R (j+1) (amount j 1):ℤ)+21 := by
  let q := Qrow (j+1) (amount j 1)
  let e := R (j+1) (amount j 1)
  let z := 96*(q:ℤ)-poly j
  have big := g.large
  obtain ⟨_,lt,h⟩ := divide g.pattern.mm g.amount_val.2.1
  rw [Nat.add_sub_cancel,show 2*(j+1)-1=2*j+1 by omega] at h
  have hZ : (2*(j:ℤ)+1)*q=j*(amount j 1:ℤ)+e := by exact_mod_cast h
  have eq : (2*(j:ℤ)+1)*z=96*(e:ℤ)+21 := by
    unfold z poly
    linear_combination 96*hZ + 16*(j:ℤ)*(odd_amount g)
  have zp : 0 ≤ z := by
    by_contra! neg
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(j:ℤ)+1 by omega) neg.le
    omega
  have zs : z<96 := by
    by_contra! high
    have := mul_le_mul_of_nonneg_left high (show 0 ≤ 2*(j:ℤ)+1 by omega)
    change e<2*(j+1)-1 at lt
    have eLe : (e:ℤ) ≤ 2*j := by omega
    linarith
  have id : gamma j=z := by unfold gamma z at *; omega
  refine ⟨?_,by rw [id]; exact eq⟩
  change q=oddRow j
  unfold oddRow
  rw [id]
  unfold z
  omega

theorem odd_test (g : Late j 1) :
    R (j+1) (amount j 1)<j+1 ↔ gamma j<48 := by
  have eq := (odd_balance g).2
  have big : 11 ≤ (j:ℤ) := by have := g.large; omega
  have md := gamma_mod g
  constructor
  · intro small
    by_contra! hi
    have high := mul_le_mul_of_nonneg_left (show 51 ≤ gamma j by omega)
      (show 0 ≤ 2*(j:ℤ)+1 by omega)
    have : (R (j+1) (amount j 1):ℤ) ≤ j := by omega
    linarith
  · intro low
    have high := mul_le_mul_of_nonneg_left (show gamma j ≤ 43 by omega)
      (show 0 ≤ 2*(j:ℤ)+1 by omega)
    have : (R (j+1) (amount j 1):ℤ) ≤ j := by linarith
    omega


/-- The two outcomes alternate under a degree shift by 24. -/
theorem switch (j : ℕ) : gamma (j+24)<48 ↔ 48 ≤ gamma j := by
  have eq : poly (j+24) = poly j+96*(6*(j:ℤ)^2+142*(j:ℤ)+1114)+48 := by
    unfold poly
    push_cast
    ring
  unfold gamma
  rw [eq]
  omega

theorem periodic (j : ℕ) : gamma (j+48)=gamma j := by
  have eq : poly (j+48) = poly j+96*(12*(j:ℤ)^2+572*(j:ℤ)+9093) := by
    unfold poly
    push_cast
    ring
  unfold gamma
  rw [eq]
  omega

theorem odd_late (j : ℕ) (big : 11 ≤ j) (mod : j%4=3) : Late j 1 :=
  ⟨by omega,big,by omega⟩

theorem quintic (j : ℕ) (big : 11 ≤ j) (mod : j%4=3) :
    let g := odd_late j big mod
    let L := j^2-1
    let D := j*(j-1)
    let Y := (j-1)*(2*j+1)*oddRow j+(j-4)
    (∃ a, g.asc.Run a) ∧
    ∀ a, g.asc.Run a →
      (gamma j<48 → First a L D Y) ∧
      (48 ≤ gamma j → Agree a L D (D*reserve j 1)) := by
  have g := odd_late j big mod
  refine ⟨g.exists_run,fun _ run => ⟨?_,?_⟩⟩
  · intro low
    have z := g.pattern.first ((odd_test g).mpr low) run
    have span : j^2-1+j*(j-1)=(j-1)*(2*j+1) := by
      rw [g.pattern.span,g.width,show 2*(j+1)-1=2*j+1 by omega,Nat.mul_comm]
    rw [target,span,g.width,(odd_balance g).1,Nat.add_assoc,show j-1-4+1=j-4 by omega] at z
    exact z
  · intro high
    exact g.pattern.waits (le_of_not_gt fun h => (not_lt_of_ge high) ((odd_test g).mp h)) run

#print axioms Late.amount_val
#print axioms Late.reserve_val
#print axioms Late.remote
#print axioms Pattern.safe
#print axioms Pattern.first
#print axioms Late.dichotomy
#print axioms quartic
#print axioms even_later
#print axioms odd_balance
#print axioms odd_test
#print axioms switch
#print axioms periodic
#print axioms quintic

end
end Later

