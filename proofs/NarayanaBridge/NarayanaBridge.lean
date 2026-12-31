/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Werner Schulte, OEIS A281000, January 12, 2017.
  https://oeis.org/A281000
  A103365 begins at index 1. We use h j for its term j+1.
-/
module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace NarayanaBridge
open Finset

def f (n : ℕ) : ℚ := n.factorial
@[simp] theorem fnz (n : ℕ) : f n ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
theorem fs (n : ℕ) : f (n+1) = ((n:ℚ)+1)*f n := by
  simp only [f,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

def B (n k : ℕ) : ℚ := n.choose k
theorem binom {n k : ℕ} (hk : k ≤ n) :
    B n k = f n / (f k * f (n-k)) := by
  rw [eq_div_iff (mul_ne_zero (fnz _) (fnz _)),← mul_assoc]
  unfold B f
  rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial hk]

def Cat (r : ℕ) : ℚ := B (2*r) r / ((r:ℚ)+1)
theorem cat (r : ℕ) : Cat r = f (2*r)/(f r*f (r+1)) := by
  rw [Cat,binom (by omega),show 2*r-r=r by omega,fs]
  field_simp

def T (n k : ℕ) := B (2*n+1) (2*k+1)*Cat (n-k)
/-- Narayana row d+1, column j+1 (OEIS A001263). -/
def N (d j : ℕ) := B d j * B (d+1) j / ((j:ℚ)+1)

theorem T_formula {n k : ℕ} (h : k≤n) :
    T n k = f (2*n+1)/(f (2*k+1)*f (n-k)*f (n-k+1)) := by
  rw [T,binom (by omega),cat,show 2*n+1-(2*k+1)=2*(n-k) by omega]
  field_simp

theorem N_formula {d j : ℕ} (h : j≤d) :
    N d j = f d * f (d+1)/(f j * f (j+1)*f (d-j)*f (d-j+1)) := by
  rw [N,binom h,binom (show j≤d+1 by omega),show d+1-j=d-j+1 by omega,fs j]
  field_simp

theorem N_diag (d : ℕ) : N d d = 1 := by
  rw [N_formula le_rfl, Nat.sub_self]
  simp [f,Nat.factorial_ne_zero]

theorem N_symm {d j : ℕ} (h : j≤d) : N d (d-j) = N d j := by
  rw [N_formula (by omega),N_formula h,Nat.sub_sub_self h]
  ring

/-- Cancelling the middle factorials leaves an ordinary Narayana number. -/
theorem bridge (k d j : ℕ) (hj : j≤d) :
    T (k+d) (k+j)*T (k+j) k = T (k+d) k * N d j := by
  rw [T_formula (by omega),T_formula (by omega),T_formula (by omega),N_formula hj,
    show k+d-(k+j)=d-j by omega, Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  field_simp

/-- The first column of the inverse Narayana triangle, indexed from zero.
    Equivalently h j is A103365(j+1). -/
def h : ℕ → ℚ
  | 0 => 1
  | d+1 => -∑ j ∈ range (d+1), if _p : j<d+1 then N (d+1) j * h j else 0
termination_by d => d

theorem h_step (d : ℕ) : h (d+1) = -∑ j ∈ range (d+1), N (d+1) j * h j := by
  rw [h]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_range.mp hj, ↓reduceDIte]

theorem column (d : ℕ) :
    ∑ j ∈ range (d+1), N d j * h j = if d=0 then 1 else 0 := by
  cases d with
  | zero => rw [sum_range_one,N_diag,h]; simp
  | succ d =>
    rw [sum_range_succ,N_diag,one_mul,h_step d,add_neg_cancel,ite_eq_right (by omega)]

def U (n k : ℕ) := T n k*h (n-k)

theorem diag (k : ℕ) : T k k = 1 := by
  rw [T_formula le_rfl,Nat.sub_self]
  simp [f,Nat.factorial_ne_zero]

theorem inverse_right (k d : ℕ) :
    ∑ j ∈ range (d+1), T (k+d) (k+j)*U (k+j) k = if d=0 then 1 else 0 := by
  calc
    _ = T (k+d) k * ∑ j ∈ range (d+1), N d j*h j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [U,Nat.add_sub_cancel_left,← mul_assoc,bridge k d j (by simpa using hj),mul_assoc]
    _ = _ := by rw [column]; split <;> simp_all [diag]

theorem inverse_left (k d : ℕ) :
    ∑ j ∈ range (d+1), U (k+d) (k+j)*T (k+j) k = if d=0 then 1 else 0 := by
  rw [← inverse_right k d,← sum_range_reflect
    (fun j => T (k+d) (k+j)*U (k+j) k)]
  refine sum_congr rfl fun j hj => ?_
  have a : j≤d := by simpa using hj
  rw [U,U,show k+d-(k+j)=d-j by omega,Nat.add_sub_cancel,
    Nat.add_sub_cancel_left,mul_right_comm,← mul_assoc,bridge _ _ _ a,
    bridge k d (d-j) (by omega),N_symm a]

theorem first (k : ℕ) : T k 0 = ((2:ℚ)*k+1)*Cat k := by
  simp [T,B]

theorem corrected (n : ℕ) :
    ∑ k ∈ range (n+1), T n k * (((2:ℚ)*k+1)*Cat k*h k) = if n=0 then 1 else 0 := by
  simpa only [zero_add,U,Nat.sub_zero,first] using inverse_right 0 n

/-- Extend A103365 by any value c at the missing index 0. -/
def raw (c : ℚ) : ℕ → ℚ
  | 0 => c
  | k+1 => h k

def printed (c : ℚ) (n : ℕ) :=
  ∑ k ∈ range (n+1), (-1:ℚ)^k * T n k * ((2:ℚ)*k+1)*Cat k*raw c k

theorem impossible (c : ℚ) : ¬ (∀ n, 0<n → printed c n=0) := by
  intro w
  have u := w 1 (by omega)
  have v := w 2 (by omega)
  norm_num [printed,sum_range_succ,T,B,Cat,raw,h,N,Nat.choose] at u v
  linarith

/-- Standard large Schröder summand (A006318). -/
def V (m r : ℕ) := B (m+r) (m-r)*Cat r

/-- Little Schröder numbers A001003, using the half-sum for m>0. -/
def little (m : ℕ) : ℚ :=
  if m=0 then 1 else (∑ r ∈ range (m+1), V m r)/2

theorem lower_degree (n r : ℕ) (hr : r≤n+1) :
    (↑(n+1:ℕ):ℚ)*V (n+1) r = B (n+1) r * B (n+1+r) n := by
  rw [V,binom (by omega),cat,binom hr,binom (by omega),
    show n+1+r-(n+1-r)=2*r by omega,show n+1+r-n=r+1 by omega,fs n,Nat.cast_succ]
  field_simp

/-- Finite differences with signs attached to the complementary index. -/
def diff (m : ℕ) (g : ℕ → ℚ) :=
  ∑ i ∈ range (m+1), B m i * ((-1:ℚ)^(m-i) * g i)

theorem diff_step (m : ℕ) (g : ℕ → ℚ) :
    diff (m+1) g = diff m (fun i => g (i+1)-g i) := by
  unfold diff B
  rw [sum_choose_succ_mul (fun i j => (-1:ℚ)^j*g i) m,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [show m+1-i=m-i+1 by have := mem_range.mp hi; omega,pow_succ]
  ring

theorem cancellation (a n : ℕ) : diff (n+1) (fun i => B (a+i) n) = 0 := by
  induction n with
  | zero => rw [diff_step]; simp [diff,B]
  | succ n ih =>
    rw [diff_step]
    have e : (fun i => B (a+(i+1)) (n+1)-B (a+i) (n+1)) =
        (fun i => B (a+i) n) := by
      funext i
      rw [← add_assoc]
      simp only [B,Nat.choose_succ_succ,Nat.cast_add,add_sub_cancel_right]
    rw [e,ih]

theorem balanced (n : ℕ) :
    ∑ r ∈ range (n+2), (-1:ℚ)^(n+1-r)*V (n+1) r = 0 := by
  apply mul_left_cancel₀ (show (↑(n+1:ℕ):ℚ)≠0 from Nat.cast_ne_zero.mpr (by omega))
  rw [mul_zero,mul_sum,← cancellation (n+1) n,diff]
  refine sum_congr rfl fun r hr => ?_
  rw [mul_left_comm,lower_degree n r (by simpa using hr),mul_left_comm]

theorem odd_part (n : ℕ) :
    (∑ r ∈ (range (n+2)).filter (fun i => (n+1-i)%2=1), V (n+1) r) =
    little (n+1) := by
  rw [little,ite_eq_right (by omega),eq_div_iff (by norm_num),sum_filter,
    ← sub_zero (∑ r ∈ range (n+2), V (n+1) r),← balanced n,← sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd (n+1-i) with h|h
  · rw [h.neg_one_pow,Nat.even_iff.mp h]
    norm_num [balanced]
  · rw [h.neg_one_pow,Nat.odd_iff.mp h,ite_eq_left rfl]
    ring

/-- n is the sum of the two triangle indices, starting with zero. -/
theorem antidiagonal (n : ℕ) :
    (∑ k ∈ range (n/2+1), T (n-k) k) = little (n+1) := by
  rw [← odd_part]
  refine sum_bij' (fun k _ => n-2*k) (fun r _ => (n-r)/2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter,mem_range] at *
    omega
  · intro r hr
    simp only [mem_filter,mem_range] at *
    omega
  · intro k hk
    have := mem_range.mp hk
    omega
  · intro r hr
    simp only [mem_filter,mem_range] at *
    omega
  · intro k hk
    have := mem_range.mp hk
    rw [T,V,show 2*(n-k)+1=n+1+(n-2*k) by omega,
      show 2*k+1=n+1-(n-2*k) by omega,show n-k-k=n-2*k by omega]

#print axioms antidiagonal
#print axioms column
#print axioms bridge
#print axioms inverse_right
#print axioms inverse_left
#print axioms impossible
#print axioms corrected
end NarayanaBridge
end

