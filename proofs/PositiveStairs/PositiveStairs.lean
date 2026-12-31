/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Peter Bala's recurrence, OEIS A062747, 25 March 2020.
  We start with Wolfdieter Lang's polynomial recurrence A062746 and
  prove the alternating sign rule instead of assuming it.
  https://oeis.org/A062746   https://oeis.org/A062747
-/
module
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace Staircase
open Polynomial

def fac (n : ℕ) : ℚ := n.factorial

theorem fs (n : ℕ) : fac (n+1) = (n+1:ℚ)*fac n := by
  simp [fac,Nat.factorial_succ]

theorem fp (n : ℕ) : 0 < fac n := by
  unfold fac
  exact_mod_cast Nat.factorial_pos n

/-- Raney numbers with ternary branching. -/
def R (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | n+1 => k*fac (3*n+2+k) / (fac (n+1)*fac (2*n+2+k))

theorem branch (k n : ℕ) : R (k+1) (n+1) = R k (n+1) + R (k+3) n := by
  have e : R (k+3) n = (k+3:ℚ)*fac (3*n+2+k)/(fac n*fac (2*n+2+k+1)) := by
    cases n with
    | zero =>
      simp only [R,Nat.mul_zero,zero_add,show 2+k=k+2 by omega,fs]
      have f : fac 0=1 := by simp [fac]
      rw [f]
      have := fp k
      field_simp
      push_cast
      ring
    | succ n =>
      rw [R,show 3*n+2+(k+3)=3*(n+1)+2+k by omega,
        show 2*n+2+(k+3)=2*(n+1)+2+k+1 by omega]
      push_cast
      rfl
  rw [e,R,R,show 3*n+2+(k+1)=3*n+2+k+1 by omega,
    show 2*n+2+(k+1)=2*n+2+k+1 by omega,fs (3*n+2+k),fs (2*n+2+k),fs n]
  push_cast
  have := fp n
  have := fp (2*n+2+k)
  field_simp
  ring

theorem ternary (n : ℕ) : R 1 n = fac (3*n)/(fac n*fac (2*n+1)) := by
  cases n with
  | zero => simp [R,fac]
  | succ n =>
    rw [R, show 3*(n+1)=3*n+2+1 by omega,show 2*(n+1)=2*n+2 by omega]
    simp

theorem choose (n : ℕ) : R 1 n = ((3*n).choose n:ℚ)/(2*n+1:ℚ) := by
  have e : ((3*n).choose n:ℚ)*fac n*fac (2*n) = fac (3*n) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n:=3*n) (k:=n) (by omega)
    rw [show 3*n-n=2*n by omega] at h
    unfold fac
    exact_mod_cast h
  rw [ternary,←e,fs (2*n)]
  push_cast
  have := fp n
  have := fp (2*n)
  field_simp

/-- Changing X to -X leaves only sums and products with nonnegative coefficients. -/
def F : ℕ → ℕ → ℚ[X]
  | _, 0 => 0
  | 0, k+1 => (1-X)*F 0 k + 1
  | n+1, k+1 => (1-X)*F (n+1) k + F n (k+3)
termination_by n k => (n,k)

def Alternates (p : ℚ[X]) : Prop := ∀ i : ℕ, 0 ≤ p.coeff i * (-1:ℚ)^i

theorem step {p q : ℚ[X]} (hp : Alternates p) (hq : Alternates q) :
    Alternates ((1-X)*p+q) := by
  rintro (_|i)
  · simp only [sub_mul,one_mul,coeff_add,coeff_sub,coeff_X_mul_zero,sub_zero,add_mul]
    exact add_nonneg (hp 0) (hq 0)
  · rw [sub_mul,one_mul,coeff_add,coeff_sub,coeff_X_mul]
    have a := hp (i+1)
    have b := hq (i+1)
    rw [pow_succ] at a b ⊢
    linarith only [a,b,hp i]

theorem signs (n k : ℕ) : Alternates (F n k) := by
  induction n generalizing k with
  | zero =>
    induction k with
    | zero => simp [F,Alternates]
    | succ k ih =>
      rw [F]
      apply step ih
      rintro (_|i) <;> simp [coeff_one]
  | succ n hn =>
    induction k with
    | zero => simp [F,Alternates]
    | succ k ih =>
      rw [F]
      exact step ih (hn (k+3))

def prev : ℕ → ℕ → ℚ[X]
  | 0, _ => 1
  | n+1, k => F n k

theorem prev_step (n k : ℕ) :
    prev (n+1) (k+1) = (1-X)*prev (n+1) k + prev n (k+3) := by
  cases n <;> simp only [prev,F]

theorem identity (n k : ℕ) :
    prev n k - X*F n k = C (R k n) * (1-X)^(2*n+k) := by
  induction n generalizing k with
  | zero =>
    induction k with
    | zero => simp [F,prev,R]
    | succ k ih =>
      simp only [prev,R,map_one,one_mul,Nat.mul_zero,zero_add] at ih ⊢
      rw [F,pow_succ,←ih]
      ring
  | succ n hn =>
    induction k with
    | zero => simp [prev,F,R]
    | succ k ih =>
      rw [prev_step,F,branch,map_add,add_mul,show 2*(n+1)+(k+1)=2*n+(k+3) by omega,
        ←hn,show 2*n+(k+3)=2*(n+1)+k+1 by omega,pow_succ,←mul_assoc,←ih,prev]
      ring

def row (n : ℕ) := F n 1

def Lang (P : ℕ → ℚ[X]) : Prop :=
  P 0 = 1 ∧ ∀ n : ℕ, P n - X*P (n+1) =
    C (((3*(n+1)).choose (n+1):ℚ)/(2*((n:ℚ)+1)+1))*(1-X)^(2*(n+1)+1)

theorem row_spec : Lang row := by
  constructor
  · simp [row,F]
  intro n
  have h := identity (n+1) 1
  rw [choose,prev,Nat.cast_succ] at h
  exact h

theorem unique {P : ℕ → ℚ[X]} (h : Lang P) : P = row := by
  funext n
  induction n with
  | zero => exact h.1.trans row_spec.1.symm
  | succ n ih =>
    have e := (h.2 n).trans (row_spec.2 n).symm
    rw [ih] at e
    exact mul_left_cancel₀ X_ne_zero (sub_right_inj.mp e)

/-- A062747: sum of absolute coefficients of the actual polynomial. -/
def a (n : ℕ) := ∑ i ∈ (row n).support, |(row n).coeff i|

theorem unsigned (n : ℕ) : a n = (row n).eval (-1) := by
  rw [a,eval_eq_sum,sum_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : 0 ≤ (row n).coeff i * (-1:ℚ)^i := signs n 1 i
  calc
    _ = |(row n).coeff i * (-1:ℚ)^i| := by rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
    _ = _ := abs_of_nonneg h

theorem consecutive (n : ℕ) :
    a (n+1)+a n = 2*4^(n+1)*R 1 (n+1) := by
  have h := congrArg (eval (-1:ℚ)) (identity (n+1) 1)
  simp only [prev,eval_sub,eval_mul,eval_X,eval_C,eval_pow,eval_one] at h
  rw [unsigned,unsigned, row,row,add_comm]
  rw [sub_eq_add_neg, neg_one_mul, neg_neg, show (1:ℚ) - -1 = 2 by norm_num,
    pow_succ,pow_mul,show (2:ℚ)^2=4 by norm_num] at h
  rw [h]
  ring

theorem ratio (n : ℕ) :
    2*((n:ℚ)+1)*(2*n+3)*R 1 (n+1) = 3*(3*n+1)*(3*n+2)*R 1 n := by
  rw [ternary,ternary,show 3*(n+1)=3*n+1+1+1 by omega,
      show 2*(n+1)+1=2*n+1+1+1 by omega,fs (3*n+1+1),fs (3*n+1),fs (3*n),
      fs (2*n+1+1),fs (2*n+1),fs n]
  push_cast
  have := fp (2*n+1)
  have := fp n
  field_simp
  ring

theorem start : a 0 = 1 ∧ a 1 = 7 := by
  have h : a 0 = 1 := by rw [unsigned,row_spec.1,eval_one]
  refine ⟨h,?_⟩
  have e := consecutive 0
  norm_num [h,choose] at e
  linarith

theorem bala (n : ℕ) :
    let m := (n:ℚ)+2
    m*(2*m+1)*a (n+2) =
      (4*m-3)*(13*m-4)*a (n+1) + 6*(3*m-1)*(3*m-2)*a n := by
  have h := ratio (n+1)
  push_cast at h
  have e : ((n:ℚ)+2)*(2*(n+2)+1)*(a (n+2)+a (n+1)) =
      6*(3*(n+2)-1)*(3*(n+2)-2)*(a (n+1)+a n) := by
    rw [consecutive (n+1),consecutive n,pow_succ _ (n+1)]
    linear_combination (4 * 4^(n+1)) * h
  dsimp
  linarith only [e]

#print axioms row_spec
#print axioms unique
#print axioms unsigned
#print axioms start
#print axioms bala
end Staircase
end
