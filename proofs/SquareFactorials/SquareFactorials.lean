/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Peter Bala's exponential generating function, OEIS A186433.
  https://oeis.org/A186433 and https://oeis.org/A186432
  The series variable t represents z squared. There is no need for square roots.
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace SquareFactorials
open Finset PowerSeries
abbrev S := PowerSeries ℚ
abbrev Triangle := ℕ → ℕ → ℚ
def K (w : ℕ → ℚ) (u : ℚ) : S := PowerSeries.mk fun n => u^n / w n

/-- Weighted lower triangular Toeplitz array. -/
def M (w : ℕ → ℚ) (p : S) : Triangle := fun n k =>
  if k≤n then w n / w k * coeff (n-k) p else 0

def row (T : Triangle) (u : ℚ) (n : ℕ) := ∑ k ∈ range (n+1), T n k * u^k
def product (T U : Triangle) (k d : ℕ) :=
  ∑ j ∈ range (d+1), T (k+d) (k+j) * U (k+j) k

variable {w : ℕ → ℚ}

theorem multiply (hw : ∀ i, w i ≠ 0) (p q : S) (k d : ℕ) :
    product (M w p) (M w q) k d = M w (q*p) (k+d) k := by
  rw [product,M,ite_eq_left (by omega),Nat.add_sub_cancel_left,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [M,M,ite_eq_left (by omega),ite_eq_left (by omega),
    show k+d-(k+j)=d-j by omega,Nat.add_sub_cancel_left]
  field_simp [hw]

theorem identity (hw : ∀ i, w i ≠ 0) (k d : ℕ) :
    M w 1 (k+d) k = if d=0 then 1 else 0 := by
  rw [M,ite_eq_left (by omega),Nat.add_sub_cancel_left,coeff_one]
  split <;> simp_all

/-- Inverting a unit series gives the two-sided inverse triangle. -/
theorem both (hw : ∀ i, w i ≠ 0) {p : S} (hp : constantCoeff p ≠ 0) (k d : ℕ) :
    product (M w p) (M w p⁻¹) k d = (if d=0 then 1 else 0) ∧
    product (M w p⁻¹) (M w p) k d = (if d=0 then 1 else 0) := by
  rw [multiply hw,multiply hw,PowerSeries.inv_mul_cancel p hp,
    PowerSeries.mul_inv_cancel p hp,identity hw]
  exact ⟨rfl,rfl⟩

theorem rows (hw : ∀ i, w i ≠ 0) (p : S) (u : ℚ) :
    (PowerSeries.mk fun n => row (M w p) u n / w n : S) = K w u * p := by
  ext n
  rw [coeff_mk,row,div_eq_mul_inv,sum_mul,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.mp hk
  rw [M,ite_eq_left (by omega),K,coeff_mk]
  field_simp [hw]

def wSq (n : ℕ) : ℚ := if n=0 then 1 else (↑(2*n).factorial:ℚ)/2

/-- The product runs through all earlier squares, ending at (n-1)^2. -/
theorem square_product (n : ℕ) : (↑(∏ i ∈ range n, (n^2-i^2)) : ℚ) = wSq n := by
  have p : (∏ i ∈ range n, (n^2-i^2)) = n.factorial*n.ascFactorial n := by
    have e (i : ℕ) : n^2-i^2 = (n-i)*(n+i) := by
      rw [Nat.sub_mul,Nat.mul_add,Nat.mul_add,mul_comm i n,pow_two,pow_two]
      omega
    simp only [e,prod_mul_distrib,← Nat.descFactorial_eq_prod_range,Nat.descFactorial_self,
      ← Nat.ascFactorial_eq_prod_range]
  rw [p]
  cases n with
  | zero => simp [wSq]
  | succ n =>
    have h : 2*((n+1).factorial*(n+1).ascFactorial (n+1)) = (2*(n+1)).factorial := by
      rw [Nat.factorial_succ n,mul_assoc (n+1),Nat.factorial_mul_ascFactorial,
        ← mul_assoc,show 2*(n+1) = n+(n+1)+1 by omega, Nat.factorial_succ (n+(n+1))]
    rw [wSq,ite_eq_right (by omega),eq_div_iff (by norm_num),mul_comm]
    exact_mod_cast h

def T : Triangle := fun n k =>
  if k≤n then wSq n/(wSq k*wSq (n-k)) else 0
def U := M wSq (K wSq 1)⁻¹

theorem nonzero (n : ℕ) : wSq n ≠ 0 := by
  unfold wSq
  split
  · exact one_ne_zero
  · exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne') (by norm_num)

theorem array : T = M wSq (K wSq 1) := by
  funext n k
  rw [T,M,K,coeff_mk,one_pow]
  split
  · field_simp [nonzero]
  · rfl

theorem unit (u : ℚ) : constantCoeff (K wSq u)=1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,K,coeff_mk]
  simp [wSq]

theorem inverse (k d : ℕ) :
    product T U k d = (if d=0 then 1 else 0) ∧
    product U T k d = (if d=0 then 1 else 0) := by
  rw [array,U]
  exact both nonzero (by rw [unit]; exact one_ne_zero) k d

/-- cosh(√u z) as a formal series in t = z². -/
def coshEven (u : ℚ) : S := PowerSeries.mk fun n => u^n/(2*n).factorial
def R (u : ℚ) : S := PowerSeries.mk fun n => row U u n/(2*n).factorial

theorem twice (u : ℚ) : K wSq u = 2*coshEven u - 1 := by
  ext n
  rw [K,coshEven,map_sub,two_mul,map_add,coeff_mk,coeff_mk,coeff_one,wSq]
  split
  · subst n; simp
  · ring

theorem at_zero (u : ℚ) : row U u 0 = 1 := by
  rw [row,sum_range_one,U,M,ite_eq_left le_rfl,Nat.sub_zero,
    coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,unit]
  simp [wSq]

theorem rescale (u : ℚ) :
    (PowerSeries.mk fun n => row U u n/wSq n : S) = 2*R u - 1 := by
  ext n
  rw [R,map_sub,two_mul,map_add,coeff_mk,coeff_mk,coeff_one,wSq]
  split
  · subst n; simp [at_zero]
  · ring

theorem A186433 (u : ℚ) :
    R u = C (1/2:ℚ) + C (1/2:ℚ)*(2*coshEven u-1)*(2*coshEven 1-1)⁻¹ := by
  have h := rows nonzero (K wSq 1)⁻¹ u
  change (PowerSeries.mk fun n => row U u n/wSq n : S) = _ at h
  rw [rescale,twice u,twice 1] at h
  rw [mul_assoc,← h]
  have c : 2*C (1/2:ℚ) = (1:S) := by
    rw [two_mul,← map_add,show (1/2:ℚ)+1/2=1 by norm_num,map_one]
  linear_combination -(R u)*c

#print axioms multiply
#print axioms both
#print axioms rows
#print axioms square_product
#print axioms inverse
#print axioms A186433
end SquareFactorials
end
