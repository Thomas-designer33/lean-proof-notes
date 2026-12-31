/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A268533. Triangular slices of Pascal's difference pyramid are
  forward differences, with a sign rule for reflection in a row.
-/
module
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PascalSlices
open Polynomial Finset

def poly (n k : ℕ) : ℤ[X] := (1-X)^k*(1+X)^(n-k)
def T (n k m : ℕ) : ℤ := (poly n k).coeff m
def row (x i j : ℕ) := T (2*x+i) x (x+j)

theorem derivativeAtZero (n k m : ℕ) :
    (derivative^[m] (poly n k)).eval 0 = (m.factorial:ℤ)*T n k m := by
  rw [← coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,Nat.descFactorial_self,
    nsmul_eq_mul,T]

theorem pascal (i j : ℕ) : row 0 i j = i.choose j := by
  simp [row,T,poly,coeff_one_add_X_pow]

theorem factor (x i : ℕ) :
    poly (2*(x+1)+i) (x+1)=(1-X)*poly (2*x+(i+1)) x := by
  unfold poly
  rw [show 2*(x+1)+i-(x+1)=2*x+(i+1)-x by omega,pow_succ',mul_assoc]

theorem step (x i j : ℕ) : row (x+1) i j=row x (i+1) (j+1)-row x (i+1) j := by
  unfold row T
  rw [factor,sub_mul,one_mul,coeff_sub,show x+1+j=x+j+1 by omega,coeff_X_mul,add_assoc]

theorem jump (x h i : ℕ) :
    row (x+h) i = (fwdDiff 1)^[h] (row x (i+h)) := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    rw [← add_assoc,Function.iterate_succ_apply',
      show i+(h+1)=i+1+h by omega,← ih]
    exact funext (step (x+h) i)

theorem formula (x i j : ℕ) : row x i j =
    ∑ r ∈ range (x+1), (-1:ℤ)^(x-r)*x.choose r*(i+x).choose (j+r) := by
  have h := jump 0 x i
  rw [zero_add] at h
  rw [h,fwdDiff_iter_eq_sum_shift]
  simp [pascal]

theorem mirror (x i j : ℕ) (le : j≤i) : row x i (i-j) = (-1:ℤ)^x*row x i j := by
  induction x generalizing i j with
  | zero => rw [pascal,pascal,pow_zero,one_mul,Nat.choose_symm le]
  | succ x ih =>
    have u := ih (i+1) j (by omega)
    have v := ih (i+1) (j+1) (by omega)
    rw [show i+1-j=i-j+1 by omega] at u
    rw [show i+1-(j+1)=i-j by omega] at v
    rw [step,step,u,v,pow_succ]
    ring

theorem center (a b : ℕ) : row (2*a+1) (2*b) b = 0 := by
  have e := mirror (2*a+1) (2*b) b (by omega)
  rw [show 2*b-b=b by omega,pow_succ,pow_mul,show (-1:ℤ)^2=1 by norm_num,one_pow,
    one_mul,neg_one_mul] at e
  omega

#print axioms derivativeAtZero
#print axioms step
#print axioms jump
#print axioms formula
#print axioms mirror
#print axioms center

end PascalSlices
end
