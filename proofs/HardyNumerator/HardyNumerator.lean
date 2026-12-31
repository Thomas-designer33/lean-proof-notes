/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A278145 and A161736. A finite Hardy sum, an exact reciprocal
  identity, and the odd numerator which survives the factor of two.
-/
module
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace HardyNumerator
open Nat Finset

def term (j : ℕ) : ℚ :=
  (((2*j-1)‼ : ℚ) / (2*j)‼)^2 / (j+1:ℚ)

def H (n : ℕ) : ℚ := ∑ j ∈ range (n+1), term j

def F (n : ℕ) : ℚ := ((2*n+1)‼ : ℚ)^2 / (((2*n)‼ : ℚ)^2 * (n+1:ℚ))

/-- Published factorial expression for the column indexed by n+2. -/
def column (n : ℕ) : ℚ :=
  2^(4*n+3) * ((n+1)! : ℚ)^4 / ((n+1:ℚ) * ((2*(n+1))! : ℚ)^2)

theorem telescope (n : ℕ) : F n + term (n+1) = F (n+1) := by
  unfold term F
  rw [show 2*(n+1)-1=2*n+1 by omega, show 2*(n+1)=2*n+2 by omega,
    Nat.doubleFactorial_add_two (2*n), show 2*n+2+1=2*n+1+2 by omega,
    Nat.doubleFactorial_add_two (2*n+1)]
  push_cast
  have p : ((2*n)‼ : ℚ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  field_simp
  ring

theorem closed (n : ℕ) : H n = F n := by
  induction n with
  | zero => norm_num [H,term,F,Nat.doubleFactorial]
  | succ n ih =>
    rw [H, sum_range_succ, ← H, ih, telescope]

theorem reciprocal (n : ℕ) : H n * column n = 2 := by
  rw [closed, F, column, show 2*(n+1)=2*n+1+1 by omega,
    factorial_eq_mul_doubleFactorial (2*n+1),
    show 2*n+1+1=2*(n+1) by omega, doubleFactorial_two_mul (n+1),
    doubleFactorial_two_mul n, factorial_succ n, show 4*n+3=n*4+3 by omega,
    pow_add, pow_mul]
  push_cast
  rw [pow_succ (2:ℚ) n]
  have p : ((2*n+1)‼ : ℚ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have t : (n ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

theorem oddProd (n : ℕ) : Odd (2*n+1)‼ := by
  induction n with
  | zero => exact odd_one
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+2 by omega, doubleFactorial_add_two]
    exact Odd.mul ⟨n+1, by omega⟩ ih

theorem reduced (u v : ℕ) (hv : v ≠ 0) :
    ((u:ℚ) / v).num.natAbs ∣ u := by
  have h := Rat.num_dvd (u : ℤ) (show (v : ℤ) ≠ 0 by omega)
  rw [Rat.divInt_eq_div] at h
  push_cast at h
  obtain ⟨c,e⟩ := h
  exact ⟨c.natAbs, by simpa [Int.natAbs_mul] using congrArg Int.natAbs e⟩

theorem oddNum (n : ℕ) : (H n).num.natAbs.Coprime 2 := by
  rw [closed, F]
  have hv : (2*n)‼ ^ 2 * (n+1) ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (doubleFactorial_pos _).ne') (succ_ne_zero _)
  have h := reduced ((2*n+1)‼^2) _ hv
  push_cast at h
  exact Nat.Coprime.of_dvd_left h ((oddProd n).pow : Odd ((2*n+1)‼^2)).coprime_two_right

theorem transfer (x y : ℚ) (h : x*y = 2) (hc : x.num.natAbs.Coprime 2) :
    x.num.natAbs = y.den := by
  have t := Rat.mul_num_den' x y
  rw [h] at t
  have w := congrArg Int.natAbs t
  norm_num [Int.natAbs_mul] at w
  apply Nat.dvd_antisymm
  · apply (hc.mul_right x.reduced).dvd_of_dvd_mul_left
    rw [w]
    exact dvd_mul_right _ _
  · apply y.reduced.symm.dvd_of_dvd_mul_right
    rw [← w]
    exact dvd_mul_left _ _

theorem Lang (n : ℕ) : (H n).num.natAbs = (column n).den :=
  transfer _ _ (reciprocal n) (oddNum n)

#print axioms closed
#print axioms reciprocal
#print axioms oddNum
#print axioms transfer
#print axioms Lang
end HardyNumerator
end
