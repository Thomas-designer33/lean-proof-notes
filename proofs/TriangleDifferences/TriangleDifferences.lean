/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A391272 with its defining triangle A391318.
  Rows and columns start at 0, and entries outside the triangle are zero.
-/
module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open Finset
namespace TriangleDifferences

def T : ℕ → ℕ → ℤ
  | 0,_ => 0
  | 1,k => if k<2 then 1 else 0
  | n+2,0 => T (n+1) 0 + 1
  | n+2,k+1 => if k≤n+1 then T (n+1) (k+1)+T (n+1) k+T n k+1 else 0

lemma pad (n k : ℕ) (hk : n<k) : T n k = 0 := by
  match n,k with
  | 0,k => rfl
  | 1,k => rw [T,ite_eq_right (by omega)]
  | n+2,k+1 => rw [T,ite_eq_right (by omega)]

lemma edge (n : ℕ) : T n 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => rw [T,ih];norm_num

def a (n : ℕ) := ∑ k ∈ range (n+1), T n k

lemma extra (n : ℕ) : (∑ k ∈ range (n+2), T n k) = a n := by
  rw [sum_range_succ,pad n (n+1) (by omega),add_zero];rfl

theorem sums (n : ℕ) : a (n+2) = 2*a (n+1)+a n+n+3 := by
  have e : a (n+2) = T (n+2) 0 +
      ∑ k ∈ range (n+2), (T (n+1) (k+1)+T (n+1) k+T n k+1) := by
    rw [a,sum_range_succ',add_comm]
    congr 1
    exact sum_congr rfl fun k hk => by rw [T,ite_eq_left (by have := mem_range.mp hk;omega)]
  have b := extra (n+1)
  rw [sum_range_succ'] at b
  rw [e,sum_add_distrib,sum_add_distrib,sum_add_distrib,extra n,T,sum_const,card_range,
    nsmul_eq_mul]
  change T (n+1) 0 + 1 + (_ + a (n+1) + a n + _) = _
  push_cast
  linear_combination b

theorem correction (n : ℕ) : a (n+2) ≠ 2*a (n+1) + a n + (n+2:ℤ) := by
  rw [sums];omega

def Δ : ℕ → ℕ → ℤ
  | 0,j => a j
  | k+1,j => Δ k (j+1) - Δ k j

theorem second (j : ℕ) : Δ 2 j = 2*a j+j+3 := by
  simp only [Δ,sums]
  ring

theorem third (j : ℕ) : Δ 3 j = 2*Δ 1 j+1 := by
  rw [Δ,second,second,Δ,Δ,Δ]
  push_cast
  ring

/-- A whole row of the difference table doubles after two more differences. -/
theorem doubles (k j : ℕ) : Δ (k+4) j = 2*Δ (k+2) j := by
  induction k generalizing j with
  | zero =>
    rw [Δ,third,third,show Δ 2 j = Δ 1 (j+1)-Δ 1 j by rfl]
    ring
  | succ k ih =>
    rw [show k.succ+4=k+4+1 by omega,show k.succ+2=k+2+1 by omega,Δ,ih,ih,show Δ (k+2+1) j = Δ (k+2) (j+1)-Δ (k+2) j by rfl]
    ring

def other : ℕ → ℤ
  | 0 => 5
  | 1 => 6
  | k+2 => 2*other k

theorem correctOffset (k : ℕ) : Δ (k+3) 0 = other k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [third,Δ,Δ,Δ,other]
    norm_num [a,T,sum_range_succ]
  | one =>
    rw [doubles 0,second,other]
    norm_num [a,T]
  | more k ih _ => rw [show k+2+3=k+1+4 by omega,doubles,other,ih]

theorem badOffset : Δ 2 0 ≠ other 0 := by
  rw [second,other]
  norm_num [a,T]

theorem colOne (n : ℕ) : T (n+1) 1 = (n:ℤ)^2 + n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [T,ite_eq_left (by omega),ih,edge,edge]
    push_cast
    ring

theorem colTwo (n : ℕ) : 3*T (n+2) 2 = 6 + n*(n+1:ℤ)*(2*n+1) + 9*n := by
  induction n with
  | zero => norm_num [T]
  | succ n ih =>
    rw [T,ite_eq_left (by omega),colOne (n+1),colOne n]
    push_cast
    linear_combination ih

#print axioms sums
#print axioms correction
#print axioms doubles
#print axioms correctOffset
#print axioms colOne
#print axioms colTwo
lemma absorb (n k : ℕ) : (n.choose (k+1):ℤ)*(k+1:ℤ) = (n.choose k:ℤ)*((n:ℤ)-k) := by
  by_cases h : k ≤ n
  · have r := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq n k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at r
    push_cast at r
    exact r
  rw [Nat.choose_eq_zero_of_lt (by omega : n<k+1),Nat.choose_eq_zero_of_lt (by omega : n<k)]
  simp

lemma four (n : ℕ) :
    24*(n.choose 4:ℤ)=n*(n-1:ℤ)*(n-2:ℤ)*(n-3:ℤ) := by
  have a := absorb n 1
  have b := absorb n 2
  have c := absorb n 3
  rw [Nat.choose_one_right] at a
  norm_num at a b c
  linear_combination 6*c+2*(n-3:ℤ)*b+(n-2:ℤ)*(n-3:ℤ)*a

theorem columnIdentity (n : ℕ) :
    T (n+2) 2 = ((n+4).choose 4:ℤ) + (n+1:ℤ) - (n.choose 4:ℤ) := by
  have h := four (n+4)
  push_cast at h
  apply mul_left_cancel₀ (show (24:ℤ) ≠ 0 by norm_num)
  linear_combination 8*colTwo n - h + four n

#print axioms columnIdentity

end TriangleDifferences
end
