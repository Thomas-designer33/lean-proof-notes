/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A283054. A ballot number is the first difference along a right diagonal.
  The two binomial coefficients are indexed from opposite sides of the row.
-/
module
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section
namespace BallotDiagonals
open Finset Nat

/-- D n d is the original entry in row n+d and column n. -/
structure Triangle (D : ℕ → ℕ → ℕ) : Prop where
  base : ∀ d, D 0 d = 1
  edge : ∀ n, D (n+1) 0 = D n 1 + 1
  inner : ∀ n d, D (n+1) (d+1) = D n (d+2) + D (n+1) d

def B (j d : ℕ) := (2*j+d).choose j - (2*j+d).choose (j+d+1)

theorem ratio (j d : ℕ) :
    (j+d+1) * (2*j+d).choose (j+d+1) = j * (2*j+d).choose j := by
  have h := Nat.add_one_mul_choose_eq (2*j+d) (j+d)
  rw [Nat.choose_succ_succ',
    Nat.choose_symm_of_eq_add (show 2*j+d = (j+d)+j by omega)] at h
  nlinarith only [h]

theorem diff (j d : ℕ) :
    B j d + (2*j+d).choose (j+d+1) = (2*j+d).choose j := by
  apply Nat.sub_add_cancel
  have h := ratio j d
  by_contra! t
  nlinarith only [h, Nat.mul_lt_mul_of_pos_left t (show 0 < j+d+1 by omega),
    Nat.mul_le_mul_right ((2*j+d).choose j) (show j ≤ j+d+1 by omega)]

theorem scaled (j d : ℕ) : (j+d+1) * B j d = (d+1) * (2*j+d).choose j := by
  have t := congrArg (fun z => (j+d+1)*z) (diff j d)
  nlinarith only [t, ratio j d]

theorem quotient (j d : ℕ) :
    B j d = (d+1) * (2*j+d).choose j / (j+d+1) := by
  rw [← scaled, Nat.mul_div_cancel_left _ (by omega)]

theorem zero (d : ℕ) : B 0 d = 1 := by
  simp [B]

theorem catalanB (j : ℕ) : B j 0 = catalan j := by
  rw [quotient, catalan_eq_centralBinom_div, centralBinom_eq_two_mul_choose]
  simp

theorem edgeB (j : ℕ) : B (j+1) 0 = B j 1 := by
  have h := diff (j+1) 0
  have t := diff j 1
  simp only [Nat.add_zero] at h
  rw [show 2*(j+1) = 2*j+1+1 by omega,
    Nat.choose_succ_succ' (2*j+1) j, Nat.choose_succ_succ' (2*j+1) (j+1)] at h
  omega

theorem stepB (j d : ℕ) : B (j+1) (d+1) = B j (d+2) + B (j+1) d := by
  have h := diff (j+1) (d+1)
  have u := diff j (d+2)
  have v := diff (j+1) d
  rw [show 2*(j+1)+(d+1) = 2*(j+1)+d+1 by omega,
    Nat.choose_succ_succ' (2*(j+1)+d) j,
    show j+1+(d+1)+1 = j+1+d+1+1 by omega,
    Nat.choose_succ_succ' (2*(j+1)+d) (j+1+d+1)] at h
  rw [show 2*j+(d+2) = 2*(j+1)+d by omega,
    show j+(d+2)+1 = j+1+d+1+1 by omega] at u
  omega

def A (n d : ℕ) := ∑ j ∈ range (n+1), B j d

theorem ballotTriangle : Triangle A := by
  constructor
  · intro d
    simp [A, zero]
  · intro n
    unfold A
    rw [sum_range_succ' _ (n+1), zero]
    simp only [edgeB]
  · intro n d
    unfold A
    rw [sum_range_succ' _ (n+1), sum_range_succ' (fun j => B j d) (n+1)]
    simp only [stepB, zero, sum_add_distrib, add_assoc]

variable {D : ℕ → ℕ → ℕ} (h : Triangle D)
include h

theorem all (n d : ℕ) : D n d = ∑ j ∈ range (n+1), B j d := by
  change D n d = A n d
  induction n generalizing d with
  | zero => rw [h.base, ballotTriangle.base]
  | succ n ih =>
    induction d with
    | zero => rw [h.edge, ballotTriangle.edge, ih]
    | succ d e => rw [h.inner, ballotTriangle.inner, ih, e]

theorem first (n : ℕ) : D n 0 = ∑ j ∈ range (n+1), catalan j := by
  rw [all h]; simp only [catalanB]

theorem second (n : ℕ) : D n 1 = ∑ j ∈ range (n+1), catalan (j+1) := by
  rw [all h]
  exact sum_congr rfl fun j _ => (edgeB j).symm.trans (catalanB (j+1))

theorem third (n : ℕ) : D n 2 = catalan (n+2) - 1 := by
  have t := h.inner n 0
  rw [h.edge, second h, second h, sum_range_succ, Nat.zero_add] at t
  rw [add_left_comm] at t
  exact (Nat.sub_eq_of_eq_add (Nat.add_left_cancel t)).symm

theorem fourth (n : ℕ) : D n 3 =
    ∑ j ∈ range (n+1), 4 * (2*j+3).choose j / (j+4) := by
  rw [all h]
  exact sum_congr rfl fun j _ => quotient j 3

theorem fifth (n : ℕ) : D n 4 =
    ∑ j ∈ range (n+1), 5 * (2*j+4).choose j / (j+5) := by
  rw [all h]
  exact sum_congr rfl fun j _ => quotient j 4

#print axioms scaled
#print axioms quotient
#print axioms ballotTriangle
#print axioms all
#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
#print axioms fifth
end BallotDiagonals
end
