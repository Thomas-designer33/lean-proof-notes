/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A173102. Reverse the columns, cancel a difference, count a rectangle.
  The identity holds for all odd dilations of the original interval.
-/
module
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace ReversedGrid
open Finset

/-- A coordinate chart (z−1,x−1) for the triples. -/
def triple (p : Σ _ : ℕ, ℕ) : ℕ × ℕ × ℕ :=
  (p.2+1, p.1+1-(p.2+1), p.1+1)

def triples (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range m).sigma fun i => range ((i+1)/2)).image triple

theorem specification (m x y z : ℕ) :
    (x,y,z) ∈ triples m ↔ 1 ≤ x ∧ x ≤ y ∧ y < z ∧ z ≤ m ∧ x+y = z := by
  rw [triples, mem_image]
  constructor
  · rintro ⟨⟨i,j⟩, h, e⟩
    simp only [mem_sigma, mem_range] at h
    simp only [triple, Prod.mk.injEq] at e
    omega
  · intro h
    refine ⟨⟨z-1,x-1⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_range]
      omega
    · simp only [triple, Prod.mk.injEq]
      omega

theorem count (m : ℕ) : (triples m).card = m/2 * ((m+1)/2) := by
  have inj : Function.Injective triple := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [triple, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    rw [h.1, h.2.2]
  rw [triples, card_image_of_injective _ inj, card_sigma]
  simp only [card_range]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, show (m+1+1)/2 = m/2+1 by omega]
    ring

/-- No parity split. The unused half-unit is a sum of two nonnegative products. -/
lemma halfDifference (i j : ℕ) (c : ℤ) :
    -(( -((i:ℤ)-j+2*c)) / 2) =
      c + ((i:ℤ)/2 - (j:ℤ)/2) + (i:ℤ)%2 * (1 - (j:ℤ)%2) := by
  let u := (i:ℤ)%2
  let v := (j:ℤ)%2
  have u0 : 0 ≤ u := by unfold u; omega
  have u1 : 0 ≤ 1-u := by unfold u; omega
  have v0 : 0 ≤ v := by unfold v; omega
  have v1 : 0 ≤ 1-v := by unfold v; omega
  have lo : 0 ≤ 1-u-v+2*(u*v) := by
    linarith [mul_nonneg u0 v0, mul_nonneg u1 v1]
  have hi : 1-u-v+2*(u*v) ≤ 1 := by
    linarith [mul_nonneg u0 v1, mul_nonneg u1 v0]
  rw [mul_sub, mul_one]
  unfold u v at lo hi
  omega

/-- Zero-based array indices. The original one-based shift is 2c−1. -/
def cell (n : ℕ) (c : ℤ) (i j : ℕ) : ℤ :=
  ⌈(((i:ℚ)+1)+((j:ℚ)+1)-n+(2*c-1))/2⌉

lemma reflect (n : ℕ) (c : ℤ) (i j : ℕ) (hj : j < n) :
    cell n c i (n-1-j) =
      c + ((i:ℤ)/2 - (j:ℤ)/2) + (i:ℤ)%2 * (1 - (j:ℤ)%2) := by
  have h : (((i:ℚ)+1)+(((n-1-j:ℕ):ℚ)+1)-n+(2*c-1))/2 =
      (((i:ℤ)-j+2*c : ℤ) : ℚ) / ((2:ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega : j ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  rw [cell, h, Rat.ceil_intCast_div_natCast, Nat.cast_ofNat]
  exact halfDifference i j c

lemma odds (n : ℕ) : ∑ i ∈ range n, (i:ℤ)%2 = (n:ℤ)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    omega

theorem square (n : ℕ) (c : ℤ) :
    ∑ i ∈ range n, ∑ j ∈ range n, cell n c i j =
      c*n^2 + (n:ℤ)/2 * (((n:ℤ)+1)/2) := by
  have rev (i : ℕ) : (∑ j ∈ range n, cell n c i j) =
      ∑ j ∈ range n, (c + ((i:ℤ)/2 - (j:ℤ)/2) + (i:ℤ)%2 * (1 - (j:ℤ)%2)) := by
    rw [← sum_range_reflect (cell n c i)]
    exact sum_congr rfl fun j hj => reflect n c i j (mem_range.mp hj)
  have evens : ∑ j ∈ range n, (1 - (j:ℤ)%2) = ((n:ℤ)+1)/2 := by
    rw [sum_sub_distrib, odds, sum_const, card_range, nsmul_eq_mul]
    omega
  simp_rw [rev, sum_add_distrib, ← mul_sum, evens, sum_sub_distrib,
    sum_const, card_range, nsmul_eq_mul]
  rw [← sum_mul, odds, ← mul_sum]
  ring

lemma oddDilation (n k : ℕ) :
    (triples ((2*k+1)*n)).card = k*(k+1)*n^2 + n/2 * ((n+1)/2) := by
  rw [count, show (2*k+1)*n = 2*(k*n)+n by ring,
    show (2*(k*n)+n)/2 = k*n+n/2 by omega,
    show (2*(k*n)+n+1)/2 = k*n+(n+1)/2 by omega]
  calc
    _ = k*k*n^2 + k*n*(n/2+(n+1)/2) + n/2*((n+1)/2) := by ring
    _ = _ := by rw [show n/2+(n+1)/2 = n by omega]; ring

theorem general (n k : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, cell n (k*((k:ℤ)+1)) i j =
      ((triples ((2*k+1)*n)).card : ℤ) := by
  rw [square, oddDilation]
  push_cast
  rfl

theorem A173102 (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, ⌈(((i:ℚ)+1)+((j:ℚ)+1)-n+3)/2⌉ =
      ((triples (3*n)).card : ℤ) := by
  have h := general n 1
  norm_num [cell] at h
  exact h

#print axioms specification
#print axioms count
#print axioms square
#print axioms general
#print axioms A173102
end ReversedGrid
