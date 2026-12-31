/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A258758: a single Pascal row after removing a common factor.
  The bivariate identity also tracks two disjoint groups of marked elements.
-/
module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace MarkedRow
open Finset

def kernel (a n k : ℕ) := (a+k).choose k * (a+n).choose (n-k)
def row (n k : ℕ) := (n+k-1).choose k * (2*n-1).choose (n-k)
def scale (n : ℕ) := (2*n-1).choose n

theorem nested (a n k : ℕ) (h : k ≤ n) :
    kernel a n k = (a+n).choose n * n.choose k := by
  have p := Nat.choose_mul (n := a+n) (k := n) (s := n-k) (by omega)
  rw [Nat.choose_symm h,show a+n-(n-k) = a+k by omega,Nat.sub_sub_self h] at p
  exact (mul_comm _ _).trans p.symm

theorem marcus (n k : ℕ) (h : k ≤ n) : row n k = scale n * n.choose k := by
  have ht : 2*n-1 = n-1+n := by omega
  have hk : n+k-1 = n-1+k := by omega
  unfold row scale
  rw [ht,hk]
  exact nested (n-1) n k h

theorem redBlue (n i j e : ℕ) (h : i+j+e ≤ n) :
    row n (i+e) * (i+e).choose i * (n-(i+e)).choose j =
      scale n * n.choose i * (n-i).choose j * (n-i-j).choose e := by
  have a := Nat.choose_mul (n := n) (k := i+e) (s := i) (by omega)
  rw [Nat.add_sub_cancel_left] at a
  have b := Nat.choose_mul (n := n-i) (k := n-i-e) (s := j) (by omega)
  rw [Nat.choose_symm (show e ≤ n-i by omega), show n-i-e-j = n-i-j-e by omega,
    Nat.choose_symm (show e ≤ n-i-j by omega)] at b
  rw [marcus _ _ (by omega),mul_assoc _ _ ((i+e).choose i),a,
    show n-(i+e) = n-i-e by omega,← mul_assoc _ _ ((n-i).choose e),
    mul_assoc _ _ ((n-i-e).choose j), b]
  ring

variable {R : Type} [CommSemiring R]
theorem marked (x y : R) (n i j : ℕ) (h : i+j ≤ n) :
    ∑ e ∈ range (n-i-j+1),
      (↑(row n (i+e) * (i+e).choose i * (n-(i+e)).choose j) : R) *
        x^e * y^(n-i-j-e) =
    (↑(scale n * n.choose i * (n-i).choose j) : R) * (x+y)^(n-i-j) := by
  rw [add_pow, Finset.mul_sum]
  refine sum_congr rfl ?_
  intro e he
  rw [redBlue _ _ _ _ (by have := mem_range.mp he; omega),Nat.cast_mul]
  ring

theorem polynomial (x y : R) (n : ℕ) :
    ∑ k ∈ range (n+1), (row n k : R) * x^k * y^(n-k) = (scale n : R) * (x+y)^n := by
  simpa using marked x y n 0 0 (by omega)

theorem moment (n i j : ℕ) (h : i+j ≤ n) :
    ∑ e ∈ range (n-i-j+1), row n (i+e) * (i+e).choose i * (n-(i+e)).choose j =
      scale n * n.choose i * (n-i).choose j * 2^(n-i-j) := by
  simpa using marked (1:ℕ) 1 n i j h

#print axioms nested
#print axioms marcus
#print axioms redBlue
#print axioms marked
#print axioms polynomial
#print axioms moment
end MarkedRow
end
