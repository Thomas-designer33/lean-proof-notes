/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Digit weights on aligned rows. A256135 and A256136, Omar E. Pol.
  The finite generating product is proved at every radix over a commutative semiring.
-/
module
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section
namespace RadixRows
open Finset

def w (b n : ℕ) := (Nat.digits b n).sum

variable {b : ℕ}
theorem low (hb : 2 ≤ b) (n : ℕ) : w b n = n%b + w b (n/b) := by
  by_cases h : n = 0
  · simp [h,w]
  unfold w
  rw [Nat.digits_of_two_le_of_pos hb (by omega : 0 < n), List.sum_cons]

theorem small {j : ℕ} (h : j < b) : w b j = j := by
  by_cases hz : j = 0
  · simp [w,hz]
  simp [w,Nat.digits_of_lt b j hz h]

theorem separate (hb : 2 ≤ b) (t m j : ℕ) (hj : j < b^m) :
    w b (t * b^m + j) = w b t + w b j := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero] at hj
    simp [show j = 0 by omega,w]
  | succ m ih =>
    have hp : 0 < b := by omega
    have hq : j / b < b^m := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [pow_succ] at hj)
    rw [pow_succ,← mul_assoc,add_comm,low hb, Nat.add_mul_mod_self_right,
        Nat.add_mul_div_right _ _ hp, add_comm (j/b), ih _ hq]
    conv_rhs => rw [low hb j]
    omega

variable {R : Type} [CommSemiring R]
def row (c : R) (m j : ℕ) := c^(w 2 (2^m+j) - 1)

theorem stable (c : R) (m j : ℕ) (hj : j < 2^m) : row c m j = c^w 2 j := by
  have h := separate (b := 2) le_rfl 1 m j hj
  rw [one_mul,small (by omega : 1 < 2)] at h
  rw [row,h,Nat.add_sub_cancel_left]

theorem blocks (hb : 2 ≤ b) (c x : R) (m t : ℕ) :
    ∑ j ∈ range (t*b^m), c^w b j * x^j =
      (∑ i ∈ range t, c^w b i * x^(i*b^m)) * ∑ j ∈ range (b^m), c^w b j * x^j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, add_mul]
    congr 1
    rw [Finset.mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    rw [separate hb t m j (mem_range.mp hj), pow_add, pow_add]
    ring

theorem product (hb : 2 ≤ b) (c x : R) (m : ℕ) :
    ∑ j ∈ range (b^m), c^w b j * x^j =
      ∏ i ∈ range m, ∑ k ∈ range b, (c*x^(b^i))^k := by
  induction m with
  | zero => simp [w]
  | succ m ih =>
    rw [pow_succ',blocks hb c x m b,ih,prod_range_succ,mul_comm]
    congr 1
    refine sum_congr rfl ?_
    intro k hk
    rw [small (mem_range.mp hk),mul_pow,← pow_mul,mul_comm k]

theorem moments (c : R) (m r : ℕ) :
    ∑ j ∈ range (2^m), (row c m j)^r = (1 + c^r)^m := by
  calc
    _ = ∑ j ∈ range (2^m), (c^r)^w 2 j * (1:R)^j := by
      refine sum_congr rfl ?_
      intro j hj
      rw [stable c m j (mem_range.mp hj),← pow_mul,← pow_mul,mul_comm (w 2 j),one_pow,mul_one]
    _ = _ := by rw [product (b := 2) le_rfl]; simp [sum_range_succ]

#print axioms separate
#print axioms stable
#print axioms product
#print axioms moments
end RadixRows
end
