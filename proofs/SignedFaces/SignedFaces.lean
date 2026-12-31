/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Cross-polytope face counts, their row sum, and the polynomial law
  for the reflected triangle A193862. Row indices are made explicit.
-/
module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SignedFaces
open Finset Nat

/-- A proper k-face is given by k+1 different coordinate axes
    and a choice of one of the two endpoints on each selected axis. -/
abbrev Face (n k : ℕ) :=
  Σ s : ↥(powersetCard (k+1) (univ : Finset (Fin n))), ↥s.val → Bool

def T (n k : ℕ) := Fintype.card (Face n k)

theorem count (n k : ℕ) : T n k = n.choose (k+1) * 2^(k+1) := by
  rw [T, Fintype.card_sigma]
  have eq : ∀ s : ↥(powersetCard (k+1) (univ : Finset (Fin n))),
      Fintype.card (↥s.val → Bool) = 2^(k+1) := by
    intro s
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      (mem_powersetCard.mp s.property).2]
  simp only [eq, sum_const, card_univ, Fintype.card_coe, card_powersetCard, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id]

/-- A115068 at dimension n and zero-based position j. -/
def W (n j : ℕ) := n.choose j * 2^(n-j-1)

/-- Reversed row, with row index starting at zero as in A193862. -/
def R (r k : ℕ) := W (r+1) (r-k)

theorem mirror {r k : ℕ} (h : k ≤ r) :
    R r k = (r+1).choose (k+1) * 2^k := by
  rw [R, W, choose_symm_of_eq_add (show r+1 = (r-k)+(k+1) by omega),
    show r+1-(r-k)-1 = k by omega]

theorem twice {r k : ℕ} (h : k ≤ r) : T (r+1) k = 2 * R r k := by
  rw [count, mirror h, pow_succ]
  ring

theorem row (n : ℕ) : (∑ k ∈ range n, T n k) + 1 = 3^n := by
  have a := add_pow (2:ℕ) 1 n
  rw [sum_range_succ'] at a
  simp only [one_pow, mul_one, pow_zero, choose_zero_right, Nat.cast_id] at a
  rw [show 3=2+1 by omega, a]
  congr 1
  exact sum_congr rfl fun k _ => by rw [count, mul_comm]

/-- The constant term is zero. The coefficient of x^(k+1) is R (n-1) k. -/
def P (n : ℕ) (x : ℤ) : ℤ :=
  ∑ k ∈ range n, (R (n-1) k : ℤ) * x^(k+1)

theorem shift (n : ℕ) (x : ℤ) : 2 * P n x + 1 = (2*x+1)^n := by
  rw [P, mul_sum, add_pow, sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, choose_zero_right, cast_one]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have e := mem_range.mp hk
  rw [mirror (show k ≤ n-1 by omega), show n-1+1 = n by omega]
  push_cast
  ring

theorem compose (n m : ℕ) (x : ℤ) : P n (P m x) = P (n*m) x := by
  have a := shift n (P m x)
  rw [shift m x, ← pow_mul, mul_comm m n, ← shift] at a
  linarith only [a]

#print axioms count
#print axioms mirror
#print axioms twice
#print axioms row
#print axioms shift
#print axioms compose
end SignedFaces
end
