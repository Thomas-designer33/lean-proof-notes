/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Sharp rounding for a minimum semiperimeter and a criterion for hydropronic pairs.
  OEIS A259227 (Michel Marcus), A027434 (ceiling formula by Mircea Merca).
-/
module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace CornerCost

noncomputable def side (n : ℕ) := ⌈Real.sqrt n⌉₊
noncomputable def bound (n : ℕ) := ⌈2 * Real.sqrt n⌉₊
noncomputable def cost (n : ℕ) := side n + ⌈(n : ℝ) / side n⌉₊

theorem threshold (n k : ℕ) : bound n ≤ k ↔ 4 * n ≤ k ^ 2 := by
  unfold bound
  rw [Nat.ceil_le, ← sq_le_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt n) (by positivity)]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  norm_num
  norm_cast

theorem lower {n x y : ℕ} (h : n ≤ x * y) : bound n ≤ x + y := by
  rw [threshold]
  nlinarith [sq_nonneg ((x : ℤ) - y),show (n : ℤ) ≤ x * (y : ℤ) by exact_mod_cast h]

theorem side_le (n : ℕ) : side n ≤ bound n := by
  apply Nat.ceil_le.mpr
  have ht : 2 * Real.sqrt n ≤ (bound n : ℝ) := Nat.le_ceil _
  linarith [Real.sqrt_nonneg n]

theorem sharp (n : ℕ) : n ≤ side n * (bound n - side n) := by
  let r := side n
  let k := bound n
  have hk : 4 * n ≤ k ^ 2 := (threshold n k).mp le_rfl
  have small : k ≤ 2 * r := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  have large : 2 * r < k + 2 := by
    have h : (2:ℝ) * r < k + 2 := by
      have h₁ : (r : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (by positivity)
      have h₂ : 2 * Real.sqrt n ≤ (k : ℝ) := Nat.le_ceil _
      linarith
    exact_mod_cast h
  have hkr : r ≤ k := by omega
  have key : k ^ 2 ≤ 4 * (r * (k-r)) + 1 := by
    have a : (k : ℤ) ≤ 2 * r := by exact_mod_cast small
    have b : (2 : ℤ) * r ≤ k + 1 := by exact_mod_cast (show 2*r ≤ k+1 by omega)
    zify [hkr]
    nlinarith
  change n ≤ r * (k-r)
  omega

theorem formula {n : ℕ} (hn : 0 < n) : cost n = bound n := by
  have hr : 0 < side n := Nat.ceil_pos.mpr (by positivity)
  have hp : 0 < (side n : ℝ) := by exact_mod_cast hr
  have h : n ≤ side n * ⌈(n : ℝ) / side n⌉₊ := by
    have ht := (div_le_iff₀ hp).mp (Nat.le_ceil ((n : ℝ) / side n))
    rw [mul_comm]
    exact_mod_cast ht
  have hle := side_le n
  apply le_antisymm _ (lower h)
  have hq : ⌈(n : ℝ) / side n⌉₊ ≤ bound n - side n := by
    rw [Nat.ceil_le, div_le_iff₀ hp, mul_comm]
    exact_mod_cast sharp n
  omega

theorem minimum {n : ℕ} (hn : 0 < n) :
    IsLeast {s : ℕ | ∃ x y : ℕ, n ≤ x*y ∧ s = x+y} (cost n) := by
  rw [formula hn]
  have h := side_le n
  refine ⟨⟨_,_,sharp n,(Nat.add_sub_of_le h).symm⟩, ?_⟩
  rintro s ⟨x,y,hxy,rfl⟩
  exact lower hxy

theorem pair {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    cost (x*y) = x+y ↔ ((x : ℤ)-y)^2 < 2*((x : ℤ)+y)-1 := by
  rw [formula (Nat.mul_pos hx hy)]
  have h : bound (x*y) ≤ x+y := lower le_rfl
  have hr : bound (x*y) = x+y ↔ ¬bound (x*y) ≤ x+y-1 := by omega
  rw [hr,threshold,not_le]
  have hs : 1 ≤ x+y := by omega
  zify [hs]
  constructor <;> intro e <;> nlinarith

#print axioms formula
#print axioms minimum
#print axioms pair
end CornerCost
end
