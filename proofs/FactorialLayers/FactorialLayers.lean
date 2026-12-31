/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A falling-factorial filtration for diagonal sums.
  A246689 (Peter Bala), using the product-sum form of its exponential generating function.
-/
module
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace FactorialLayers
open Polynomial Finset
noncomputable section

def block (m : ℕ) : ℕ[X] := ∏ j ∈ range m, (1 + X + C (j+1) * X^2)

theorem step (m : ℕ) :
    block (m+1) = block m + block m * X + C (m+1) * (block m * X^2) := by
  unfold block
  rw [prod_range_succ]
  ring

theorem front (m : ℕ) :
    (block m).coeff 0 = 1 ∧ (block m).coeff 1 = m ∧ (block m).coeff 2 = m^2 := by
  induction m with
  | zero =>
    rw [show block 0 = 1 by simp [block]]
    simp only [Polynomial.coeff_one]
    norm_num
  | succ m ih =>
    rw [step]
    obtain ⟨h₀,h₁,h₂⟩ := ih
    have u₁ : (block m * X).coeff 1 = 1 := (coeff_mul_X _ 0).trans h₀
    have u₂ : (block m * X).coeff 2 = m := (coeff_mul_X _ 1).trans h₁
    simp only [coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X_zero,u₁,u₂,h₀,h₁,h₂]
    norm_num [h₀]
    ring

def diag (P : ℕ → ℕ[X]) (n k : ℕ) : ℕ :=
  n.descFactorial k * (P (n-k)).coeff k

def entry (P : ℕ → ℕ[X]) (n : ℕ) := ∑ k ∈ range (n+1), diag P n k

theorem egf (P : ℕ → ℕ[X]) (n : ℕ) :
    (entry P n : ℚ) / n.factorial =
      ∑ m ∈ range (n+1), ((P m).coeff (n-m) : ℚ) / m.factorial := by
  rw [← sum_range_reflect (fun m => ((P m).coeff (n-m) : ℚ) / m.factorial) (n+1)]
  unfold entry
  rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine sum_congr rfl ?_
  intro k hk
  have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [show n+1-1-k = n-k by omega, Nat.sub_sub_self h, diag, Nat.cast_mul]
  have hd : (0:ℚ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hk' : (0:ℚ) < (n-k).factorial := by exact_mod_cast (n-k).factorial_pos
  have hm : ((n-k).factorial : ℚ) * n.descFactorial k = n.factorial :=
    by exact_mod_cast Nat.factorial_mul_descFactorial h
  rw [div_eq_div_iff hd.ne' hk'.ne', ← hm]
  ring

theorem truncate (P : ℕ → ℕ[X]) {n r : ℕ} (hr : r ≤ n+1) :
    entry P n ≡ ∑ k ∈ range r, diag P n k [MOD n.descFactorial r] := by
  unfold entry
  conv_lhs => rw [← Nat.add_sub_of_le hr, sum_range_add]
  symm
  rw [Nat.left_modEq_add_iff]
  apply Finset.dvd_sum
  intro i _
  exact dvd_mul_of_dvd_left
    (dvd_of_mul_left_eq _ (Nat.descFactorial_mul_descFactorial (show r ≤ r+i by omega))) _

theorem bala {n : ℕ} (hn : 2 ≤ n) : entry block n ≡ 1 [MOD n*(n-1)] := by
  have h := truncate block (n := n) (r := 2) (by omega)
  have h₂ : n.descFactorial 2 = n*(n-1) := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_one,mul_comm]
  rw [h₂,sum_range_succ,sum_range_succ,sum_range_zero,zero_add] at h
  simp only [diag,Nat.descFactorial_zero,Nat.descFactorial_one,Nat.sub_zero,
    (front n).1,(front (n-1)).2.1,one_mul] at h
  exact h.trans (Nat.left_modEq_add_iff.mpr (dvd_refl _)).symm

theorem stronger {n : ℕ} (hn : 3 ≤ n) :
    entry block n ≡ 1 + n*(n-1) [MOD n*(n-1)*(n-2)] := by
  have h := truncate block (n := n) (r := 3) (by omega)
  have h₂ : n.descFactorial 2 = n*(n-1) := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_one,mul_comm]
  have h₃ : n.descFactorial 3 = n*(n-1)*(n-2) := by
    rw [Nat.descFactorial_succ,h₂,mul_comm]
  rw [h₃,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zero_add] at h
  simp only [diag,h₂,Nat.descFactorial_zero,Nat.descFactorial_one,Nat.sub_zero,
    (front n).1,(front (n-1)).2.1,(front (n-2)).2.2,one_mul] at h
  apply h.trans
  symm
  rw [Nat.left_modEq_add_iff]
  exact ⟨n-2,by ring⟩

#print axioms egf
#print axioms truncate
#print axioms bala
#print axioms stronger
end
end FactorialLayers
end
