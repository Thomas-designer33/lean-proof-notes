/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A cosine threshold with two possible increments. Clark Kimberling, A248359.
  The proof keeps a scaled Taylor error until the integrality argument.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace CosineStep
open Real Filter Finset
noncomputable section

def C : ℝ := π^2/2
def B (x : ℝ) := x^2 * (1 - cos (π/x))

theorem constants : 49/10 < C ∧ C < 5 ∧ π^4/24 < 9/2 := by
  have h : π^2 < 10 := by nlinarith [pi_pos, pi_lt_d2]
  unfold C
  refine ⟨?_,by linarith,?_⟩
  · nlinarith [pi_gt_d2]
  · nlinarith [sq_nonneg π]

theorem sandwich {x : ℝ} (hx : 1 ≤ x) :
    2 ≤ B x ∧ B x < C ∧ x^2 * (C - B x) < 9/2 := by
  have xp : 0 < x := by linarith
  have arg : |π/x| ≤ π := by
    rw [abs_of_pos (by positivity), div_le_iff₀ xp]
    nlinarith [pi_pos]
  have t := cos_le_one_sub_mul_cos_sq arg
  have s := one_sub_sq_div_two_lt_cos (show π/x ≠ 0 by positivity)
  have r := cos_le_one_sub_sq_div_two_add_pow_four (π/x)
  have z : x^2 * (2 / π^2 * (π/x)^2) = 2 := by field_simp
  have w : x^2 * ((π/x)^2 / 2) = C := by unfold C; field_simp
  have y : x^2 * (x^2 * ((π/x)^4 / 24)) = π^4/24 := by field_simp
  unfold B
  refine ⟨?_,?_,?_⟩
  · rw [← z]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)
  · rw [← w]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  · apply lt_of_le_of_lt _ constants.2.2
    rw [← y,← w,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)

theorem error {x n : ℝ} (hx : 1 ≤ x) (hi : 2 < x → 3 ≤ x) (hn : 1 ≤ n) (p : B x * n < x) :
    n * (C * n - x) < 3/10 := by
  obtain ⟨lower,_,est⟩ := sandwich hx
  have h₁ : 2 * n < x := by nlinarith
  have h₂ : 4 < B x := by
    by_contra! hf
    have hxi := hi (by linarith)
    have hx2 : 9 ≤ x^2 := by nlinarith
    have bad := mul_le_mul hx2 (show 9/10 ≤ C - B x by linarith [constants.1])
      (by norm_num) (sq_nonneg x)
    linarith
  have h₃ : 4 * n < x := by nlinarith
  have h₄ : 16 * n^2 ≤ x^2 := by nlinarith
  have h₅ := mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr (sandwich hx).2.1.le)
  nlinarith [mul_lt_mul_of_pos_left p (show 0 < n by linarith)]

def good (n k : ℕ) : Prop :=
  0 < k ∧ 1 < cos (π / (k : ℝ)) + 1 / ((k : ℝ) * n)

theorem test {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    good n k ↔ B k * n < k := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  unfold good B
  rw [and_iff_right hk, add_comm (cos _) _, ← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)]
  rw [← mul_lt_mul_iff_right₀ hp]
  ring_nf

def a (n : ℕ) := sInf {k | good n k}
theorem accepts {n k : ℕ} (hn : 0 < n) (hk : C * n ≤ (k : ℝ)) : good n k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have pk : (0 : ℝ) < k := lt_of_lt_of_le (mul_pos (by linarith [constants.1]) hn') hk
  have hk' : 0 < k := by exact_mod_cast pk
  apply (test hn hk').mpr
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (sandwich (x := k) (by exact_mod_cast hk')).2.1 hn') hk

theorem least {n : ℕ} (hn : 0 < n) : IsLeast {k | good n k} (a n) := by
  have t : good n ⌈C * n⌉₊ := accepts hn (Nat.le_ceil _)
  exact ⟨Nat.sInf_mem ⟨_,t⟩,fun _ h => Nat.sInf_le h⟩

theorem close {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (C * n - a n) < 3/10 ∧ (a n : ℝ) < C * n + 1 := by
  have h : good n (a n) := (least hn).1
  constructor
  · apply error _ _ _ ((test hn h.1).mp h)
    · exact_mod_cast h.1
    · intro h2
      have : 2 < a n := by exact_mod_cast h2
      exact_mod_cast this
    · exact_mod_cast hn
  · have le : a n ≤ ⌈C * n⌉₊ := (least hn).2 (accepts hn (Nat.le_ceil _))
    exact lt_of_le_of_lt (by exact_mod_cast le : (a n : ℝ) ≤ ↑⌈C * n⌉₊)
      (Nat.ceil_lt_add_one (mul_nonneg (by linarith [constants.1]) (by positivity)))

theorem coarse {n : ℕ} (hn : 0 < n) : C * n - (a n : ℝ) < 3/10 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! b
  have t := mul_le_mul h b (by norm_num) (by positivity)
  linarith [(close hn).1]

theorem jump {n : ℕ} (hn : 0 < n) :
    a (n+1) = a n + 4 ∨ a (n+1) = a n + 5 := by
  have h := close hn
  have u := coarse (Nat.succ_pos n)
  push_cast at u
  have lo : a n + 3 < a (n+1) := by
    have : (a n : ℝ) + 3 < a (n+1) := by linarith [h.2,constants.1]
    exact_mod_cast this
  have hi : a (n+1) ≤ a n + 5 := by
    apply (least (Nat.succ_pos n)).2
    apply accepts (Nat.succ_pos n)
    push_cast
    by_contra! bad
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have lt : a n < 5 * n := by
      have t := mul_lt_mul_of_pos_right constants.2.1 (show (0 : ℝ) < n + 1 by positivity)
      have : (a n : ℝ) < 5 * n := by linarith
      exact_mod_cast this
    have lin : (a n : ℝ) + 1 ≤ 5 * n := by exact_mod_cast lt
    have d : 7/10 < (5 - C) * n := by linarith [coarse hn]
    linarith [h.1,mul_lt_mul_of_pos_left bad hn']
  omega

def fives (m : ℕ) : ℝ :=
  ∑ i ∈ range m, if a (i+2) = a (i+1) + 5 then (1 : ℝ) else 0

theorem initial : a 1 = 5 := by
  have s := coarse (show 0 < 1 by omega)
  have t := (close (show 0 < 1 by omega)).2
  norm_num at s t
  have d : (4:ℝ) < a 1 := by linarith [constants.1]
  have e : (a 1 : ℝ) < 6 := by linarith [constants.2.1]
  have : 4 < a 1 := by exact_mod_cast d
  have : a 1 < 6 := by exact_mod_cast e
  omega

theorem count (m : ℕ) : (a (m+1) : ℝ) = 5 + 4*m + fives m := by
  induction m with
  | zero => simp [fives,initial]
  | succ m ih =>
    have w : fives (m+1) = fives m + (if a (m+2) = a (m+1) + 5 then (1:ℝ) else 0) :=
      sum_range_succ _ _
    rw [w]
    have cases' : a (m+2) = a (m+1) + 4 ∨ a (m+2) = a (m+1) + 5 := jump (Nat.succ_pos m)
    rcases cases' with h | h
    · rw [ite_eq_right (by omega),h]
      push_cast
      linarith
    · rw [ite_eq_left h,h]
      push_cast
      linarith

theorem discrepancy (m : ℕ) : |fives m - (C-4)*m| < 1 := by
  have b := coarse (Nat.succ_pos m)
  have u := (close (Nat.succ_pos m)).2
  push_cast at b u
  rw [abs_lt]
  constructor <;> linarith [count m,constants.1,constants.2.1]

theorem density : Tendsto (fun m : ℕ => fives m / m) atTop (nhds (C-4)) := by
  have lo : Tendsto (fun m : ℕ => (C-4) - 1 / (m : ℝ)) atTop (nhds (C-4)) := by
    simpa using (tendsto_const_nhds (x := C-4)).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hi : Tendsto (fun m : ℕ => (C-4) + 1 / (m : ℝ)) atTop (nhds (C-4)) := by
    simpa using (tendsto_const_nhds (x := C-4)).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have s := abs_lt.mp (discrepancy m)
    have mp : (0 : ℝ) < m := by exact_mod_cast hm
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have s := abs_lt.mp (discrepancy m)
    have mp : (0 : ℝ) < m := by exact_mod_cast hm
    field_simp
    linarith

#print axioms density
#print axioms sandwich
#print axioms least
#print axioms close
#print axioms jump
#print axioms discrepancy

end
end CosineStep
end
