/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The real-variable consequence of the elementary, exact counting theorem.
  Requires A403651.lean and mathlib v4.37.1.
-/
import A403651
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Greedy
noncomputable section
open Filter Asymptotics

def phi : ℝ := (1 + Real.sqrt 5) / 2
def theta : ℝ := Real.log phi / Real.log 2

theorem phi_bounds : 1 < phi ∧ phi ≤ 13/8 ∧ phi^2 = phi+1 := by
  unfold phi
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have pos := Real.sqrt_nonneg (5:ℝ)
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem phi_one : 1 < phi := phi_bounds.1
theorem phi_pos : 0 < phi := lt_trans zero_lt_one phi_one

theorem theta_pos : 0 < theta :=
  div_pos (Real.log_pos phi_one) (Real.log_pos (by norm_num))

theorem two_pow_theta : (2:ℝ)^theta = phi := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have t := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have e : Real.log 2 * theta = Real.log phi := by
    unfold theta
    rw [mul_comm,div_mul_cancel₀ _ t.ne']
  rw [e,Real.exp_log phi_pos]

theorem scaled_pow (m : ℕ) : ((2:ℝ)^m)^theta = phi^m := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    Real.rpow_mul_natCast (by norm_num),two_pow_theta]

theorem phi_step (m : ℕ) : phi^(m+2) = phi^m + phi^(m+1) := by
  rw [pow_add,phi_bounds.2.2,pow_succ]
  ring

theorem compare_fib (m : ℕ) :
    (fib (m+1) : ℝ) ≤ phi^m ∧ phi^m ≤ (fib (m+2) : ℝ) := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [fib]
  | one =>
    change ((1:ℕ) : ℝ) ≤ phi^1 ∧ phi^1 ≤ ((2:ℕ) : ℝ)
    norm_num
    constructor
    · exact phi_one.le
    · linarith [phi_bounds.2.1]
  | more m ih jh =>
    rw [phi_step m,show fib (m+2+1) = fib (m+1) + fib (m+1+1) by rfl,
        show fib (m+2+2) = fib (m+2) + fib (m+1+2) by rfl,Nat.cast_add,Nat.cast_add]
    exact ⟨add_le_add ih.1 jh.1,add_le_add ih.2 jh.2⟩

theorem fib_three {m : ℕ} (h : 4 ≤ m) : 3 ≤ fib m := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m lo ih =>
    have low : 4 ≤ m := lo
    obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
    rw [show fib (n+1+1) = fib n + fib (n+1) by rfl]
    omega

theorem window {n : ℕ} (h : 191 ≤ n) :
    ∃ m : ℕ, 4 ≤ m ∧ 12*2^m ≤ n+1 ∧ n+1 ≤ 12*2^(m+1) := by
  induction h with
  | refl => exact ⟨4,by norm_num,by norm_num,by norm_num⟩
  | @step n _ ih =>
    obtain ⟨m,l,a,b⟩ := ih
    by_cases e : n+1+1 ≤ 12*2^(m+1)
    · exact ⟨m,l,by omega,e⟩
    · exact ⟨m+1,by omega,by omega,by rw [pow_succ 2 (m+1)]; omega⟩

lemma phi_seven : phi^7 ≤ 32 := by
  calc
    _ ≤ ((13:ℝ)/8)^7 := pow_le_pow_left₀ phi_pos.le phi_bounds.2.1 7
    _ ≤ 32 := by norm_num

lemma window_lower {m n : ℕ} (lo : 12*2^m ≤ n+1) {x : ℝ} (le : (n:ℝ) ≤ x) :
    (fib (m+1) : ℝ) + 1 ≤ x^theta := by
  have hp : 0 < (2:ℕ)^m := by positivity
  have small : (2:ℕ)^(m+2) ≤ n := by rw [pow_add]; omega
  have cmp : (2:ℝ)^(m+2) ≤ (n:ℝ) := by exact_mod_cast small
  calc
    _ ≤ phi^m + phi^(m+1) := add_le_add (compare_fib m).1 (one_le_pow₀ phi_one.le)
    _ = ((2:ℝ)^(m+2))^theta := by rw [scaled_pow,phi_step]
    _ ≤ x^theta := Real.rpow_le_rpow (by positivity) (cmp.trans le) theta_pos.le

lemma window_upper {m n : ℕ} (large : 4 ≤ m) (hi : n+1 ≤ 12*2^(m+1))
    {x : ℝ} (pos : 0 ≤ x) (lt : x < (n:ℝ)+1) :
    x^theta ≤ 32 * (fib m : ℝ) := by
  have big : n+1 ≤ (2:ℕ)^(m+5) := by rw [pow_add]; rw [pow_succ] at hi; omega
  have cmp : (n:ℝ)+1 ≤ (2:ℝ)^(m+5) := by exact_mod_cast big
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
  calc
    _ ≤ ((2:ℝ)^(k+2+5))^theta := Real.rpow_le_rpow pos (le_trans lt.le cmp) theta_pos.le
    _ = phi^7 * phi^k := by rw [scaled_pow,show k+2+5=7+k by omega,pow_add]
    _ ≤ 32 * (fib (k+2) : ℝ) :=
      mul_le_mul phi_seven (compare_fib k).2 (pow_nonneg phi_pos.le _) (by norm_num)

/-- The signed shortfall from density three quarters, for real cutoffs. -/
def deficit (x : ℝ) : ℝ := 3*x/4 - (A ⌊x⌋₊ : ℝ)

/-- Both constants and the onset are explicit. -/
theorem real_bounds (x : ℝ) (hx : 191 ≤ x) :
    x^theta / 64 ≤ deficit x ∧ deficit x ≤ x^theta := by
  let n := ⌊x⌋₊
  have pos : 0 ≤ x := by linarith
  have le : (n:ℝ) ≤ x := Nat.floor_le pos
  have lt : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  have large : 191 ≤ n := by
    apply Nat.le_floor
    norm_num
    exact hx
  obtain ⟨m,hm,lo,hi⟩ := window large
  obtain ⟨a,b⟩ := fibonacci_band m n lo hi
  have p : 4*(A n:ℝ) + 4*(fib m:ℝ) ≤ 3*(n:ℝ) + 6 := by exact_mod_cast a
  have q : 3*(n:ℝ) ≤ 4*(A n:ℝ) + 4*(fib (m+1):ℝ) := by exact_mod_cast b
  have r : 3 ≤ (fib m:ℝ) := by exact_mod_cast fib_three hm
  have lower := window_lower lo le
  have upper := window_upper hm hi pos lt
  change x^theta / 64 ≤ 3*x/4 - (A n:ℝ) ∧ 3*x/4 - (A n:ℝ) ≤ x^theta
  constructor <;> linarith

theorem exact_order : deficit =Θ[atTop] (fun x : ℝ => x^theta) := by
  have ev : ∀ᶠ x : ℝ in atTop, 191 ≤ x := eventually_ge_atTop _
  constructor
  · apply IsBigO.of_bound 1
    filter_upwards [ev] with x hx
    have h := real_bounds x hx
    have p := Real.rpow_nonneg (show 0 ≤ x by linarith) theta
    have q : 0 ≤ deficit x := by linarith
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg q,abs_of_nonneg p,one_mul]
    exact h.2
  · apply IsBigO.of_bound 64
    filter_upwards [ev] with x hx
    have h := real_bounds x hx
    have p := Real.rpow_nonneg (show 0 ≤ x by linarith) theta
    have q : 0 ≤ deficit x := by linarith
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg p,abs_of_nonneg q]
    linarith

/-- The exact sign convention of the error in A403651. -/
theorem conjectured_error :
    (fun x : ℝ => (A ⌊x⌋₊ : ℝ) - 3*x/4) =O[atTop] (fun x : ℝ => x^theta) := by
  have h : (fun x : ℝ => (A ⌊x⌋₊ : ℝ) - 3*x/4) = (fun x : ℝ => -deficit x) := by
    funext x
    unfold deficit
    exact (neg_sub _ _).symm
  rw [h]
  exact exact_order.1.neg_left

#print axioms real_bounds
#print axioms exact_order
#print axioms conjectured_error

end
end Greedy

