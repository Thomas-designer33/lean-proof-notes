/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The growth exponent of Wagner Martins's A364090 is the golden ratio.
  A term of size m contributes m increments of size m. Prefix sums and
  sums of squares let us control both ends of a partially used block.
-/
module
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace MartinsGrowth
open Finset Filter
open scoped goldenRatio Topology

/-- Index of the current block, followed by the number of increments already used. -/
structure State (n : ℕ) where
  k : ℕ
  used : ℕ
  bound : k ≤ n

mutual
  /-- Zero-based terms. The two initial ones are u 0 and u 1. -/
  def u : ℕ → ℕ
    | 0 => 1
    | 1 => 1
    | n+2 => u (n+1) + u (cursor n).k
  termination_by n => n
  decreasing_by
    all_goals
      first | omega | exact Nat.lt_succ_of_le (Nat.le.step (State.bound _))

  def cursor : (n : ℕ) → State n
    | 0 => ⟨0,0,le_rfl⟩
    | n+1 =>
      let c := cursor n
      if c.used + 1 < u c.k then
        ⟨c.k,c.used+1,Nat.le.step c.bound⟩
      else
        ⟨c.k+1,0,Nat.succ_le_succ c.bound⟩
  termination_by n => n
  decreasing_by
    all_goals
      first | omega | exact Nat.lt_succ_of_le (State.bound _)

end

def idx : ℕ → ℕ
  | 0 => 0
  | n+1 => (cursor n).k

def S (k : ℕ) := ∑ i ∈ range k, u i
def T (k : ℕ) := ∑ i ∈ range k, u i ^ 2

theorem idx_lt (n : ℕ) : idx (n+1) < n+1 := Nat.lt_succ_of_le (cursor n).bound

theorem idx_mono : Monotone idx := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [idx,idx,cursor]
    dsimp
    split <;> simp

theorem u_mono : Monotone u := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => rw [u,u]
  | succ n => rw [u]; exact Nat.le_add_right _ _

theorem one_le (n : ℕ) : 1 ≤ u n := by
  have := u_mono (Nat.zero_le n)
  rwa [u] at this

theorem step (n : ℕ) : u (n+1) ≤ u n + u (idx n) := by
  cases n with
  | zero => simp [u,idx]
  | succ n => rw [u,idx]

theorem S_next (n : ℕ) : S (n+1) = S n + u n := sum_range_succ _ _
theorem T_next (n : ℕ) : T (n+1) = T n + u n ^ 2 := sum_range_succ _ _


/-- Position and accumulated value inside a block, including partial blocks. -/
theorem cursor_spec (n : ℕ) :
    (cursor n).used < u (cursor n).k ∧
    n = S (cursor n).k + (cursor n).used ∧
    u (n+1) = 1 + T (cursor n).k + (cursor n).used * u (cursor n).k := by
  induction n with
  | zero => simp [cursor, S, T, u]
  | succ n ih =>
    obtain ⟨lt,pos,val⟩ := ih
    rw [cursor, u]
    dsimp
    split
    · rename_i hs
      dsimp only
      refine ⟨hs, by omega, ?_⟩
      rw [val]
      ring
    · simp only [S_next, T_next, zero_mul, add_zero]
      have eq : (cursor n).used + 1 = u (cursor n).k := by omega
      refine ⟨one_le _, by omega, ?_⟩
      rw [val, ← eq]
      ring

private theorem cauchy (r k : ℕ) :
    (2 + S k + r)^2 ≤ (4 + T k + r^2) * (k + 2) := by
  let w : ℕ → ℕ
    | 0 => 2
    | 1 => r
    | i+2 => u i
  have h := sum_mul_sq_le_sq_mul_sq (range (k+2)) w (fun _ => 1)
  simp only [mul_one, one_pow, sum_const, card_range, smul_eq_mul] at h
  rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ'] at h
  change (S k + r + 2)^2 ≤ (T k + r^2 + 2^2) * (k+2) at h
  linarith only [h]

theorem lower_moment (n : ℕ) : (n+1)^2 ≤ 8 * (idx n + 1) * u n := by
  cases n with
  | zero => simp [idx,u]
  | succ n =>
    obtain ⟨h,p,v⟩ := cursor_spec n
    have hc := cauchy (cursor n).used (cursor n).k
    have hi : 4 + T (cursor n).k + (cursor n).used^2 ≤ 4 * u (n+1) := by
      rw [v]
      nlinarith only [Nat.zero_le (T (cursor n).k),
        Nat.mul_le_mul_left (cursor n).used h.le, Nat.zero_le ((cursor n).used * u (cursor n).k)]
    rw [idx, show n+1+1 = 2 + S (cursor n).k + (cursor n).used by omega]
    calc
      _ ≤ _ := hc
      _ ≤ 4 * u (n+1) * (2 * ((cursor n).k + 1)) := Nat.mul_le_mul hi (by omega)
      _ = _ := by ring

theorem mass (n : ℕ) : S (idx n) ≤ n+1 := by
  cases n with
  | zero => simp [idx,S]
  | succ n =>
    have h := (cursor_spec n).2.1
    rw [idx]
    omega

private theorem tail_mass {j k : ℕ} (h : j ≤ k) : (k-j) * u j ≤ S k := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    rw [S_next, Nat.succ_sub h, Nat.succ_mul]
    exact Nat.add_le_add ih (u_mono h)

/-- Half the completed blocks already supply a lower bound for their total length. -/
theorem half_mass (n : ℕ) : (idx n+1) * u (idx n / 2) ≤ 4 * (n+1) := by
  by_cases h : idx n = 0
  · simp [h,u]
    omega
  · have a := tail_mass (Nat.div_le_self (idx n) 2)
    have b := Nat.mul_le_mul_right (u (idx n / 2))
      (show idx n + 1 ≤ 4 * (idx n - idx n / 2) by omega)
    rw [mul_assoc] at b
    exact b.trans (Nat.mul_le_mul_left 4 (a.trans (mass n)))

private theorem moment_le (k : ℕ) : T k ≤ S k * u k := by
  unfold T S
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [pow_two]
  exact Nat.mul_le_mul_left _ (u_mono (mem_range.mp hi).le)

theorem term_le (n : ℕ) : u n ≤ (n+1) * u (idx n) := by
  cases n with
  | zero => simp [idx,u]
  | succ n =>
    obtain ⟨_, p, v⟩ := cursor_spec n
    rw [idx,v,show n+1+1 = S (cursor n).k + (cursor n).used + 2 by omega]
    linarith only [one_le (cursor n).k, moment_le (cursor n).k]

/-- Telescoping the squares loses only a constant. Every increment up to
    k is bounded both by the old value and by the current slope u (idx k). -/
theorem square_le (k : ℕ) : u k ^ 2 ≤ 1 + 3 * S k * u (idx k) := by
  induction k with
  | zero => simp [S,u]
  | succ k ih =>
    have b : idx k ≤ k := by
      cases k with
      | zero => exact le_rfl
      | succ k => exact (idx_lt k).le
    have h := u_mono b
    have g := u_mono (idx_mono (Nat.le_succ k))
    have q := Nat.pow_le_pow_left (step k) 2
    have c := Nat.mul_le_mul_right (u (idx k)) h
    have d := Nat.mul_le_mul_left (S (k+1)) g
    rw [S_next] at d ⊢
    linarith only [ih, q, c, d]

theorem upper_moment (n : ℕ) :
    u n ^ 2 ≤ 4 * (n+1)^3 * u (idx (idx n)) := by
  have h := square_le (idx n)
  have m := Nat.mul_le_mul_right (u (idx (idx n))) (mass n)
  have a : u (idx n)^2 ≤ 4 * (n+1) * u (idx (idx n)) := by
    linarith only [h, m, one_le (idx (idx n)), Nat.zero_le (n * u (idx (idx n)))]
  calc
    _ ≤ ((n+1) * u (idx n))^2 := Nat.pow_le_pow_left (term_le n) _
    _ = (n+1)^2 * (u (idx n)^2) := mul_pow _ _ _
    _ ≤ (n+1)^2 * (4 * (n+1) * u (idx (idx n))) := Nat.mul_le_mul_left _ a
    _ = _ := by ring

noncomputable section

/-- Logarithms in the remainder are natural. X uses the original one-based index. -/
def L (n : ℕ) := Real.log n
def X (n : ℕ) := L (n+1)
def Y (n : ℕ) := L (u n)
def β : ℝ := 2 - φ

private theorem log_mono {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : L x ≤ L y :=
  Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

private theorem log_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    L (x*y) = L x + L y := by
  unfold L
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

private theorem log_pow (x n : ℕ) : L (x^n) = n * L x := by
  unfold L
  rw [Nat.cast_pow, Real.log_pow]

private theorem log2 : 0 ≤ L 2 := Real.log_natCast_nonneg _

private theorem low_log (n : ℕ) : 2 * X n ≤ 3 * L 2 + X (idx n) + Y n := by
  have h := log_mono (by positivity) (lower_moment n)
  rw [log_pow, log_mul (by positivity) (one_le n), log_mul (by omega) (by omega),
    show 8 = (2:ℕ)^3 by rfl, log_pow] at h
  norm_num at h
  exact h

private theorem high_log (n : ℕ) :
    2 * Y n ≤ 2 * L 2 + 3 * X n + Y (idx (idx n)) := by
  have hp := one_le n
  have h := log_mono (by positivity) (upper_moment n)
  rw [log_pow, log_mul (by positivity) (one_le _), log_mul (by omega) (by positivity),
    show 4 = (2:ℕ)^2 by rfl, log_pow, log_pow] at h
  norm_num at h
  exact h

private theorem half_log (n : ℕ) :
    X (idx n) + Y (idx n / 2) ≤ 2 * L 2 + X n := by
  have hp := one_le (idx n / 2)
  have h := log_mono (Nat.mul_pos (Nat.succ_pos _) hp) (half_mass n)
  rw [log_mul (by omega) hp, log_mul (by omega) (by omega),
    show 4 = (2:ℕ)^2 by rfl, log_pow] at h
  norm_num at h
  exact h

private theorem half_index (k : ℕ) : X k ≤ L 2 + X (k/2) := by
  have h := log_mono (show 0 < k+1 by omega) (show k+1 ≤ 2 * (k/2+1) by omega)
  rw [log_mul (by omega) (by omega)] at h
  exact h

private theorem beta_pos : 0 ≤ β := sub_nonneg.mpr Real.goldenRatio_lt_two.le

private theorem beta_half : β ≤ 1/2 := by
  unfold β
  by_contra h
  have e : φ ≤ 3/2 := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left e Real.goldenRatio_pos.le, Real.goldenRatio_sq, e]

private theorem beta_identity : β * (1 + φ) = 1 := by
  unfold β
  linarith only [Real.goldenRatio_sq]

private theorem beta_twice : φ * β^2 = 2 * φ - 3 := by
  unfold β
  linear_combination (φ - 3) * Real.goldenRatio_sq

/-- The block index is at most a constant times the original index to the power β. -/
private theorem slow (n : ℕ)
    (hyp : φ * X (idx n / 2) - 10 * L 2 ≤ Y (idx n / 2)) :
    X (idx n) ≤ β * X n + 7 * L 2 := by
  have h : (1+φ) * X (idx n) ≤ X n + 14 * L 2 := by
    linarith only [hyp, half_log n,
      mul_le_mul_of_nonneg_left (half_index (idx n)) Real.goldenRatio_pos.le,
      mul_le_mul_of_nonneg_right Real.goldenRatio_lt_two.le log2]
  have d := mul_le_mul_of_nonneg_left h beta_pos
  rw [← mul_assoc, beta_identity, one_mul] at d
  linarith only [d,mul_le_mul_of_nonneg_right beta_half log2]

private theorem earlier {n : ℕ} (h : 0 < n) : idx n < n := by
  cases n with
  | zero => omega
  | succ n => exact idx_lt n

theorem log_lower (n : ℕ) : φ * X n - 10 * L 2 ≤ Y n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      have hx : X 0 = 0 := by simp [X,L]
      have hy : Y 0 = 0 := by simp [Y,u,L]
      rw [hx,hy]
      linarith only [log2]
    have ht := earlier (show 0 < n by omega)
    have hidx := slow n (ih _ (by omega))
    unfold β at hidx
    linarith only [hidx,low_log n]

theorem idx_log (n : ℕ) : X (idx n) ≤ β * X n + 7 * L 2 :=
  slow n (log_lower _)

theorem log_upper (n : ℕ) : Y n ≤ φ * X n + 26 * L 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      have hx : X 0 = 0 := by simp [X,L]
      have hy : Y 0 = 0 := by simp [Y,u,L]
      rw [hx,hy]
      linarith only [log2]
    have ht := earlier (show 0 < n by omega)
    have hu := idx_mono ht.le
    have e : X (idx (idx n)) ≤ β^2 * X n + 12 * L 2 := by
      linarith only [idx_log (idx n), mul_le_mul_of_nonneg_left (idx_log n) beta_pos,
        mul_le_mul_of_nonneg_right beta_half log2, log2]
    have t := mul_le_mul_of_nonneg_left e Real.goldenRatio_pos.le
    rw [mul_add, ← mul_assoc, beta_twice] at t
    linarith only [ih (idx (idx n)) (by omega), t, high_log n,
      mul_le_mul_of_nonneg_right Real.goldenRatio_lt_two.le log2]

/-- The original convention starts at index one. -/
def a (n : ℕ) : ℕ := u (n - 1)

theorem log_bounds {n : ℕ} (hn : 0 < n) :
    φ * Real.log n - 10 * Real.log 2 ≤ Real.log (a n) ∧
    Real.log (a n) ≤ φ * Real.log n + 26 * Real.log 2 := by
  have h := And.intro (log_lower (n-1)) (log_upper (n-1))
  simpa only [X,Y,L,a,Nat.sub_add_cancel hn,Nat.cast_ofNat] using h

/-- Uniform two-sided power bounds, also at the interior of every block. -/
theorem power_bounds {n : ℕ} (hn : 0 < n) :
    (n:ℝ)^φ ≤ 2^10 * (a n:ℝ) ∧ (a n:ℝ) ≤ 2^26 * (n:ℝ)^φ := by
  have ha : 0 < (a n:ℝ) := by exact_mod_cast (show 0 < a n from one_le _)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := log_bounds hn
  constructor
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hp]
    norm_num
    linarith only [h.1]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hp]
    norm_num
    linarith only [h.2]

/-- Wagner Martins's logarithmic growth question, with its exact limit. -/
theorem martins :
    Tendsto (fun n : ℕ => Real.log (a n) / Real.log n) atTop (𝓝 φ) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have squeeze (c : ℝ) :
      Tendsto (fun n : ℕ => φ + c / Real.log n) atTop (𝓝 φ) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := φ)).add
      ((tendsto_const_nhds (x := c)).div_atTop ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (squeeze (-10 * Real.log 2))
    (squeeze (26 * Real.log 2))
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have h := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    rw [le_div_iff₀ h, add_mul, div_mul_cancel₀ _ h.ne']
    linarith only [(log_bounds (show 0 < n by omega)).1]
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have h := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    rw [div_le_iff₀ h, add_mul, div_mul_cancel₀ _ h.ne']
    exact (log_bounds (by omega)).2

#print axioms cursor_spec
#print axioms lower_moment
#print axioms half_mass
#print axioms square_le
#print axioms upper_moment
#print axioms log_lower
#print axioms log_upper
#print axioms power_bounds
#print axioms martins

end
end MartinsGrowth
end
