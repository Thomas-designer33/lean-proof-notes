/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A233470 and A234600. The time to balance an Ehrenfest urn.
  Adjacent averages give the exact mean. Bernoulli polynomials give
  a finite error bound at every order of the proposed expansion.
-/
module
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace UrnBalance
open Finset Filter Real
open scoped Topology

/-- Normalized adjacent differences of mean hitting times. -/
def gap (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => (1 + k * gap N k) / ((N : ℝ) - k)

def path (N k : ℕ) : ℝ := ∑ i ∈ range k, gap N (i+1)

private theorem path_succ (N k : ℕ) : path N (k+1) = path N k + gap N (k+1) :=
  sum_range_succ _ _

private theorem step {N k : ℕ} (h : k < N) :
    ((N : ℝ) - k) * gap N (k+1) = 1 + k * gap N k := by
  rw [gap, mul_div_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast h)))]

/-- Increasing the urn size by one makes the old differences adjacent averages. -/
theorem average (N k : ℕ) (h : k < N) :
    2 * gap N (k+1) = gap (N+1) (k+1) + gap (N+1) (k+2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have prev : (k : ℝ) * (2 * gap N k - (gap (N+1) k + gap (N+1) (k+1))) = 0 := by
      cases k with
      | zero => simp
      | succ k => rw [ih k (by omega) (by omega), sub_self, mul_zero]
    have b := step (show k < N+1 by omega)
    have c := step (show k+1 < N+1 by omega)
    push_cast at b c
    apply mul_left_cancel₀ (show (N : ℝ) - k ≠ 0 from sub_ne_zero.mpr
      (ne_of_gt (by exact_mod_cast h)))
    linear_combination 2 * step h - b - c + prev

private theorem bridge (N k : ℕ) (h : k ≤ N) :
    2 * path N k = 2 * path (N+1) k + gap (N+1) (k+1) - gap (N+1) 1 := by
  induction k with
  | zero => simp [path]
  | succ k ih =>
    rw [path_succ, path_succ]
    linear_combination ih (by omega) + average N k h

private theorem middle (n : ℕ) :
    gap (2*n+1) (n+1) = gap (2*n+2) (n+1) + gap (2*n+2) 1 := by
  have b := step (show n+1 < 2*n+2 by omega)
  have c := step (show 0 < 2*n+2 by omega)
  push_cast at b c
  apply mul_left_cancel₀ (show 2 * ((n : ℝ)+1) ≠ 0 by positivity)
  linear_combination ((n:ℝ)+1) * average (2*n+1) n (by omega) + b - c

theorem grow (n : ℕ) :
    2 * path (2*(n+1)) (n+1) = 2 * path (2*n) n + 1 / (2*(n:ℝ)+1) := by
  rw [show 2*(n+1)=2*n+2 by omega, path_succ]
  have a := bridge (2*n) n (by omega)
  have b := bridge (2*n+1) n (by omega)
  have c : gap (2*n+1) 1 = 1 / (2*(n:ℝ)+1) := by simp [gap]
  rw [middle, c] at a
  linear_combination -a - b

theorem harmonicPath (n : ℕ) :
    2 * path (2*n) n = (harmonic (2*n) : ℝ) - (harmonic n : ℝ) / 2 := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [grow, ih, show 2*(n+1)=2*n+1+1 by omega,
      harmonic_succ, harmonic_succ (2*n), harmonic_succ n]
    push_cast
    have e : 2 * (n:ℝ)+1+1 = 2 * ((n:ℝ)+1) := by ring
    rw [e, mul_inv]
    ring

#print axioms average
#print axioms grow
#print axioms harmonicPath

/-- The first-step operator, with absorption as soon as the bins balance. -/
def tick (n : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < n then 1 + (((2:ℝ)*n-k)*f (k+1) + k*f (k-1))/(2*n) else 0

/-- Expected number of steps spent before absorption or the t-step deadline. -/
def capped (n : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | t+1 => tick n (capped n t)

/-- Mean by increasing limits of the finite-horizon means. -/
def mean (n k : ℕ) : ℝ := ⨆ t, capped n t k

private theorem tick_mono (n : ℕ) {f g : ℕ → ℝ} (h : f ≤ g) : tick n f ≤ tick n g := by
  intro k
  unfold tick
  split
  next hk =>
    have h' : 0 ≤ (2:ℝ)*n-k := sub_nonneg.mpr (by exact_mod_cast (show k ≤ 2*n by omega))
    exact add_le_add_right (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (h _) h')
        (mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _))) (by positivity)) _
  next => exact le_rfl

private theorem increasing (n k : ℕ) : Monotone (fun t => capped n t k) := by
  have aux (t : ℕ) : capped n t ≤ capped n (t+1) := by
    induction t with
    | zero =>
      intro j
      simp [capped, tick]
      split <;> simp
    | succ t ih => exact tick_mono n ih
  exact monotone_nat_of_le_succ (fun t => aux t k)

private def potential (n k : ℕ) : ℝ :=
  if k < n then (2:ℝ)*n*(path (2*n) n - path (2*n) k) else 0

private theorem pot_eq {n k : ℕ} (h : k ≤ n) :
    potential n k = (2:ℝ)*n*(path (2*n) n - path (2*n) k) := by
  rcases h.eq_or_lt with h | h
  · simp [potential, h]
  · simp [potential, h]

private theorem pot_nonneg (n k : ℕ) : 0 ≤ potential n k := by
  unfold potential
  split
  next hk =>
    have hg (i : ℕ) (h : i ≤ 2*n) : 0 ≤ gap (2*n) i := by
      induction i with
      | zero => simp [gap]
      | succ i ih =>
        have u := ih (by omega)
        have v : 0 ≤ ((2*n : ℕ) : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast (show i ≤ 2*n by omega))
        rw [gap]
        positivity
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    apply sum_le_sum_of_subset_of_nonneg (range_mono hk.le)
    exact fun i hi _ => hg _ (by have := mem_range.mp hi; omega)
  next => exact le_rfl

private theorem tick_eq {n k : ℕ} (f : ℕ → ℝ) (h : k < n) :
    tick n f k = f k ↔
      ((2:ℝ)*n-k)*(f k-f (k+1)) = 2*(n:ℝ)+k*(f (k-1)-f k) := by
  have hn : 0 < n := by omega
  rw [tick, ite_eq_left h]
  rw [← eq_sub_iff_add_eq', div_eq_iff (show (2:ℝ)*n ≠ 0 by positivity)]
  constructor <;> intro hf <;> linarith

private theorem pot_fixed (n : ℕ) : tick n (potential n) = potential n := by
  funext k
  by_cases hk : k < n
  · rw [tick_eq _ hk, pot_eq hk.le, pot_eq (show k+1 ≤ n from hk),
      pot_eq (show k-1 ≤ n by omega), path_succ]
    have prev : (k:ℝ)*(path (2*n) k - path (2*n) (k-1)) = k * gap (2*n) k := by
      cases k with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, path_succ, add_sub_cancel_left]
    have e := step (show k < 2*n by omega)
    push_cast at e
    linear_combination (2:ℝ)*n*e - (2:ℝ)*n*prev
  · simp [tick, potential, hk]

theorem capped_limit (n k : ℕ) : Tendsto (fun t => capped n t k) atTop (𝓝 (mean n k)) := by
  have bound (t : ℕ) : capped n t ≤ potential n := by
    induction t with
    | zero => exact pot_nonneg n
    | succ t ih => exact (tick_mono n ih).trans_eq (pot_fixed n)
  apply tendsto_atTop_ciSup (increasing n k)
  exact ⟨potential n k, by rintro _ ⟨t, rfl⟩; exact bound t k⟩

theorem mean_fixed (n : ℕ) : tick n (mean n) = mean n := by
  funext k
  have e : Tendsto (fun t => capped n (t+1) k) atTop (𝓝 (mean n k)) :=
    (capped_limit n k).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique _ e
  simp only [capped, tick]
  split
  next =>
    exact tendsto_const_nhds.add
      (((tendsto_const_nhds.mul (capped_limit n (k+1))).add
        (tendsto_const_nhds.mul (capped_limit n (k-1)))).div_const _)
  next => exact tendsto_const_nhds

theorem exactMean (n : ℕ) :
    mean n 0 = n * ((harmonic (2*n) : ℝ) - (harmonic n : ℝ)/2) := by
  have diff (k : ℕ) (hk : k ≤ n) :
      mean n (k-1) - mean n k = 2*(n:ℝ)*gap (2*n) k := by
    induction k with
    | zero => simp [gap]
    | succ k ih =>
      rw [Nat.succ_sub_one]
      have h : k < n := hk
      have a := (tick_eq (mean n) h).mp (congrFun (mean_fixed n) k)
      rw [ih h.le] at a
      have b := step (show k < 2*n by omega)
      push_cast at b
      apply mul_left_cancel₀ (show (2:ℝ)*n-k ≠ 0 from sub_ne_zero.mpr
        (ne_of_gt (by exact_mod_cast (show k < 2*n by omega))))
      linear_combination a - (2:ℝ)*n*b
  have firstSteps (k : ℕ) (hk : k ≤ n) :
      mean n 0 - mean n k = 2*(n:ℝ)*path (2*n) k := by
    induction k with
    | zero => simp [path]
    | succ k ih =>
      rw [path_succ]
      have d := diff (k+1) hk
      rw [Nat.succ_sub_one] at d
      linear_combination ih (by omega) + d
  have z : mean n n = 0 := by simpa [tick] using (congrFun (mean_fixed n) n).symm
  rw [← harmonicPath]
  linear_combination firstSteps n le_rfl + z

#print axioms capped_limit
#print axioms mean_fixed
#print axioms exactMean

/-- A logarithm corrected so that all but the last derivative terms cancel. -/
def smooth : ℕ → ℝ → ℝ → ℝ
  | 0, x, t => log (x+t)
  | j+1, x, t => smooth j x t - bernoulliFun (j+1) t / (j+1) / (x+t)^(j+1)

theorem derivative (j : ℕ) (x t : ℝ) (h : 0 < x+t) :
    HasDerivAt (smooth j x) (bernoulliFun j t / (x+t)^(j+1)) t := by
  have u : HasDerivAt (fun s => x+s) 1 t := (hasDerivAt_id' t).const_add x
  induction j with
  | zero =>
    simpa [smooth, one_div] using u.log h.ne'
  | succ j ih =>
    have a := (antideriv_bernoulliFun j t).div (u.pow (j+1)) (pow_ne_zero _ h.ne')
    have b := ih.sub a
    convert b using 1
    · funext s
      simp only [smooth, Pi.sub_apply, Pi.div_apply, Pi.pow_apply]
    · simp only [Pi.pow_apply]
      push_cast
      rw [pow_succ (x+t) (j+1), pow_succ (x+t) j]
      field_simp
      ring

private theorem endpoint (j : ℕ) (x : ℝ) :
    smooth (j+1) x 1 = smooth (j+1) (x+1) 0 - (x+1)⁻¹ := by
  induction j with
  | zero =>
    simp [smooth]
    ring
  | succ j ih =>
    conv_lhs => rw [smooth, ih]
    conv_rhs => lhs; rw [smooth]
    rw [bernoulliFun_endpoints_eq_of_ne_one (show j+1+1 ≠ 1 by omega), add_zero]
    ring

/-- Corrected harmonic numbers, all with the same limiting constant. -/
def corrected (j n : ℕ) : ℝ := (harmonic n : ℝ) - smooth j n 0

private theorem corrected_succ (j n : ℕ) :
    corrected (j+1) n = corrected j n +
      (bernoulli (j+1) : ℝ) / (j+1) / (n:ℝ)^(j+1) := by
  rw [corrected, corrected, smooth, bernoulliFun_eval_zero, add_zero]
  ring

private theorem decays (j : ℕ) (c : ℝ) :
    Tendsto (fun n : ℕ => c/(n:ℝ)^(j+1)) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [div_eq_mul_inv] using (a.pow (j+1)).const_mul c

theorem corrected_limit (j : ℕ) :
    Tendsto (corrected j) atTop (𝓝 eulerMascheroniConstant) := by
  induction j with
  | zero =>
    unfold corrected
    simpa [smooth] using tendsto_harmonic_sub_log
  | succ j ih =>
    have a := ih.add (decays j ((bernoulli (j+1) : ℝ)/(j+1)))
    rw [add_zero] at a
    exact a.congr (fun n => (corrected_succ j n).symm)

theorem localError (j n : ℕ) (hn : 0 < n) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, corrected (j+1) n - corrected (j+1) (n+1) =
      bernoulliFun (j+1) t / ((n:ℝ)+t)^(j+2) := by
  have hc : ContinuousOn (smooth (j+1) n) (Set.Icc 0 1) := by
    intro t ht
    have h := ht.1
    exact (derivative _ _ t (by positivity)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope (smooth (j+1) n)
    (fun t => bernoulliFun (j+1) t / ((n:ℝ)+t)^(j+2)) zero_lt_one hc
    (fun t ht => derivative _ _ t (by have := ht.1; positivity))
  refine ⟨t, ht, ?_⟩
  rw [eq, sub_zero, div_one, endpoint, corrected, corrected, harmonic_succ]
  push_cast
  ring

#print axioms derivative
#print axioms corrected_limit
#print axioms localError

private theorem comparison (j : ℕ) {x c : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c) :
    c/x^(j+2) ≤ 2*c/x^(j+1) - 2*c/(x+1)^(j+1) := by
  have h : 0 < x := by linarith
  have hp : x^j*(x+1) ≤ (x+1)^(j+1) := by
    rw [pow_succ]
    gcongr
    linarith
  apply le_trans _ (sub_le_sub_left
    (div_le_div_of_nonneg_left (show 0 ≤ 2*c by positivity) (by positivity) hp) _)
  rw [pow_succ x (j+1), pow_succ x j]
  field_simp
  nlinarith

/-- The bound holds for every n ≥ 1, with the constant depending only on the order. -/
theorem harmonicError (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      |corrected (j+1) n - eulerMascheroniConstant| ≤ C / (n:ℝ)^(j+1) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun (j+1)).continuousOn
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  let u (n : ℕ) := 2*M/(n:ℝ)^(j+1)
  have oneStep (n : ℕ) (hn : 0 < n) :
      |corrected (j+1) n - corrected (j+1) (n+1)| ≤ u n - u (n+1) := by
    obtain ⟨t, ht, he⟩ := localError j n hn
    have ht0 := ht.1
    have hb := hM t ⟨ht.1.le, ht.2.le⟩
    rw [Real.norm_eq_abs] at hb
    rw [he, abs_div, abs_of_pos (by positivity : 0 < ((n:ℝ)+t)^(j+2))]
    unfold u
    push_cast
    apply le_trans _ (comparison j (by exact_mod_cast (show 1 ≤ n from hn)) hm)
    gcongr
    linarith
  refine ⟨2*M, by positivity, fun n hn => ?_⟩
  have many (k : ℕ) (hk : n ≤ k) :
      |corrected (j+1) n - corrected (j+1) k| ≤ u n - u k := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      exact (abs_sub_le _ (corrected (j+1) k) _).trans
        ((add_le_add ih (oneStep k (hn.trans_le hk))).trans (by linarith))
  have hu : Tendsto u atTop (𝓝 0) := decays j (2*M)
  have h₁ := (tendsto_const_nhds (x := corrected (j+1) n) |>.sub (corrected_limit (j+1))).abs
  have h₂ := (tendsto_const_nhds (x := u n)).sub hu
  rw [sub_zero] at h₂
  exact le_of_tendsto_of_tendsto h₁ h₂ (eventually_atTop.2 ⟨n, many⟩)

#print axioms harmonicError

/-- Schoenfield's coefficient of n^(1-2j), used for j ≥ 1. -/
def coefficient (j : ℕ) : ℝ :=
  (bernoulli (2*j) : ℝ) * ((2:ℝ)^(2*j-1)-1) / ((j:ℝ) * 2^(2*j+1))

def expansion (r n : ℕ) : ℝ :=
  (n:ℝ)/2 * log n + (log 2 + eulerMascheroniConstant/2)*n +
    ∑ i ∈ range r, coefficient (i+1)/(n:ℝ)^(2*i+1)

private theorem evenStep (r n : ℕ) :
    corrected (2*(r+1)+1) n = corrected (2*r+1) n +
      (bernoulli (2*(r+1)) : ℝ) / (2*((r:ℝ)+1)) / (n:ℝ)^(2*(r+1)) := by
  have z : bernoulli (2*(r+1)+1) = 0 :=
    bernoulli_eq_zero_of_odd ⟨r+1, rfl⟩ (by omega)
  rw [corrected_succ, z, show 2*(r+1)=2*r+1+1 by omega, corrected_succ]
  push_cast
  ring

private theorem coeffStep (r : ℕ) (x : ℝ) (hx : 0 < x) :
    x * ((bernoulli (2*(r+1)) : ℝ) / (2*((r:ℝ)+1)) / (2*x)^(2*(r+1)) -
      (bernoulli (2*(r+1)) : ℝ) / (2*((r:ℝ)+1)) / x^(2*(r+1)) / 2) =
      -coefficient (r+1) / x^(2*r+1) := by
  unfold coefficient
  rw [show 2*(r+1)=2*r+1+1 by omega, Nat.add_sub_cancel, mul_pow,
    pow_succ x (2*r+1), pow_succ (2:ℝ) (2*r+1+1), pow_succ (2:ℝ) (2*r+1)]
  push_cast
  field_simp
  ring

theorem remainder (r n : ℕ) (hn : 0 < n) :
    mean n 0 - expansion r n = (n:ℝ) *
      ((corrected (2*r+1) (2*n) - eulerMascheroniConstant) -
       (corrected (2*r+1) n - eulerMascheroniConstant)/2) := by
  induction r with
  | zero =>
    have hx : (n:ℝ) ≠ 0 := by positivity
    rw [exactMean, expansion]
    simp only [zero_add, sum_range_zero, add_zero, corrected, smooth,
      bernoulliFun_one, pow_one]
    push_cast
    rw [Real.log_mul (by norm_num) hx]
    field_simp
    ring
  | succ r ih =>
    rw [evenStep, evenStep]
    unfold expansion at ih ⊢
    rw [sum_range_succ]
    push_cast
    linear_combination ih - coeffStep r (n:ℝ) (by positivity)

private theorem nextOrder (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      |corrected (j+1) n - eulerMascheroniConstant| ≤ C / (n:ℝ)^(j+2) := by
  obtain ⟨C, hc, h⟩ := harmonicError (j+1)
  let b := (bernoulli (j+2) : ℝ) / ((j:ℝ)+1+1)
  refine ⟨C + |b|, by positivity, fun n hn => ?_⟩
  apply (abs_sub_le _ (corrected (j+2) n) _).trans
  rw [add_div, add_comm (C / _)]
  apply add_le_add _ (h n hn)
  rw [corrected_succ (j+1), sub_add_cancel_left, abs_neg, abs_div,
    abs_of_pos (show 0 < (n:ℝ)^(j+2) by positivity)]
  push_cast
  exact le_rfl

/-- Every finite truncation has an error of at most the order of the next term. -/
theorem allOrders (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n →
      |mean n 0 - expansion r n| ≤ K / (n:ℝ)^(2*r+1) := by
  obtain ⟨C, hc, h⟩ := nextOrder (2*r)
  refine ⟨C+C/2, by positivity, fun n hn => ?_⟩
  have a := h (2*n) (by omega)
  have b := h n hn
  have d : C / ((2*n : ℕ) : ℝ)^(2*r+2) ≤ C / (n:ℝ)^(2*r+2) := by
    gcongr
    omega
  rw [remainder r n hn, abs_mul, abs_of_pos (Nat.cast_pos.mpr hn)]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg n))
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (a.trans d) (div_le_div_of_nonneg_right b (by norm_num : (0:ℝ) ≤ 2)))
      (Nat.cast_nonneg n))
  rw [pow_succ (n:ℝ) (2*r+1)]
  field_simp
  linarith

#print axioms remainder
#print axioms allOrders

/-- The next coefficient is recovered by a limit, after any finite truncation. -/
theorem coefficientLimit (r : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2*r+1) * (mean n 0 - expansion r n)) atTop
      (𝓝 (coefficient (r+1))) := by
  obtain ⟨C, _, h⟩ := allOrders (r+1)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ (decays 1 C)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have p : 0 < (n:ℝ)^(2*r+1) := by positivity
  have idn : (n:ℝ)^(2*r+1)*(mean n 0 - expansion r n) - coefficient (r+1) =
      (n:ℝ)^(2*r+1)*(mean n 0 - expansion (r+1) n) := by
    unfold expansion
    rw [sum_range_succ]
    field_simp
    ring
  rw [Real.dist_eq, idn, abs_mul, abs_of_pos p]
  refine (mul_le_mul_of_nonneg_left (h n hn) p.le).trans_eq ?_
  rw [show 2*(r+1)+1=2*r+1+(1+1) by omega, pow_add (n:ℝ) (2*r+1) (1+1)]
  field_simp

#print axioms coefficientLimit

end UrnBalance
end
end
