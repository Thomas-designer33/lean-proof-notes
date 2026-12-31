/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A243989. The slope of the circle-to-lune ratio and its first differences.
  The area is the explicit expression given in the entry.
-/
module
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section
namespace LuneDrift
open Real

/-- Lune area at separation c, as in the formula of A243989. -/
noncomputable def area (c : ℝ) : ℝ :=
  2 * (√(c ^ 2 * (2 + c) * (2 - c)) / 4) +
    arccos (-(c ^ 2) / (2 * c)) - arccos (c ^ 2 / (2 * c))

noncomputable def ratio (n : ℕ) : ℝ := π / area (1 / n)
noncomputable def a (n : ℕ) : ℕ := ⌊ratio n⌋₊
noncomputable def step (n : ℕ) : ℕ := a (n+1) - a n

theorem angle {c : ℝ} (hc : 0 < c) :
    area c = c * cos (arcsin (c / 2)) + 2 * arcsin (c / 2) := by
  have h : c ^ 2 / (2 * c) = c / 2 := by field_simp
  have e : c ^ 2 * (2 + c) * (2 - c) = (2*c)^2 * (1 - (c/2)^2) := by ring
  unfold area
  rw [e, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity), neg_div, h,
    arccos_neg, arccos_eq_pi_div_two_sub_arcsin, cos_arcsin]
  ring

/-- The tangent inequality at the half-angle bounds the arc by its chord. -/
private theorem arc {u : ℝ} (hu : 0 ≤ u) (hπ : u ≤ π / 2) :
    u * (1 + cos u) ≤ 2 * sin u := by
  have lt : u/2 < π/2 := by linarith [pi_pos]
  have pos : 0 < cos (u/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], lt⟩
  have h := Real.le_tan (show 0 ≤ u/2 by linarith) lt
  rw [tan_eq_sin_div_cos, le_div_iff₀ pos] at h
  rw [show u = 2 * (u/2) by ring, cos_two_mul, sin_two_mul]
  linarith [mul_le_mul_of_nonneg_right h pos.le]

theorem squeeze {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    2*c - c^3/4 ≤ area c ∧ area c ≤ 2*c := by
  rw [angle hc]
  let u := arcsin (c / 2)
  have hu : 0 ≤ u := arcsin_nonneg.mpr (by positivity)
  have ht : sin u = c/2 := sin_arcsin (by linarith) (by linarith)
  have hsq := sin_sq_add_cos_sq u
  rw [ht] at hsq
  have hs : 0 ≤ cos u := by unfold u; rw [cos_arcsin]; positivity
  have hs2 : cos u ^ 2 ≤ cos u := by nlinarith [cos_le_one u]
  have h1 := mul_le_mul_of_nonneg_left hs2 hc.le
  change 2*c - c^3/4 ≤ c * cos u + 2*u ∧ c * cos u + 2*u ≤ 2*c
  constructor
  · nlinarith [Real.sin_le hu, congrArg (fun x : ℝ => c*x) hsq]
  · apply le_of_mul_le_mul_right _ (show 0 < 1 + cos u by positivity)
    linarith [arc hu (arcsin_le_pi_div_two _)]

#print axioms angle
#print axioms squeeze

private theorem reciprocal {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    π / (2*c) ≤ π / area c ∧ π / area c < π / (2*c) + c/4 := by
  obtain ⟨lo, hi⟩ := squeeze hc hc1
  have hc2 : c^2 ≤ 1 := by nlinarith
  have hl : 7*c/4 ≤ area c := by nlinarith [mul_le_mul_of_nonneg_left hc2 hc.le]
  have ha : 0 < area c := by linarith
  refine ⟨div_le_div_of_nonneg_left pi_pos.le ha hi, (div_lt_iff₀ ha).mpr ?_⟩
  calc
    π < π - π*c^2/8 + 7*c^2/16 := by
      linarith [mul_pos (show 0 < 7 - 2*π by linarith [pi_lt_d2]) (sq_pos_of_pos hc)]
    _ = π/(2*c) * (2*c-c^3/4) + c/4 * (7*c/4) := by field_simp; ring
    _ ≤ (π/(2*c) + c/4) * area c := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left lo (by positivity))
        (mul_le_mul_of_nonneg_left hl (by positivity))

theorem window {n : ℕ} (hn : 0 < n) :
    π * n / 2 ≤ ratio n ∧ ratio n < π * n / 2 + 1 / (4*(n : ℝ)) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := reciprocal (show (0:ℝ) < 1/n by positivity)
    ((div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr (by linarith))
  rw [show π/(2*(1/(n:ℝ))) = π*n/2 by field_simp,
      show (1/(n:ℝ))/4 = 1/(4*n) by ring] at h
  exact h

theorem discrepancy {n : ℕ} (hn : 0 < n) :
    π * n / 2 - 1 < a n ∧ (a n : ℝ) < π * n / 2 + 1/4 := by
  obtain ⟨lo, hi⟩ := window hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ ratio n := le_trans (by positivity) lo
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) < 4) (show (4:ℝ) ≤ 4*n by linarith)
  unfold a
  constructor
  · linarith [Nat.lt_floor_add_one (ratio n)]
  · linarith [Nat.floor_le h0]

private theorem stride {n : ℕ} (hn : 0 < n) :
    a n < a (n+1) ∧ a (n+1) < a n + 3 := by
  obtain ⟨l, h⟩ := discrepancy hn
  obtain ⟨l', h'⟩ := discrepancy (Nat.succ_pos n)
  push_cast at l' h'
  have hl : (a n : ℝ) < a (n+1) := by linarith [pi_gt_d6]
  have hu : (a (n+1) : ℝ) < a n + 3 := by linarith [pi_lt_d2]
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem jumps {n : ℕ} (hn : 0 < n) : step n = 1 ∨ step n = 2 := by
  have := stride hn
  unfold step
  omega

theorem witness : a 219 = 344 ∧ a 233 = 365 := by
  constructor
  · obtain ⟨l, h⟩ := window (show 0 < 219 by norm_num)
    norm_num at l h
    apply (Nat.floor_eq_iff (show 0 ≤ ratio 219 by linarith [pi_pos])).mpr
    norm_num
    constructor <;> linarith [pi_gt_d6, pi_lt_d6]
  · obtain ⟨l, h⟩ := window (show 0 < 233 by norm_num)
    norm_num at l h
    apply (Nat.floor_eq_iff (show 0 ≤ ratio 233 by linarith [pi_pos])).mpr
    norm_num
    constructor <;> linarith [pi_gt_d6, pi_lt_d6]

#print axioms window
#print axioms discrepancy
#print axioms jumps
#print axioms witness


/-- Even the values on a single infinite arithmetic progression cannot be affine. -/
theorem noLine {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (k : ℕ) :
    ¬ ∀ m : ℕ, a (n + m*d) = a n + m*k := by
  intro h
  have nz : (k : ℝ) - π*d/2 ≠ 0 := by
    intro e
    apply irrational_pi.ne_rat (2 * (k : ℚ) / d)
    push_cast
    exact (eq_div_iff (by positivity : (d:ℝ) ≠ 0)).mpr (by linarith)
  obtain ⟨m,hm⟩ := exists_nat_gt (2 / |(k:ℝ) - π*d/2|)
  have far := (div_lt_iff₀ (abs_pos.mpr nz)).mp hm
  obtain ⟨l,u⟩ := discrepancy hn
  obtain ⟨l',u'⟩ := discrepancy (show 0 < n + m*d by omega)
  rw [h] at l' u'
  push_cast at l' u'
  have close : |(m:ℝ) * (k - π*d/2)| < 2 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at close
  exact (not_lt_of_ge far.le) close

theorem noPeriod (N : ℕ) {d : ℕ} (hd : 0 < d) :
    ¬ ∀ n ≥ N, step (n+d) = step n := by
  intro h
  let s := N + 1
  have hs : 0 < s := Nat.succ_pos _
  have le (t : ℕ) : a s ≤ a (s+t) := by
    induction t with
    | zero => simp
    | succ t ih => exact ih.trans (stride (show 0 < s+t by omega)).1.le
  let k := a (s+d) - a s
  have block (j : ℕ) : a (s+j+d) = a (s+j) + k := by
    induction j with
    | zero => simpa [k] using (Nat.add_sub_of_le (le d)).symm
    | succ j ih =>
      have e := h (s+j) (by unfold s; omega)
      unfold step at e
      have e₁ := (stride (show 0 < s+j+d by omega)).1
      have e₂ := (stride (show 0 < s+j by omega)).1
      rw [show s + (j+1) + d = s+j+d+1 by omega, ← Nat.add_assoc]
      omega
  apply noLine hs hd k
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, block, ih, Nat.succ_mul, Nat.add_assoc]

/-- Number of jumps of size two, starting at n = 1. -/
noncomputable def twos (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, if step (j+1) = 2 then (1:ℝ) else 0

theorem count (m : ℕ) : twos m + m + 1 = a (m+1) := by
  induction m with
  | zero =>
    have h : a 1 = 1 := by
      obtain ⟨l,u⟩ := window (show 0 < 1 by norm_num)
      norm_num at l u
      apply (Nat.floor_eq_iff (show 0 ≤ ratio 1 by linarith [pi_pos])).mpr
      norm_num
      constructor <;> linarith [pi_gt_d6, pi_lt_d2]
    simp [twos,h]
  | succ m ih =>
    rw [show twos (m+1) = twos m + (if step (m+1) = 2 then 1 else 0) by
      simp only [twos, Finset.sum_range_succ]]
    push_cast
    have hl := (stride (Nat.succ_pos m)).1
    have e : (a (m+1+1) : ℝ) = a (m+1) + step (m+1) := by
      unfold step
      rw [Nat.cast_sub hl.le]
      ring
    rcases jumps (Nat.succ_pos m) with h | h <;> rw [e, h] <;> norm_num <;> linarith

theorem frequencyBound (m : ℕ) : |twos m - (π/2 - 1)*m| < 1 := by
  obtain ⟨l,h⟩ := discrepancy (Nat.succ_pos m)
  push_cast at l h
  rw [abs_lt]
  constructor <;> linarith [count m, pi_gt_d6, pi_lt_d2]

open Filter in
theorem density : Tendsto (fun m : ℕ => twos m / m) atTop (nhds (π/2 - 1)) := by
  have hz := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hc := tendsto_const_nhds (x := π/2 - 1) (f := (atTop : Filter ℕ))
  have lo := hc.sub hz
  have hi := hc.add hz
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [eventually_gt_atTop 0] with m hm
    have s := abs_lt.mp (frequencyBound m)
    have mp : (0 : ℝ) < m := by exact_mod_cast hm
    field_simp
    linarith

#print axioms noLine
#print axioms noPeriod
#print axioms count
#print axioms frequencyBound
#print axioms density


section GeneratingFunction
open PowerSeries

noncomputable def series : PowerSeries ℤ := PowerSeries.mk fun i => (a i : ℤ)

private theorem coeffStep {n : ℕ} (hn : 0 < n) :
    coeff (n+1) ((1-X)*series) = (step n : ℤ) := by
  rw [sub_mul, one_mul, map_sub, ← pow_one (X : PowerSeries ℤ), coeff_X_pow_mul]
  unfold series step
  rw [coeff_mk, coeff_mk, Int.ofNat_sub (stride hn).1.le]

/-- No polynomial numerator can fix a denominator (1-X)(1-X^d). -/
theorem denominator {d : ℕ} (hd : 0 < d) (P : Polynomial ℤ) :
    (1-X^d)*(1-X)*series ≠ (P : PowerSeries ℤ) := by
  intro e
  apply noPeriod (P.natDegree+1) hd
  intro n hn
  have h := congrArg (coeff (n+1+d)) e
  rw [mul_assoc, sub_mul, one_mul, map_sub, coeff_X_pow_mul, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    coeffStep (show 0 < n by omega), show n+1+d = n+d+1 by omega,
    coeffStep (show 0 < n+d by omega)] at h
  omega

theorem barker (P : Polynomial ℤ) :
    (X-1)^2 * (X^6+X^5+X^4+X^3+X^2+X+1) * series ≠ (P : PowerSeries ℤ) := by
  rw [show (X-1)^2 * (X^6+X^5+X^4+X^3+X^2+X+1 : PowerSeries ℤ)
           = (1-X^7)*(1-X) by ring]
  exact denominator (by norm_num : 0 < 7) P

#print axioms denominator
#print axioms barker
end GeneratingFunction

end LuneDrift
end
