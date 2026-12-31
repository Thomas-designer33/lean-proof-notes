/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  On Andrews–Jelínek, Conjecture 4.1.
  A common first-order equation, including both boundary terms.
-/
module
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Tactic.NormNum
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace RootExpansion
open Finset Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Finite q-Pochhammer symbol. -/
def poch (a b : R) (n : ℕ) := ∏ i ∈ range n, (1 - a * b^i)
def left (a b : R) (m : ℕ) := ∑ i ∈ range m, poch a b i
def right (p b : R) (n : ℕ) := ∑ i ∈ range n, (p*b)^(i+1) * poch b b i
def middle (p q : R) (m : ℕ) := ∑ i ∈ range m, p * q^i * poch p q i * poch q q i

lemma poch_end (a b : R) (n : ℕ) :
    poch a b (n+1) = poch a b n * (1-a*b^n) := prod_range_succ _ _

lemma poch_start (a b : R) (n : ℕ) :
    poch a b (n+1) = (1-a) * poch (a*b) b n := by
  unfold poch
  rw [prod_range_succ', mul_comm]
  simp only [pow_zero, mul_one, pow_succ', mul_assoc]

lemma left_step (a b : R) (n : ℕ) :
    left a b (n+1) = 1 + (1-a) * left (a*b) b n := by
  unfold left
  rw [sum_range_succ', add_comm, Finset.mul_sum]
  simp only [poch_start, show poch a b 0 = 1 by simp [poch]]

@[simp] lemma map_poch (f : R →+* S) (a b : R) (n : ℕ) :
    f (poch a b n) = poch (f a) (f b) n := by simp [poch]
@[simp] lemma map_left (f : R →+* S) (a b : R) (n : ℕ) :
    f (left a b n) = left (f a) (f b) n := by simp [left]
@[simp] lemma map_right (f : R →+* S) (p b : R) (n : ℕ) :
    f (right p b n) = right (f p) (f b) n := by simp [right]
@[simp] lemma map_middle (f : R →+* S) (p q : R) (n : ℕ) :
    f (middle p q n) = middle (f p) (f q) n := by simp [middle]

theorem right_step (p : R) {q b : R} (hq : q*b = 1) (n : ℕ) :
    p * right p b n + p^(n+1) * poch b b n =
      p + (p-1) * right (p*q) b n := by
  induction n with
  | zero => simp [right, poch]
  | succ n ih =>
    unfold right at *
    rw [sum_range_succ, sum_range_succ, poch_end b b, mul_assoc p q b, hq, mul_one,
        mul_pow, pow_succ b]
    rw [mul_assoc p q b, hq, mul_one] at ih
    linear_combination ih

theorem middle_step (p q : R) (n : ℕ) :
    p * middle p q n + p * poch p q n * poch q q n =
      p + (p-1) * middle (p*q) q n := by
  induction n with
  | zero => simp [middle, poch]
  | succ n ih =>
    unfold middle at *
    rw [sum_range_succ, sum_range_succ, poch_end p q, poch_end q q]
    have shift := (poch_start p q n).symm.trans (poch_end p q n)
    linear_combination ih + p * q * q^n * poch q q n * shift

/-- A polynomial satisfying the homogeneous equation has no first nonzero coefficient. -/
lemma unique {q b : R} (hq : q*b = 1) (d : R[X])
    (h : X * d = (X-1) * d.comp (C q * X)) : d = 0 := by
  have h' : d.comp (C q * X) = X * (d.comp (C q * X) - d) := by
    linear_combination h
  have all (n : ℕ) : d.coeff n = 0 := by
    induction n with
    | zero =>
      have v := congrArg (fun f : R[X] => f.coeff 0) h'
      simpa using v
    | succ n ih =>
      have v := congrArg (fun f : R[X] => f.coeff (n+1)) h'
      simp only [comp_C_mul_X_coeff, coeff_X_mul, coeff_sub, ih, zero_mul, sub_zero] at v
      simpa [mul_assoc, ← mul_pow, hq] using congrArg (· * b^(n+1)) v
  ext n
  rw [all, coeff_zero]

/-- The polynomial variable is free, even in a ring with zero divisors. -/
theorem identity18 {q b : R} (hq : q*b = 1) (p : R) {m n : ℕ}
    (hm : poch q q m = 0) (hn : poch b b n = 0) :
    middle p q m = right p b n := by
  have hq' : C q * C b = (1 : R[X]) := by rw [← map_mul, hq, map_one]
  have h := middle_step (X : R[X]) (C q) m
  have g := right_step (X : R[X]) hq' n
  rw [← map_poch, hm, map_zero, mul_zero, add_zero] at h
  rw [← map_poch, hn, map_zero, mul_zero, add_zero] at g
  have D : middle X (C q) m - right X (C b) n = 0 := by
    apply unique hq
    rw [← coe_compRingHom_apply, map_sub, map_middle, map_right]
    simp only [coe_compRingHom, X_comp, C_comp, mul_comm (C q) X]
    rw [mul_sub, h, g]
    ring
  have e := congrArg (evalRingHom p) D
  rw [map_sub, map_middle, map_right, map_zero] at e
  simpa using sub_eq_zero.mp e

/-- Equation (17) when both tails terminate. -/
theorem identity17 {a b p q : R} (hp : a*p = 1) (hq : q*b = 1) {m n : ℕ}
    (hm : poch a b m = 0) (hn : poch b b n = 0) :
    left a b m = right p b n := by
  have stronger (m : ℕ) (p a : R) (hp : a*p = 1) :
      left a b m + poch a b m * right (p*q^m) b n = right p b n := by
    induction m generalizing p a with
    | zero => simp [left, poch]
    | succ m ih =>
      have hnext : a*b*(p*q) = 1 := by
        rw [show a*b*(p*q) = (a*p)*(q*b) by ring, hp, hq, one_mul]
      have g := right_step p hq n
      rw [hn, mul_zero, add_zero] at g
      have step : 1 + (1-a) * right (p*q) b n = right p b n := by
        have := congrArg (a * ·) g
        rw [← mul_assoc, hp, one_mul, mul_add, hp, ← mul_assoc, mul_sub a, hp, mul_one] at this
        exact this.symm
      rw [left_step, poch_start, pow_succ', ← mul_assoc p q]
      linear_combination (1-a) * ih (p*q) (a*b) hnext + step
  simpa [hm] using stronger m p a hp

/-- One vanishing factor in each block supplies one more order of precision. -/
theorem block (I : Ideal R) {a b : R} {r j : ℕ}
    (hr : 1 - b^r ∈ I) (hj : j < r) (ha : 1 - a*b^j ∈ I)
    (t n : ℕ) (hn : r*t ≤ n) : poch a b n ∈ I^t := by
  induction t generalizing a n with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Nat.add_comm] at hn
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_assoc]
    have ha' : 1 - a*b^r*b^j ∈ I := by
      rw [show 1 - a*b^r*b^j = (1-a*b^j) + a*b^j*(1-b^r) by ring]
      exact I.add_mem ha (I.mul_mem_left _ hr)
    have first : poch a b r ∈ I := by
      obtain ⟨z, hz⟩ := dvd_prod_of_mem (fun i => 1 - a*b^i) (mem_range.mpr hj)
      rw [poch, hz, mul_comm]
      exact I.mul_mem_left _ ha
    have split : ∀ k, poch a b (r+k) = poch a b r * poch (a*b^r) b k := by
      intro k
      simp only [poch, prod_range_add, pow_add, mul_assoc]
    rw [split, pow_succ']
    exact Ideal.mul_mem_mul first (ih ha' _ (Nat.le_add_right _ _))

lemma diagonal (I : Ideal R) {b : R} {r : ℕ} (hr : 0 < r)
    (hb : 1 - b^r ∈ I) (t n : ℕ) (hn : r*t ≤ n) : poch b b n ∈ I^t := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  exact block I hb (Nat.lt_succ_self j) (by rwa [← pow_succ']) t n hn

lemma inversePeriod (I : Ideal R) {q b : R} (hq : q*b = 1) {r : ℕ}
    (hr : 1 - q^r ∈ I) : 1 - b^r ∈ I := by
  have h : 1 - b^r = -b^r * (1 - q^r) := by
    rw [neg_mul, mul_sub, mul_one, ← mul_pow, mul_comm b q, hq, one_pow]
    ring
  rw [h]
  exact I.mul_mem_left _ hr

theorem congruence18 (I : Ideal R) (p : R) {q b : R} (hq : q*b = 1)
    {r : ℕ} (hr : 0 < r) (hu : 1 - q^r ∈ I)
    (t m n : ℕ) (hm : r*t ≤ m) (hn : r*t ≤ n) :
    middle p q m - right p b n ∈ I^t := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_middle, map_right, sub_eq_zero]
  apply identity18 (q := Ideal.Quotient.mk (I^t) q) (b := Ideal.Quotient.mk (I^t) b)
  · rw [← map_mul, hq, map_one]
  · rw [← map_poch, Ideal.Quotient.eq_zero_iff_mem]
    exact diagonal I hr hu t m hm
  · rw [← map_poch, Ideal.Quotient.eq_zero_iff_mem]
    exact diagonal I hr (inversePeriod I hq hu) t n hn

theorem congruence17 (I : Ideal R) {a p q b : R} (hp : a*p = 1) (hq : q*b = 1)
    {r j : ℕ} (hu : 1 - q^r ∈ I) (hj : j < r) (ha : 1 - a*b^j ∈ I)
    (t m n : ℕ) (hm : r*t ≤ m) (hn : r*t ≤ n) :
    left a b m - right p b n ∈ I^t := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_left, map_right, sub_eq_zero]
  apply identity17 (q := Ideal.Quotient.mk (I^t) q)
  · rw [← map_mul, hp, map_one]
  · rw [← map_mul, hq, map_one]
  · rw [← map_poch, Ideal.Quotient.eq_zero_iff_mem]
    exact block I (inversePeriod I hq hu) hj ha t m hm
  · rw [← map_poch, Ideal.Quotient.eq_zero_iff_mem]
    exact diagonal I (Nat.zero_lt_of_lt hj) (inversePeriod I hq hu) t n hn

section Formal
open MvPowerSeries (constantCoeff)

variable {σ K : Type*} [Field K]

lemma order_ker {f : MvPowerSeries σ K} {t : ℕ}
    (h : f ∈ (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := K)))^t) : t ≤ f.order := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [pow_succ] at h
    refine Submodule.smul_induction_on h ?_ ?_
    · intro x hx y hy
      rw [Nat.cast_succ]
      exact (add_le_add (ih hx)
        (MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hy)).trans
        MvPowerSeries.le_order_mul
    · intro x y hx hy
      exact (le_min hx hy).trans MvPowerSeries.min_order_le_add

/-- Coefficientwise convergence to the same series, allowing independent cutoffs. -/
def agree (f g : ℕ → MvPowerSeries σ K) : Prop :=
  ∀ d : σ →₀ ℕ, ∃ N, ∀ m n : ℕ, N ≤ m → N ≤ n →
    MvPowerSeries.coeff d (f m) = MvPowerSeries.coeff d (g n)

variable (p q : MvPowerSeries σ K) {r : ℕ}

theorem expansion18 (hr : 0 < r) (hu : constantCoeff q ^ r = 1)
    (d : σ →₀ ℕ) (m n : ℕ) (hm : r * (d.degree + 1) ≤ m) (hn : r * (d.degree + 1) ≤ n) :
    MvPowerSeries.coeff d (middle p q m) = MvPowerSeries.coeff d (right p q⁻¹ n) := by
  have hq : constantCoeff q ≠ 0 := by
    intro h
    rw [h, zero_pow hr.ne'] at hu
    exact zero_ne_one hu
  have h := congruence18 (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := K))) p (MvPowerSeries.mul_inv_cancel q hq)
    hr (by rw [RingHom.mem_ker, map_sub, map_one, map_pow, hu, sub_self])
    (d.degree+1) m n hm hn
  exact MvPowerSeries.coeff_eq_of_lt_order_sub
    (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self _)) (order_ker h))

theorem expansion17 (hr : 0 < r) (hu : constantCoeff q ^ r = 1)
    {j : ℕ} (hj : constantCoeff p * constantCoeff q ^ j = 1)
    (d : σ →₀ ℕ) (m n : ℕ) (hm : r * (d.degree + 1) ≤ m) (hn : r * (d.degree + 1) ≤ n) :
    MvPowerSeries.coeff d (left p⁻¹ q⁻¹ m) = MvPowerSeries.coeff d (right p q⁻¹ n) := by
  have hq : constantCoeff q ≠ 0 := by
    intro h
    rw [h, zero_pow hr.ne'] at hu
    exact zero_ne_one hu
  have hp : constantCoeff p ≠ 0 := left_ne_zero_of_mul_eq_one hj
  have hmod : constantCoeff p * constantCoeff q ^ (j % r) = 1 := by
    have e : constantCoeff q ^ j = constantCoeff q ^ (j % r) := by
      calc
        _ = constantCoeff q ^ (j % r + r * (j / r)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add, pow_mul, hu, one_pow, mul_one]
    rwa [e] at hj
  have h := congruence17 (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := K)))
    (MvPowerSeries.inv_mul_cancel p hp) (MvPowerSeries.mul_inv_cancel q hq)
    (by rw [RingHom.mem_ker, map_sub, map_one, map_pow, hu, sub_self])
    (Nat.mod_lt j hr)
    (by rw [RingHom.mem_ker, map_sub, map_one, map_mul, map_pow, MvPowerSeries.constantCoeff_inv,
          MvPowerSeries.constantCoeff_inv, inv_pow, ← mul_inv, hmod, inv_one, sub_self])
    (d.degree+1) m n hm hn
  exact MvPowerSeries.coeff_eq_of_lt_order_sub
    (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self _)) (order_ker h))

/-- An actual power series, specified by the finite cutoff at each multi-index. -/
def common (r : ℕ) : MvPowerSeries σ K :=
  fun d => MvPowerSeries.coeff d (right p q⁻¹ (r * (d.degree + 1)))

theorem commonLimit (hr : 0 < r) (hu : constantCoeff q ^ r = 1)
    (d : σ →₀ ℕ) (n : ℕ) (hn : r * (d.degree + 1) ≤ n) :
    MvPowerSeries.coeff d (middle p q n) = MvPowerSeries.coeff d (common p q r) ∧
    MvPowerSeries.coeff d (right p q⁻¹ n) = MvPowerSeries.coeff d (common p q r) ∧
    (∀ j : ℕ, constantCoeff p * constantCoeff q ^ j = 1 →
      MvPowerSeries.coeff d (left p⁻¹ q⁻¹ n) = MvPowerSeries.coeff d (common p q r)) := by
  have e := expansion18 p q hr hu d n _ hn le_rfl
  refine ⟨e, (expansion18 p q hr hu d n n hn hn).symm.trans e, ?_⟩
  exact fun _ h => expansion17 p q hr hu h d n _ hn le_rfl

/-- The exact missing compatibility condition in the first assertion. -/
theorem criterion17 (hr : 0 < r) (hu : constantCoeff q ^ r = 1) :
    agree (left p⁻¹ q⁻¹) (right p q⁻¹) ↔
      ∃ j : ℕ, constantCoeff p * constantCoeff q ^ j = 1 := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := h 0
    have e := (hN (N+1) N (Nat.le_succ N) le_rfl).trans (hN N N le_rfl le_rfl).symm
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_left, map_left,
        MvPowerSeries.constantCoeff_inv, MvPowerSeries.constantCoeff_inv] at e
    unfold left at e
    rw [sum_range_succ, add_eq_left] at e
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp e
    rw [sub_eq_zero, inv_pow, ← mul_inv, eq_comm, inv_eq_one] at hj
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩ d
    exact ⟨r * (d.degree + 1), expansion17 p q hr hu hj d⟩

/-- Even the constant coefficients of the left side fail to stabilize. -/
theorem obstruction {a b : R} [IsDomain R] (h : ∀ i : ℕ, a*b^i ≠ 1) (n : ℕ) :
    left a b (n+1) ≠ left a b n := by
  rw [left, left, sum_range_succ, ne_eq, add_eq_left, poch, Finset.prod_eq_zero_iff]
  rintro ⟨i, _, hi⟩
  exact h i (sub_eq_zero.mp hi).symm

theorem counterexample [CharZero K] (hp : constantCoeff p = -1) (hq : constantCoeff q = 1) :
    constantCoeff p ^ 2 = 1 ∧ constantCoeff q ^ 2 = 1 ∧
      ¬ agree (left p⁻¹ q⁻¹) (right p q⁻¹) := by
  have hu : constantCoeff q ^ 2 = 1 := by rw [hq, one_pow]
  refine ⟨by rw [hp]; ring, hu, ?_⟩
  rw [criterion17 p q (by omega) hu]
  rintro ⟨i, hi⟩
  rw [hp, hq, one_pow, mul_one] at hi
  norm_num at hi

end Formal

#print axioms identity17
#print axioms identity18
#print axioms congruence17
#print axioms congruence18
#print axioms expansion18
#print axioms expansion17
#print axioms commonLimit
#print axioms criterion17
#print axioms counterexample
end RootExpansion
end
