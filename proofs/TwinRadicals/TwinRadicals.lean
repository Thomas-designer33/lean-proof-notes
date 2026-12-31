/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A171814 and A163945. Translate and dilate a single central binomial series.
  Equalities for radicals are expressed by their square and constant coefficient.
-/
module
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section
namespace TwinRadicals
open Finset PowerSeries
variable {R : Type*} [CommRing R]

def axis (a : R) : PowerSeries R := 1-C a*X
def geo (a : R) : PowerSeries R := rescale a (mk 1)
def σ (a : R) : PowerSeries R →ₐ[R] PowerSeries R :=
  substAlgHom (HasSubst.of_constantCoeff_zero' (a := X*geo a) (by simp))
def pull (a b : R) : PowerSeries R →+* PowerSeries R :=
  (σ a).toRingHom.comp (rescale b)
def shift (a b : R) (f : PowerSeries R) := geo a * pull a b f

lemma inverseAxis (a : R) : geo a * axis a = 1 := by
  have h := congrArg (rescale a) (mk_one_mul_one_sub_eq_one R)
  rw [map_mul, map_sub, map_one, rescale_X] at h
  exact h

lemma σ_X (a : R) : σ a X = X*geo a :=
  substAlgHom_X _

lemma pull_X (a b : R) : pull a b X = C b * (X*geo a) := by
  change σ a (rescale b X) = _
  have hb : σ a (C b) = C b := (σ a).commutes b
  rw [rescale_X, map_mul, hb, σ_X]

lemma cardCoeff (a : R) (n k : ℕ) (hk : k ≤ n) :
    coeff (n+1) ((X*geo a)^(k+1)) = (n.choose k : R)*a^(n-k) := by
  rw [mul_pow, coeff_X_pow_mul', ite_eq_left (Nat.succ_le_succ hk),
    Nat.add_sub_add_right, geo, ← map_pow, mk_one_pow_eq_mk_choose_add,
    coeff_rescale, coeff_mk, Nat.add_sub_of_le hk, mul_comm]

theorem coefficient (a b : R) (f : PowerSeries R) (n : ℕ) :
    coeff n (shift a b f) =
      ∑ k ∈ range (n+1), (n.choose k:R)*a^(n-k)*b^k*coeff k f := by
  have e : X * shift a b f = σ a (X * rescale b f) := by
    rw [shift, ← mul_assoc, map_mul, σ_X]
    rfl
  rw [← coeff_succ_X_mul, e]
  rw [σ, coe_substAlgHom]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' (by simp))]
  rw [finsum_eq_sum_of_support_subset _ (s := range (n+1+1)) ?_]
  · rw [sum_range_succ']
    simp only [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, zero_smul, add_zero]
    apply sum_congr rfl
    intro k hk
    rw [coeff_succ_X_mul, coeff_rescale, cardCoeff a n k (Nat.le_of_lt_succ (mem_range.mp hk)),
      smul_eq_mul]
    ring
  · intro k hk
    rw [Function.mem_support] at hk
    change k ∈ range (n+1+1)
    rw [mem_range]
    by_contra h
    apply hk
    rw [mul_pow, coeff_X_pow_mul', ite_eq_right (by omega : ¬ k ≤ n+1), smul_zero]

def central : PowerSeries R := mk fun n => n.centralBinom
def halfStep : PowerSeries R := mk fun n => (2*n+1).choose (n+1)
def swing : PowerSeries R := mk fun n => ((2*n+1:ℕ):R)*n.centralBinom

lemma swingFactorial (n : ℕ) :
    ((2*n+1)*n.centralBinom)*n.factorial*n.factorial = (2*n+1).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2*n)
  rw [show 2*n-n = n by omega] at h
  rw [Nat.factorial_succ, ← h, Nat.centralBinom_eq_two_mul_choose]
  ring

lemma halfStep_eq : (central : PowerSeries R) = 1+2*(X*halfStep) := by
  ext n
  cases n with
  | zero => simp [central]
  | succ n =>
    rw [central, coeff_mk, Nat.centralBinom_eq_two_mul_choose,
      show 2*(n+1) = 2*n+1+1 by omega, Nat.choose_succ_succ, Nat.choose_symm_half]
    rw [map_add, coeff_one, coeff_ofNat_mul, coeff_succ_X_mul, halfStep, coeff_mk,
      Nat.choose_symm_half]
    simp [two_mul]

lemma centralODE :
    (1-4*X) * derivative (central : PowerSeries R) = 2*central := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  have e := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ n)
  push_cast at e
  rw [map_sub, coeff_ofNat_mul, coeff_ofNat_mul, coeff_derivative]
  cases n with
  | zero =>
    simp [central] at *
    exact e
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    simp only [central, coeff_mk]
    push_cast at *
    linear_combination e

lemma centralDeriv : derivative (central : PowerSeries R) = 2*swing := by
  ext n
  have e := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ n)
  rw [coeff_derivative, coeff_ofNat_mul, central, swing, coeff_mk, coeff_mk]
  push_cast at *
  linear_combination e

variable [IsDomain R] [CharZero R]

theorem centralSquare : (1-4*X)*(central : PowerSeries R)^2 = 1 := by
  apply derivative.ext
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub, derivative_one, derivative_pow,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X,
      show derivative (4 : PowerSeries R) = 0 from Derivation.map_natCast _ 4]
    norm_num
    linear_combination 2*central*centralODE (R := R)
  · simp [central]

lemma centralSwing : (1-4*X)*(swing : PowerSeries R) = central := by
  have h := centralODE (R := R)
  rw [centralDeriv, mul_left_comm] at h
  have nz : (2:PowerSeries R) ≠ 0 := by
    intro e
    have v := congrArg constantCoeff e
    rw [map_ofNat, map_zero] at v
    norm_num at v
  exact mul_left_cancel₀ nz h

omit [IsDomain R] [CharZero R] in
lemma changeAxis (a b : R) :
    axis a * pull a b (1-4*X) = axis (a+4*b) := by
  rw [map_sub, map_one, map_mul, map_ofNat, pull_X]
  have h := inverseAxis a
  unfold axis at *
  rw [map_add, map_mul, map_ofNat]
  linear_combination -4*C b*X*h

def first (a b : R) := shift a b halfStep
def second (a b : R) := shift a b swing
def common (a b : R) := 1+2*C b*X*first a b

omit [IsDomain R] [CharZero R] in
lemma common_eq (a b : R) : common a b = pull a b central := by
  rw [common, first, shift, halfStep_eq, map_add, map_one, map_mul, map_ofNat, map_mul, pull_X]
  ring

theorem radical (a b : R) : axis (a+4*b) * common a b ^ 2 = axis a := by
  rw [common_eq, ← changeAxis, mul_assoc, ← map_pow, ← map_mul, centralSquare, map_one, mul_one]

theorem link (a b : R) : axis (a+4*b) * second a b = common a b := by
  rw [common_eq, ← changeAxis, second, shift]
  calc
    _ = (geo a*axis a) * (pull a b (1-4*X)*pull a b swing) := by ring
    _ = _ := by rw [inverseAxis, one_mul, ← map_mul, centralSwing]

theorem radicalCube (a b : R) : axis (a+4*b)^3 * second a b^2 = axis a := by
  rw [← radical a b, ← link a b]
  ring

omit [IsDomain R] [CharZero R] in
lemma axis0 (a : R) : constantCoeff (axis a) = 1 := by simp [axis]
omit [IsDomain R] [CharZero R] in
lemma common0 (a b : R) : constantCoeff (common a b) = 1 := by simp [common]
lemma second0 (a b : R) : constantCoeff (second a b) = 1 := by
  have h := congrArg constantCoeff (link a b)
  rwa [map_mul, axis0, one_mul, common0] at h

/-- The constant coefficient removes the extraneous square-root branch. -/
lemma unique (u v p q : PowerSeries R) (hu : constantCoeff u = 1)
    (hp : u*p^2 = v) (hq : u*q^2 = v)
    (hp0 : constantCoeff p = 1) (hq0 : constantCoeff q = 1) : p = q := by
  have h1 : u ≠ 0 := by intro h; simp [h] at hu
  have h2 : p+q ≠ 0 := by
    intro h
    have e := congrArg constantCoeff h
    rw [map_add, hp0, hq0, map_zero] at e
    norm_num at e
  have h := mul_left_cancel₀ h1 (hp.trans hq.symm)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (p-q)*(p+q) = 0 by
    linear_combination h)).resolve_right h2)

omit [IsDomain R] [CharZero R] in
theorem row171814 (x : R) (n : ℕ) :
    coeff n (first x 1) =
      ∑ k ∈ range (n+1), (n.choose k:R) * ((2*(n-k)+1).choose (n-k+1):R) * x^k := by
  rw [first, coefficient, ← sum_range_reflect
    (fun k => (n.choose k:R) * x^(n-k) * (1:R)^k * coeff k halfStep)]
  apply sum_congr rfl
  intro k hk
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [Nat.add_sub_cancel, Nat.choose_symm h, show n-(n-k) = k by omega,
    one_pow, mul_one, halfStep, coeff_mk]
  ring

omit [IsDomain R] [CharZero R] in
theorem row163945 (x : R) (n : ℕ) :
    coeff n (second (-1) x) =
      ∑ k ∈ range (n+1), (-1:R)^(n-k) * (n.choose k:R) *
        (((2*k+1:ℕ):R)*k.centralBinom)*x^k := by
  rw [second, coefficient]
  apply sum_congr rfl
  intro k _
  rw [swing, coeff_mk]
  ring

theorem A171814 (x : R) :
    axis (x+4) * (1+2*(X*first x 1))^2 = axis x ∧
    constantCoeff (1+2*(X*first x 1)) = 1 := by
  exact ⟨by simpa [common, mul_assoc] using radical x 1, by simp⟩

theorem A163945 (x : R) :
    (1+C (1-4*x)*X)^3 * second (-1) x^2 = 1+X ∧
    constantCoeff (second (-1) x) = 1 := by
  refine ⟨?_, second0 _ _⟩
  have h := radicalCube (-1) x
  unfold axis at h
  rw [map_add, map_neg, map_one] at h
  rw [map_sub, map_one]
  linear_combination h

/-- The separate 2023 expression already fails in column zero at every positive index. -/
theorem correction (n : ℕ) (hn : 0 < n) : (-1:ℤ)^n ≠ 1+(n:ℤ) := by
  intro h
  have e := congrArg (· ^ (2:ℕ)) h
  rw [← pow_mul, Nat.mul_comm n, pow_mul, neg_sq, one_pow, one_pow] at e
  have hp : 0 < (n:ℤ) := by exact_mod_cast hn
  nlinarith

#print axioms coefficient
#print axioms swingFactorial
#print axioms centralSquare
#print axioms radical
#print axioms radicalCube
#print axioms unique
#print axioms row171814
#print axioms row163945
#print axioms A171814
#print axioms A163945
#print axioms correction
end TwinRadicals
end
