/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A098384. Ordered factorizations of a hook, recorded with a second marker.
  X tracks the distinct ordinary labels exponentially. The other variable tracks multiplicity.
-/
module
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace HookSeries
open PowerSeries Finset

abbrev S := PowerSeries ℚ
def E : S := exp ℚ
def D : S := 2-E
def Z : S := D⁻¹
def W : S := E-1
def U : S := Z-1
def Q : S := 2*U
def A : S := E*Z^2
def column (j : ℕ) : S := A*Q^j
def hook (d : ℕ) : S := A*(2*Z)^d

lemma DZ : D*Z = 1 := PowerSeries.mul_inv_cancel _ (by
  rw [D, show (2:S) = 1+1 by ring1, map_sub, map_add, map_one, E, constantCoeff_exp]
  norm_num)

lemma EZ : E*Z = 2*Z-1 := by
  have h := DZ
  unfold D at h
  linear_combination -h

lemma U_eq : U = W*Z := by
  rw [U, W, sub_mul, EZ]
  ring1

lemma DA : D*A = E*Z := by rw [A, sq, mul_left_comm D, ← mul_assoc D, DZ, one_mul]

lemma DQ : D*Q = 2*W := by rw [Q, U_eq, mul_left_comm, mul_comm W Z, ← mul_assoc D, DZ, one_mul]

lemma columnFormula (j : ℕ) :
    column j = 2^j * E * (1-E)^j * (E-2)⁻¹^(j+2) := by
  have h : (E-2)⁻¹ = -Z := by
    have h : (E-2)*(-Z) = 1 := by rw [show E-2 = -D by unfold D; ring1, neg_mul_neg, DZ]
    have hh : constantCoeff (E-2) ≠ 0 := by
      rw [show (2:S) = 1+1 by ring1, map_sub, map_add, map_one, E, constantCoeff_exp]
      norm_num
    calc
      _ = (E-2)⁻¹ * ((E-2)*(-Z)) := by rw [h, mul_one]
      _ = _ := by rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hh, one_mul]
  rw [column, A, Q, U_eq, h, show 1-E = -W by unfold W; ring1, pow_add,
      mul_assoc (2^j*E), ← mul_assoc ((-W)^j), ← mul_pow, neg_mul_neg, mul_pow, mul_pow]
  ring1

/-- Lists of nonempty factors, including the empty list. Multiply by 1-Y to clear the local geometric series. -/
def lists : PowerSeries S :=
  mk fun s => match s with
    | 0 => Z
    | d+1 => hook d

theorem listEquation : (C D - X * C (2:S)) * lists = 1-X := by
  apply PowerSeries.ext
  intro s
  rw [sub_mul, mul_assoc, map_sub, coeff_C_mul, map_sub]
  cases s with
  | zero => simp [lists, DZ]
  | succ d =>
    rw [coeff_succ_X_mul, coeff_C_mul]
    cases d with
    | zero =>
      simp only [lists, coeff_mk, hook, pow_zero, mul_one, DA, EZ]
      norm_num
    | succ d =>
      simp [lists, hook, coeff_X]
      rw [pow_succ]
      linear_combination 2 * A * (2*Z)^d * DZ

/-- The single binomial transform with parameter 2 is the ordinary transform twice. -/
theorem recover (d : ℕ) :
    hook d = ∑ j ∈ range (d+1), (d.choose j : S) * (2:S)^(d-j) * column j := by
  rw [hook, show 2*Z = Q+2 by unfold Q U; ring1, add_pow, mul_sum]
  exact sum_congr rfl fun j _ => by rw [column]; ring1

/-- Exponential in X and ordinary in the marker for columns. -/
def grid : PowerSeries S := mk column

lemma geometric : (1-X*C Q) * grid = C A := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, mul_assoc, map_sub]
  cases n with
  | zero => simp [grid, column]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_C_mul]
    simp [grid, column, pow_succ]
    ring1

theorem generatingFunction :
    (C D * (C D - X*C (2*W))) * grid = C E := by
  have ha : D^2 * A = E := by
    rw [sq, mul_assoc, DA, mul_left_comm, DZ, mul_one]
  have h : C D - X*C (2*W) = C D * (1-X*C Q) := by rw [← DQ, map_mul]; ring1
  rw [h, ← mul_assoc, ← map_mul, ← sq, mul_assoc, geometric, ← map_mul, ha]

/-- Extract the nth exponential coefficient. -/
def atE (n : ℕ) (f : S) := (n.factorial : ℚ) * coeff n f
def T (n j : ℕ) := atE n (column j)

lemma atE_deriv (n : ℕ) (f : S) : atE n (derivative f) = atE (n+1) f := by
  rw [atE, coeff_derivative, atE, Nat.factorial_succ]
  push_cast
  ring1

lemma atE_add (n : ℕ) (f g : S) : atE n (f+g) = atE n f + atE n g := by
  rw [atE, atE, atE, map_add, mul_add]

lemma atE_scale (n : ℕ) (f : S) (j : ℕ) :
    atE n ((j:S)*f) = (j:ℚ) * atE n f := by
  rw [atE, coeff_natCast_mul, atE]; ring1

lemma dE : derivative E = E := derivative_exp _
lemma dU : derivative U = A := by
  rw [U, map_sub, derivative_one, sub_zero, Z, derivative_inv', D, map_sub,
      show (2:S) = 1+1 by ring1, map_add, derivative_one, dE]
  unfold A Z D
  rw [show (1:S)+1=2 by ring1]
  ring1

lemma dQ : derivative Q = 2*A := by
  rw [Q, two_mul, map_add, dU, two_mul]

lemma dA : derivative A = (3+2*Q)*A := by
  have h : derivative Z = A := by simpa [U] using dU
  have g : E*Z = 1+Q := by rw [EZ, Q, U]; ring1
  conv_lhs => rw [A, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_pow, dE, h]
  norm_num
  rw [show E * (2*Z*A) = 2*(E*Z)*A by ring1, g, show Z^2*E = A by rw [A, mul_comm]]
  ring1

lemma quadratic : 2*A = 2 + 3*Q + Q^2 := by
  rw [A, sq, ← mul_assoc E, EZ, Q, U]
  ring1

lemma dColumn (j : ℕ) : derivative (column (j+1)) =
    ((2*(j+1):ℕ):S) * column j + ((3*(j+2):ℕ):S) * column (j+1) +
      ((j+3:ℕ):S) * column (j+2) := by
  unfold column
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_pow, dA, dQ, quadratic]
  push_cast
  ring1

theorem recurrence (n j : ℕ) : T (n+1) (j+1) =
    2*((j:ℚ)+1)*T n j + 3*((j:ℚ)+2)*T n (j+1) + ((j:ℚ)+3)*T n (j+2) := by
  unfold T
  rw [← atE_deriv, dColumn, atE_add, atE_add, atE_scale, atE_scale, atE_scale]
  push_cast
  rfl

theorem firstColumn (n : ℕ) : T (n+1) 0 = 3*T n 0 + 2*T n 1 := by
  have h : derivative (column 0) = ((3:ℕ):S)*column 0 + ((2:ℕ):S)*column 1 := by
    simp only [column, pow_zero, mul_one, pow_one, dA, Nat.cast_ofNat]
    ring1
  unfold T
  rw [← atE_deriv, h, atE_add, atE_scale, atE_scale, Nat.cast_ofNat, Nat.cast_ofNat]

/-- A194649's column EGF for positive sizes. -/
def tree (j : ℕ) : S := C ((2:ℚ)^j) * U^(j+1)

theorem treeDerivative (j : ℕ) :
    derivative (tree j) = ((j+1:ℕ):S) * column j := by
  rw [tree, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero,
      derivative_pow, Nat.add_sub_cancel, dU, column, Q, mul_pow, map_pow,
      show C (2:ℚ) = (2:S) by
        rw [show (2:ℚ) = 1+1 by ring1, map_add, map_one]; ring1]
  ring1

theorem treeLink (n j : ℕ) : atE (n+1) (tree j) = ((j:ℚ)+1)*T n j := by
  rw [← atE_deriv, treeDerivative, atE_scale, Nat.cast_add, Nat.cast_one, T]

lemma stirling (n i : ℕ) :
    atE n (W^i) = (i.factorial:ℚ) * n.stirlingSecond i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [atE]
    | succ i => simp [atE, coeff_zero_eq_constantCoeff, W, E]
  | succ n ih =>
    cases i with
    | zero => simp [atE]
    | succ i =>
      have w : derivative W = 1+W := by rw [W, map_sub, dE, derivative_one]; ring1
      have h : derivative (W^(i+1)) =
          ((i+1:ℕ):S)*W^i + ((i+1:ℕ):S)*W^(i+1) := by
        rw [derivative_pow, w, Nat.add_sub_cancel]
        ring1
      rw [← atE_deriv, h, atE_add, atE_scale, atE_scale, ih, ih,
          Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      push_cast
      ring1

def part (j m : ℕ) : S := ∑ i ∈ range m, C (i.choose j : ℚ) * W^(i+1)

lemma part_zero (m : ℕ) : part 0 (m+1) = W*(1 + part 0 m) := by
  unfold part
  rw [sum_range_succ', mul_add, mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, map_one, one_mul, mul_one,
    zero_add, pow_one, ← pow_succ', add_comm]

lemma part_succ (j m : ℕ) : part (j+1) (m+1) = W*(part j m + part (j+1) m) := by
  unfold part
  rw [sum_range_succ', ← sum_add_distrib, mul_sum]
  simp only [Nat.choose_zero_succ, Nat.cast_zero, map_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro i _
  rw [Nat.choose_succ_succ, Nat.cast_add, map_add]
  ring1

theorem truncate (j m : ℕ) : W^(m+1) ∣ U^(j+1) - part j m := by
  induction m generalizing j with
  | zero =>
    simp only [part, range_zero, sum_empty, sub_zero, zero_add, U_eq, pow_succ', pow_zero, mul_one]
    exact dvd_mul_of_dvd_left (dvd_mul_right W Z) _
  | succ m ih =>
    have e : U = W*(1+U) := by rw [show 1+U = Z by unfold U; ring1, ← U_eq]
    rw [pow_succ' W (m+1)]
    cases j with
    | zero =>
      rw [part_zero, pow_one, show U-W*(1+part 0 m) = W*(U^(0+1)-part 0 m)
          by norm_num; linear_combination e]
      exact mul_dvd_mul dvd_rfl (ih 0)
    | succ j =>
      rw [part_succ, show U^(j+1+1)-W*(part j m+part (j+1) m) =
          W*((U^(j+1)-part j m)+(U^(j+1+1)-part (j+1) m)) by
          linear_combination U^(j+1) * e]
      exact mul_dvd_mul dvd_rfl (dvd_add (ih j) (ih (j+1)))

theorem coefficientU (n j : ℕ) :
    atE n (U^(j+1)) =
      ∑ i ∈ range n, (i.choose j : ℚ) * (i+1).factorial * n.stirlingSecond (i+1) := by
  have w : (X:S) ∣ W := X_dvd_iff.mpr (by simp [W, E])
  have h := X_pow_dvd_iff.mp ((pow_dvd_pow_of_dvd w (n+1)).trans (truncate j n))
    n (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at h
  rw [atE, h, part, map_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_C_mul, mul_left_comm, ← atE, stirling]
  ring1

/-- Bala's Stirling formula. Indices i below j have zero binomial factor. -/
theorem explicitT (n j : ℕ) :
    T n j = (2:ℚ)^j * ∑ i ∈ range (n+1),
      ((i+1).choose (j+1) : ℚ) * i.factorial * (n+1).stirlingSecond (i+1) := by
  have h := treeLink n j
  have k : atE (n+1) (tree j) = (2:ℚ)^j * atE (n+1) (U^(j+1)) := by
    rw [tree, atE, atE, coeff_C_mul]; ring1
  rw [k, coefficientU] at h
  apply mul_left_cancel₀ (show (j:ℚ)+1 ≠ 0 by positivity)
  rw [← h, mul_left_comm ((j:ℚ)+1)]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have v := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq i j)
  push_cast at v
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  linear_combination (i.factorial:ℚ) * ((n+1).stirlingSecond (i+1):ℚ) * v

/-- Recovery of each hook count at the level of individual coefficients. -/
theorem recovery (n d : ℕ) :
    atE n (hook d) = ∑ j ∈ range (d+1), (d.choose j : ℚ) * 2^(d-j) * T n j := by
  rw [recover, atE, map_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [show (d.choose j : S)*2^(d-j) = C ((d.choose j:ℚ)*2^(d-j)) by
    rw [map_mul, map_pow, map_natCast, show C (2:ℚ) = (2:S) by
      rw [show (2:ℚ) = 1+1 by ring1, map_add, map_one]; ring1]]
  rw [coeff_C_mul, T, atE]
  ring1

def transform (f : ℕ → S) (d : ℕ) := ∑ j ∈ range (d+1), (d.choose j : S)*f j

lemma binomial (a q : S) (d : ℕ) :
    transform (fun j => a*q^j) d = a*(q+1)^d := by
  rw [transform, add_pow, mul_sum]
  exact sum_congr rfl fun i _ => by rw [one_pow]; ring1

theorem twice : transform (transform column) = hook := by
  have h : transform column = fun j => A*(Q+1)^j := funext (binomial A Q)
  funext d
  rw [h, binomial, hook, Q, U, show 2*(Z-1)+1+1=2*Z by ring1]

theorem triangular (n k : ℕ) (h : n < k) : T n k = 0 := by
  have w : (X:S) ∣ W := X_dvd_iff.mpr (by simp [W, E])
  have q : (X:S) ∣ Q := by rw [Q, U_eq]; exact (w.mul_right _).mul_left _
  have e := X_pow_dvd_iff.mp ((pow_dvd_pow_of_dvd q k).mul_left A) n h
  rw [T, atE, column, e, mul_zero]

/-- Row n+1 of A194649 in coefficient form. -/
def P (n j : ℕ) : ℚ := atE (n+1) (tree j)

lemma initial : T 0 0 = 1 := by
  have h : constantCoeff D = 1 := by
    rw [D, show (2:S) = 1+1 by ring1, map_sub, map_add, map_one, E, constantCoeff_exp]
    ring1
  have z : constantCoeff Z = 1 := by
    have e := congrArg constantCoeff DZ
    rwa [map_mul, h, one_mul, map_one] at e
  simp [T, atE, column, A, coeff_zero_eq_constantCoeff, z, E]

theorem treeInitial (j : ℕ) : P 0 j = if j = 0 then 1 else 0 := by
  rw [P, treeLink]
  cases j with
  | zero => simp [initial]
  | succ j => rw [triangular _ _ (by omega), mul_zero, ite_eq_right (Nat.succ_ne_zero _)]

theorem treeBoundary (n : ℕ) : P (n+1) 0 = 3*P n 0 + P n 1 := by
  simp only [P, treeLink, firstColumn]
  push_cast
  ring1

theorem treeRecurrence (n j : ℕ) :
    P (n+1) (j+1) = ((j:ℚ)+2)*(2*P n j+3*P n (j+1)+P n (j+2)) := by
  simp only [P, treeLink, recurrence]
  push_cast
  ring1

#print axioms twice
#print axioms triangular
#print axioms treeInitial
#print axioms treeBoundary
#print axioms treeRecurrence
#print axioms listEquation
#print axioms recover
#print axioms recovery
#print axioms generatingFunction
#print axioms columnFormula
#print axioms firstColumn
#print axioms recurrence
#print axioms treeLink
#print axioms explicitT
end HookSeries
end
