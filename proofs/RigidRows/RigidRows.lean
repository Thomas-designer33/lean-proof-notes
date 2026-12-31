/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Two generating functions for A194530, uniformly in the number of maxima.
  Each pass through the functional equation gains one total degree.
-/
module
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace RigidRows
open Finset Polynomial

variable {R T : Type*} [CommRing R] [CommRing T]

def shift (y z : R) := y+z+y*z

/-- Iterate the displayed functional equation from zero. -/
def W (y z : R) : ℕ → R
  | 0 => 0
  | d+1 => z + z*(W y (shift y z) d - W y z d)

/-- In applications b is the reciprocal of 1+y. -/
def P (b : R) (j : ℕ) := ∏ i ∈ range j, (1-b^(i+1))
def U (b p : R) (n : ℕ) := ∑ i ∈ range n, p^i * P b i
def V (b z : R) (n : ℕ) := z * U b (1+z) n

lemma P_succ (b : R) (n : ℕ) : P b (n+1) = P b n * (1-b^(n+1)) :=
  prod_range_succ _ _

lemma P_dvd {y b : R} (hb : (1+y)*b = 1) (n : ℕ) : y^n ∣ P b n := by
  have h : y ∣ 1-b := ⟨b, by linear_combination -hb⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : y ∣ 1-b^(n+1) := h.trans (by simpa using sub_dvd_pow_sub_pow 1 b (n+1))
    rw [P_succ, pow_succ]
    exact mul_dvd_mul ih h'

lemma telescope (b r : R) (n : ℕ) :
    1 + (r-1)*U b r n - r*b*U b (r*b) n = r^n*P b n := by
  induction n with
  | zero => simp [U, P]
  | succ n ih =>
    unfold U at *
    rw [sum_range_succ, sum_range_succ, P_succ, mul_pow]
    linear_combination ih

theorem residual {y b : R} (hb : (1+y)*b = 1) (z : R) (n : ℕ) :
    z + z*(V b (shift y z) n - V b z n) - V b z n =
      z * (1+shift y z)^n * P b n := by
  have h : (1+shift y z)*b = 1+z := by
    rw [show 1+shift y z = (1+z)*(1+y) by unfold shift; ring, mul_assoc, hb, mul_one]
  have e := telescope b (1+shift y z) n
  rw [h] at e
  unfold V
  linear_combination z * e

/-- Rescale z by y. Each substitution then preserves the y-adic filtration. -/
theorem accuracy {y b : R} (hb : (1+y)*b = 1) {z : R} (hz : y ∣ z)
    (d n : ℕ) (hn : d ≤ n) : y^d ∣ W y z d - V b z n := by
  induction d generalizing z with
  | zero => simp
  | succ d ih =>
    have hd := (Nat.le_succ d).trans hn
    have hΦ : y ∣ shift y z := dvd_add (dvd_add dvd_rfl hz) (dvd_mul_right _ _)
    have prev := dvd_sub (ih hΦ hd) (ih hz hd)
    rw [W, show z + z * (W y (shift y z) d - W y z d) - V b z n =
      z * ((W y (shift y z) d - V b (shift y z) n) - (W y z d - V b z n) +
         (1+shift y z)^n * P b n) by linear_combination residual hb z n, pow_succ']
    exact mul_dvd_mul hz (dvd_add prev (((pow_dvd_pow y hd).trans (P_dvd hb n)).mul_left _))

lemma map_W (f : R →+* T) (y z : R) (d : ℕ) :
    f (W y z d) = W (f y) (f z) d := by
  induction d generalizing z with
  | zero => simp [W]
  | succ d ih => simp only [W, map_add, map_mul, map_sub, ih, shift]

lemma map_V (f : R →+* T) (b z : R) (n : ℕ) :
    f (V b z n) = V (f b) (f z) n := by simp [V, U, P]

/-- Two candidate generating polynomials in b, for k+1 maxima. -/
def first (b : R) (k n : ℕ) := ∑ j ∈ range n, (j.choose k : R) * P b j
def second (b : R) (k n : ℕ) :=
  ∑ j ∈ range n, ((j+1).choose (k+1) : R) * b^(j+1) * P b j

theorem summationByParts (b : R) (k n : ℕ) :
    first b k n - second b k n = (n.choose (k+1) : R) * P b n := by
  induction n with
  | zero => simp [first, second]
  | succ n ih =>
    unfold first second at *
    rw [sum_range_succ, sum_range_succ, P_succ, Nat.choose_succ_succ, Nat.cast_add]
    linear_combination ih

lemma coeff_V (b : R) (k n : ℕ) :
    (V (C b) X n).coeff (k+1) = first b k n := by
  unfold V U first
  rw [coeff_X_mul, finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  have h : P (C b) j = C (P b j) := by simp [P]
  rw [h, coeff_mul_C, coeff_one_add_X_pow]

abbrev S := PowerSeries ℚ
def Y : S := PowerSeries.X
def B : S := (1 + Y)⁻¹

lemma invY : (1+Y)*B = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [Y])

/-- Coefficient [y^n z^k] after d iterations. -/
def entry (d n k : ℕ) : ℚ :=
  PowerSeries.coeff n ((W (C Y) X d).coeff k)

theorem row (n k d N : ℕ) (hd : n+(k+1) < d) (hN : d ≤ N) :
    entry d n (k+1) = PowerSeries.coeff n (first B k N) := by
  let f : S[X] := W (C Y) X d - V (C B) X N
  have hb : (1 + C Y) * C B = 1 := by rw [← map_one (C : S →+* S[X]), ← map_add, ← map_mul, invY]
  have acc : (C Y)^d ∣ f.comp (C Y * X) := by
    unfold f
    rw [← coe_compRingHom_apply, map_sub, map_W, map_V]
    simp only [coe_compRingHom, C_comp, X_comp]
    exact accuracy hb (dvd_mul_right _ _) d N hN
  obtain ⟨g, hg⟩ := acc
  have h : Y^d ∣ f.coeff (k+1) * Y^(k+1) := by
    use g.coeff (k+1)
    rw [← comp_C_mul_X_coeff, hg, ← map_pow, coeff_C_mul]
  have e := PowerSeries.X_pow_dvd_iff.mp h (n+(k+1)) hd
  unfold Y at e
  rw [PowerSeries.coeff_mul_X_pow] at e
  unfold f at e
  rw [coeff_sub, coeff_V, map_sub, sub_eq_zero] at e
  exact e

theorem both (n k d N : ℕ) (hd : n+(k+1) < d) (hN : d ≤ N) :
    entry d n (k+1) = PowerSeries.coeff n (first B k N) ∧
    entry d n (k+1) = PowerSeries.coeff n (second B k N) := by
  have h : Y^N ∣ first B k N - second B k N := by
    rw [summationByParts]
    exact (P_dvd invY N).mul_left _
  have h' := PowerSeries.X_pow_dvd_iff.mp h n (by omega)
  rw [map_sub, sub_eq_zero] at h'
  exact ⟨row n k d N hd hN, (row n k d N hd hN).trans h'⟩

/-- The two formulas of Bala, with the scalar 1/2 outside the coefficient. -/
theorem A194530 (n d N : ℕ) (hd : n+2 < d) (hN : d ≤ N) :
    entry d n 2 = PowerSeries.coeff n (∑ j ∈ range N, (j : S) * P B j) ∧
    entry d n 2 = (PowerSeries.coeff n
      (∑ j ∈ range N, (j : S) * ((j:S)+1) * B^(j+1) * P B j)) / 2 := by
  obtain ⟨e, e'⟩ := both n 1 d N hd hN
  refine ⟨by simpa only [first, Nat.choose_one_right] using e, ?_⟩
  have h : (∑ j ∈ range N, (j : S) * ((j:S)+1) * B^(j+1) * P B j) =
      second B 1 N + second B 1 N := by
    unfold second
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have a := congrArg (Nat.cast : ℕ → S) (Nat.add_one_mul_choose_eq j 1)
    rw [Nat.choose_one_right, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_add, Nat.cast_one] at a
    linear_combination B^(j+1) * P B j * a
  rw [h, map_add, e']
  ring

#print axioms residual
#print axioms accuracy
#print axioms summationByParts
#print axioms row
#print axioms both
#print axioms A194530
end RigidRows
end
