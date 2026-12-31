/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A225294. A periodic denominator turns the defining power-series
  equation into a single polynomial identity with a unique solution.
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HannaParity

open PowerSeries Finset
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

def factor (A : R⟦X⟧) (j : ℕ) : R⟦X⟧ := 1 - (j : R⟦X⟧) * X * A

def denom (A : R⟦X⟧) (n : ℕ) : R⟦X⟧ := ∏ j ∈ range n, factor A (j+1)

def summand (A : R⟦X⟧) (n : ℕ) : R⟦X⟧ := X^n * invOfUnit (denom A n) 1

/-- Equality with the stated infinite sum, coefficient by coefficient.
The omitted terms all contain the factor X^(n+1). -/
def Equation (A : R⟦X⟧) : Prop :=
  ∀ n : ℕ, X^(n+1) ∣ A - ∑ k ∈ range (n+1), summand A k

def rem (A : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => A - 1
  | j+1 => factor A (j+1) * rem A j - X^(j+1)

variable (A : R⟦X⟧)

@[simp] theorem const_factor (j : ℕ) : constantCoeff (factor A j) = 1 := by
  simp [factor]

@[simp] theorem const_denom (j : ℕ) : constantCoeff (denom A j) = 1 := by
  simp [denom, map_prod]

private theorem step (j : ℕ) : denom A (j+1) = factor A (j+1) * denom A j := by
  simp [denom, prod_range_succ, mul_comm]

theorem cancel (n : ℕ) : denom A n * summand A n = X^n := by
  rw [summand, mul_left_comm, mul_invOfUnit _ _ (by simp),mul_one]

theorem remainder (n : ℕ) :
    rem A n = denom A n * (A - ∑ k ∈ range (n+1), summand A k) := by
  induction n with
  | zero =>
    rw [rem, sum_range_one, mul_sub, cancel, pow_zero]
    simp [denom]
  | succ n ih =>
    rw [sum_range_succ _ (n+1), ← sub_sub, mul_sub, cancel, rem, ih, step, mul_assoc]

variable {A}

theorem criterion : Equation A ↔ ∀ j : ℕ, X^(j+1) ∣ rem A j := by
  unfold Equation
  refine forall_congr' fun j => ?_
  have hu : IsUnit (denom A j) := isUnit_iff_constantCoeff.mpr (by simp)
  rw [remainder, hu.dvd_mul_left]

private theorem map_rem (f : R →+* S) (n : ℕ) :
    PowerSeries.map f (rem A n) = rem (PowerSeries.map f A) n := by
  induction n with
  | zero => simp [rem]
  | succ n ih => simp only [rem, map_sub, map_mul, map_pow, map_X, ih, factor,
      map_one, map_natCast]

theorem Equation.map (h : Equation A) (f : R →+* S) : Equation (PowerSeries.map f A) := by
  refine criterion.mpr fun n => ?_
  have hv := map_dvd (PowerSeries.map f) (criterion.mp h n)
  rwa [map_rem, map_pow, map_X] at hv

/-- A change in the input multiplies by a series with constant term one. -/
private theorem change_input (A B : R⟦X⟧) (n : ℕ) :
    ∃ u : R⟦X⟧, constantCoeff u = 1 ∧ rem A n - rem B n = (A-B)*u := by
  induction n with
  | zero => exact ⟨1,by simp,by simp [rem]⟩
  | succ j ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨factor A (j+1)*u - ((j+1:ℕ) : R⟦X⟧)*X*rem B j, by simp [hu], ?_⟩
    rw [rem, rem]
    unfold factor
    linear_combination (1-((j+1:ℕ) : R⟦X⟧)*X*A)*he

/-- Each modulus gives one equation in the unknown series. -/
def Closes (m : ℕ) (A : R⟦X⟧) : Prop := rem A m = X^m * (A-1)

theorem unique_close {m : ℕ} (hm : 0 < m) {B : R⟦X⟧}
    (ha : Closes m A) (hb : Closes m B) : A = B := by
  obtain ⟨u,hu,he⟩ := change_input A B m
  have hi : IsUnit (u-X^m) := by
    apply isUnit_iff_constantCoeff.mpr
    simp [hu, hm.ne']
  apply sub_eq_zero.mp
  apply hi.mul_right_cancel
  rw [zero_mul]
  unfold Closes at ha hb
  linear_combination ha - hb - he

private theorem cycle (A : R⟦X⟧) {m : ℕ} (hz : (m:R) = 0) (n : ℕ) :
    rem A (m+n) - X^m * rem A n = denom A n * (rem A m - X^m*(A-1)) := by
  have hz' : (m:R⟦X⟧) = 0 := by simpa using congrArg (C : R →+* R⟦X⟧) hz
  induction n with
  | zero => simp [denom,rem]
  | succ n ih =>
    have hf : factor A (m+n+1) = factor A (n+1) := by simp [factor,hz']
    rw [← Nat.add_assoc, rem, rem, hf, step,
      Nat.add_assoc m n 1,pow_add X m (n+1)]
    linear_combination factor A (n+1)*ih

theorem closes {m : ℕ} (hz : (m:R) = 0) (h : Equation A) : Closes m A := by
  apply sub_eq_zero.mp
  ext n
  rw [map_zero]
  refine (X_pow_dvd_iff (n := n+1)).mp ?_ n (by omega)
  have hu : IsUnit (denom A n) := isUnit_iff_constantCoeff.mpr (by simp)
  rw [← hu.dvd_mul_left, ← cycle A hz n]
  exact dvd_sub ((pow_dvd_pow X (by omega : n+1 ≤ m+n+1)).trans
    (criterion.mp h (m+n))) (dvd_mul_of_dvd_right (criterion.mp h n) _)

#print axioms criterion
#print axioms Equation.map
#print axioms unique_close
#print axioms closes

/-! ## The formal equation has exactly one solution over any commutative ring. -/

private def approx (R : Type*) [CommRing R] : ℕ → R⟦X⟧
  | 0 => 1
  | n+1 => approx R n - rem (approx R n) (n+1)

private theorem correction (B : R⟦X⟧) (n : ℕ) (h : X^(n+1) ∣ rem B n) :
    X^(n+1) ∣ rem B (n+1) := by
  rw [rem]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_refl _)

private theorem good (n : ℕ) : X^(n+1) ∣ rem (approx R n) n := by
  induction n with
  | zero => simp [approx,rem]
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := change_input (approx R (n+1)) (approx R n) (n+1)
    have hd : X ∣ 1-u := X_dvd_iff.mpr (by simp [hu])
    have hs : rem (approx R (n+1)) (n+1) = rem (approx R n) (n+1) * (1-u) := by
      rw [approx] at he ⊢
      linear_combination he
    rw [hs, pow_succ X (n+1)]
    exact mul_dvd_mul (correction _ _ ih) hd

private theorem stable {j n : ℕ} (h : j ≤ n) :
    coeff j (approx R n) = coeff j (approx R j) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [approx, map_sub, ih, X_pow_dvd_iff.mp (correction _ _ (good (R := R) n)) j
      (by omega), sub_zero]

private def series (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun j => coeff j (approx R j)

private theorem valid : Equation (series R) := by
  refine criterion.mpr fun n => ?_
  have ht : X^(n+1) ∣ series R - approx R n := by
    refine X_pow_dvd_iff.mpr fun j hj => ?_
    rw [map_sub,series,coeff_mk,stable (show j ≤ n by omega),sub_self]
  obtain ⟨u,_,he⟩ := change_input (series R) (approx R n) n
  rw [← sub_add_cancel (rem (series R) n) (rem (approx R n) n), he]
  exact dvd_add (dvd_mul_of_dvd_left ht u) (good _)

theorem exists_unique (R : Type*) [CommRing R] : ∃! A : R⟦X⟧, Equation A := by
  refine ⟨series R, valid, fun B hB => ?_⟩
  apply sub_eq_zero.mp
  ext n
  rw [map_zero]
  refine (X_pow_dvd_iff (n := n+1)).mp ?_ n (by omega)
  obtain ⟨u,hu,he⟩ := change_input B (series R) n
  have hi : IsUnit u := isUnit_iff_constantCoeff.mpr (by simp [hu])
  rw [← hi.dvd_mul_right, ← he]
  exact dvd_sub (criterion.mp hB n) (criterion.mp valid n)

theorem closed_iff {m : ℕ} (hm : 0 < m) (hz : (m:R) = 0) :
    Equation A ↔ Closes m A := by
  refine ⟨closes hz, fun ha => ?_⟩
  obtain ⟨B, hb, _⟩ := exists_unique R
  rwa [unique_close hm ha (closes hz hb)]

#print axioms exists_unique
#print axioms closed_iff

/-! ## A two-step proof of the parity conjecture. -/

theorem modulo_two {A : ℤ⟦X⟧} (h : Equation A) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) A = 1 + X := by
  apply unique_close (m := 2) (by norm_num)
    (closes (ZMod.natCast_self 2) (h.map _))
  have hz : ((2:ℕ):PowerSeries (ZMod 2)) = 0 := by
    rw [← map_natCast (C : ZMod 2 →+* PowerSeries (ZMod 2)), ZMod.natCast_self, map_zero]
  have hf : factor (1 + X : PowerSeries (ZMod 2)) 2 = 1 := by
    unfold factor
    rw [hz, zero_mul,zero_mul,sub_zero]
  rw [Closes, rem, hf, one_mul]
  norm_num [rem,factor]
  norm_num at hz
  linear_combination (-X^2*(1+X)) * hz

theorem hanna {A : ℤ⟦X⟧} (h : Equation A) {n : ℕ} (hn : 1 < n) :
    Even (coeff n A) := by
  have he := congrArg (coeff n) (modulo_two h)
  rw [coeff_map, Int.coe_castRingHom, map_add, coeff_one, coeff_X] at he
  rw [← ZMod.intCast_eq_zero_iff_even]
  simpa [show n ≠ 0 by omega,show n ≠ 1 by omega] using he

#print axioms modulo_two
#print axioms hanna

/-! ## The four-step identity determines all residues at once. -/

abbrev Four := PowerSeries (ZMod 4)

private theorem four_zero : (4:Four) = 0 := by
  change ((4:ℕ):Four) = 0
  rw [← map_natCast (C : ZMod 4 →+* Four), ZMod.natCast_self, map_zero]

private theorem lift_identity (B : Four) :
    rem (1 + X + 2*B) 4 - X^4*((1 + X + 2*B)-1) =
      2*(1+X^3)*(B-(X^2+X^3+X^4)) := by
  have hf : factor (1 + X + 2*B) 4 = 1 := by
    unfold factor
    rw [show ((4:ℕ):Four) = 0 from four_zero, zero_mul, zero_mul, sub_zero]
  rw [rem, hf, one_mul]
  norm_num [rem, factor]
  linear_combination
    (-24*B^4*X^3 + B^3*(-48*X^4 - 36*X^3 + 22*X^2)
     + B^2*(-36*X^5 - 54*X^4 + 9*X^3 + 22*X^2 - 6*X)
     + B*(-12*X^6 - 27*X^5 - 8*X^4 + 14*X^3 + 2*X^2 - 3*X)
     - X^7 - 4*X^6 - 3*X^5 + 2*X^4 + 2*X^3) * four_zero

theorem modulo_four {A : ℤ⟦X⟧} (h : Equation A) :
    PowerSeries.map (Int.castRingHom (ZMod 4)) A =
      1 + X + 2 * (X^2 + X^3 + X^4) := by
  apply unique_close (m := 4) (by norm_num)
    (closes (ZMod.natCast_self 4) (h.map _))
  apply sub_eq_zero.mp
  rw [lift_identity,sub_self,mul_zero]

private theorem band : (X^2 + X^3 + X^4 : Four) =
    ∑ k ∈ Icc 2 4, (X : Four)^k := by
  rw [sum_Icc_succ_top (by norm_num : 2 ≤ 3+1),sum_Icc_succ_top (by norm_num : 2 ≤ 2+1)]
  simp

theorem residues {A : ℤ⟦X⟧} (h : Equation A) {n : ℕ} (hn : 1 < n) :
    ((coeff n A : ℤ) : ZMod 4) = if n ≤ 4 then 2 else 0 := by
  have he := congrArg (coeff n) (modulo_four h)
  rw [coeff_map, Int.coe_castRingHom, band, map_add, map_add, coeff_X,
    coeff_one, coeff_ofNat_mul, map_sum] at he
  simp [coeff_X_pow,show n ≠ 0 by omega,show n ≠ 1 by omega,show 2 ≤ n from hn] at he
  simpa [mul_ite] using he

theorem tail {A : ℤ⟦X⟧} (h : Equation A) {n : ℕ} (hn : 4 < n) :
    4 ∣ coeff n A := by
  have hh := residues h (n := n) (by omega)
  rw [ite_eq_right hn.not_ge, ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  exact hh

#print axioms modulo_four
#print axioms residues
#print axioms tail

end
end HannaParity
end
