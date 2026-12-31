/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Odd Lambert series and A113411. The arithmetic progression itself is a divisor test.
-/
module
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.NormNum
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace OddLambert
open Finset PowerSeries

/-- The defining excess in A113411. -/
def excess (m : ℕ) : ℤ :=
  (#{d ∈ (2*m+1).divisors | d%8 = 1 ∨ d%8 = 3} : ℤ) -
  (#{d ∈ (2*m+1).divisors | d%8 = 5 ∨ d%8 = 7} : ℤ)

/-- The series X^i / (1-X^(2i+1)), with its coefficients given arithmetically. -/
def ray (i : ℕ) : PowerSeries ℤ :=
  mk fun m => if 2*i+1 ∣ 2*m+1 then 1 else 0

theorem denominator (i : ℕ) : (1-X^(2*i+1))*ray i = X^i := by
  ext m
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow]
  simp only [ray, coeff_mk]
  by_cases h : 2*i+1 ≤ m
  · have e : (2*i+1 ∣ 2*(m-(2*i+1))+1) ↔ 2*i+1 ∣ 2*m+1 := by
      rw [Nat.dvd_add_iff_left (dvd_mul_left (2*i+1) 2),
          show 2*(m-(2*i+1))+1 + 2*(2*i+1) = 2*m+1 by omega]
    simp [h, e, show m ≠ i by omega]
  · have e : (2*i+1 ∣ 2*m+1) ↔ m = i := by
      constructor
      · intro hv
        have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hv (by omega)
        omega
      · rintro rfl
        exact dvd_rfl
    simp [h, e]

lemma oddDiv {d m : ℕ} (hd : d ∈ (2*m+1).divisors) : d%2 = 1 :=
  Nat.odd_iff.mp (Odd.of_dvd_nat (show Odd (2*m+1) from ⟨m, rfl⟩) (Nat.mem_divisors.mp hd).1)

/-- Any arithmetic weight is allowed. Cut off anywhere beyond the desired degree. -/
theorem weighted (w : ℕ → ℤ) (m N : ℕ) (hN : m < N) :
    coeff m (∑ i ∈ range N, C (w (2*i+1)) * ray i) =
      ∑ d ∈ (2*m+1).divisors, w d := by
  simp only [map_sum, coeff_C_mul, ray, coeff_mk, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_bij' (fun i _ => 2*i+1) (fun d _ => d/2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2, by omega⟩
  · intro d hd
    have h := (Nat.mem_divisors.mp hd).1
    have hd' := Nat.le_of_dvd (by omega) h
    have ho := oddDiv hd
    rw [mem_filter, mem_range, show 2*(d/2)+1 = d by omega]
    exact ⟨by omega, h⟩
  · intro i _
    omega
  · intro d hd
    have := oddDiv hd
    omega
  · intro _ _
    rfl

def sign (d : ℕ) : ℤ := (-1)^(d/4)

lemma signRule (d : ℕ) (h : d%2 = 1) :
    sign d = (if d%8 = 1 ∨ d%8 = 3 then 1 else 0) -
             (if d%8 = 5 ∨ d%8 = 7 then 1 else 0) := by
  unfold sign
  by_cases he : Even (d/4)
  · rw [he.neg_one_pow]
    rw [Nat.even_iff] at he
    rw [ite_eq_left (by omega), ite_eq_right (by omega), sub_zero]
  · rw [Nat.even_iff] at he
    have ho : Odd (d/4) := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_one_pow, ite_eq_right (by omega), ite_eq_left (by omega), zero_sub]

theorem character (m : ℕ) : (∑ d ∈ (2*m+1).divisors, sign d) = excess m := by
  rw [sum_congr rfl (fun d hd => signRule d (oddDiv hd)), sum_sub_distrib,
      ← sum_filter, ← sum_filter]
  simp [excess]

lemma triangleParity (i : ℕ) :
    (-1:ℤ)^(i*(i-1)/2) = sign (2*i+1) := by
  have eq : ∀ n : ℕ, (-1:ℤ)^((n+1)*n/2) = (-1:ℤ)^((n+1)/2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h : (n+1+1)*(n+1)/2 = (n+1)*n/2 + (n+1) := by
        rw [show (n+1+1)*(n+1) = (n+1)*n+2*(n+1) by ring]
        omega
      rw [h, pow_add, ih, ← pow_add,
        show (n+1)/2+(n+1) = (n+1+1)/2 + 2*((n+1)/2) by omega, pow_add, pow_mul]
      norm_num
  cases i with
  | zero => simp [sign]
  | succ i =>
    rw [Nat.add_sub_cancel, eq, sign, show (2*(i+1)+1)/4 = (i+1)/2 by omega]

def oneSided (N : ℕ) : PowerSeries ℤ :=
  ∑ i ∈ range N, C ((-1:ℤ)^(i*(i-1)/2)) * ray i

theorem unilateral (m N : ℕ) (hN : m < N) :
    coeff m (oneSided N) = excess m := by
  simp only [oneSided, triangleParity]
  exact (weighted sign m N hN).trans (character m)

/-- Expansion at zero of X^a / (1-X^(2a+1)) for a signed exponent a.
For a<0, multiply numerator and denominator by X^(-2a-1) first. -/
def signedRay (a : ℤ) : PowerSeries ℤ :=
  if 0 ≤ a then ray a.toNat else -ray (-a-1).toNat

theorem negativeDenominator (s : ℕ) :
    (X^(2*s+1)-1)*signedRay (-(s:ℤ)-1) = X^s := by
  rw [signedRay, ite_eq_right (by omega), show (-(-(s:ℤ)-1)-1).toNat = s by omega,
      ← neg_sub 1, neg_mul_neg, denominator]

/-- c=0 or c=1 selects the two bilateral expressions. -/
def term (c : ℕ) (k : ℤ) := C ((-1:ℤ)^k.natAbs) * signedRay (2*k+c)
def bilateral (c N M : ℕ) :=
  (∑ j ∈ range N, term c j) + ∑ j ∈ range M, term c (-(j:ℤ)-1)

def half (c N : ℕ) : PowerSeries ℤ := ∑ j ∈ range N, C ((-1:ℤ)^j) * ray (2*j+c)

lemma positivePart (c j : ℕ) : term c j = C ((-1:ℤ)^j) * ray (2*j+c) := by
  rw [term, signedRay, ite_eq_left (by omega),
    show (2*(j:ℤ)+c).toNat = 2*j+c by omega, Int.natAbs_natCast]

lemma negativePart (c j : ℕ) (hc : c ≤ 1) :
    term c (-(j:ℤ)-1) = C ((-1:ℤ)^j) * ray (2*j+(1-c)) := by
  rw [term, signedRay, ite_eq_right (by omega),
    show (-(2*(-(j:ℤ)-1)+c)-1).toNat = 2*j+(1-c) by omega,
    show (-(j:ℤ)-1).natAbs = j+1 by omega, pow_succ, mul_neg_one, map_neg, neg_mul_neg]

theorem splitBilateral (c N M : ℕ) (hc : c ≤ 1) :
    bilateral c N M = half c N + half (1-c) M := by
  simp only [bilateral, half, positivePart, negativePart c _ hc]

theorem interleave (N : ℕ) : half 0 N + half 1 N = oneSided (2*N) := by
  induction N with
  | zero => simp [half, oneSided]
  | succ n ih =>
    unfold half oneSided at *
    rw [sum_range_succ, sum_range_succ, Nat.mul_succ, sum_range_succ, sum_range_succ]
    rw [triangleParity, triangleParity, sign, sign, show (2*(2*n)+1)/4 = n by omega,
        show (2*(2*n+1)+1)/4 = n by omega, Nat.add_zero]
    linear_combination ih

lemma stable (m c N M : ℕ) (hN : m < 2*N) (hM : N ≤ M) :
    coeff m (half c N) = coeff m (half c M) := by
  simp only [half, map_sum, coeff_C_mul, ray, coeff_mk]
  apply sum_subset (range_mono hM)
  intro j _ hj
  rw [mem_range] at hj
  have h : ¬ 2*(2*j+c)+1 ∣ 2*m+1 := by
    intro he
    have := Nat.le_of_dvd (by omega) he
    omega
  rw [ite_eq_right h, mul_zero]

/-- Any sufficiently long independent positive and negative cutoffs give the same answer. -/
theorem A113411 (m L N M : ℕ) (hL : m < L) (hN : m < 2*N) (hM : m < 2*M) :
    coeff m (oneSided L) = excess m ∧
    coeff m (bilateral 0 N M) = excess m ∧ coeff m (bilateral 1 N M) = excess m := by
  have h := unilateral m (2*(N+M)) (by omega)
  rw [← interleave, map_add] at h
  refine ⟨unilateral m L hL, ?_, ?_⟩
  · rw [splitBilateral 0 N M (by omega), map_add, stable m 0 N (N+M) hN (by omega),
        stable m (1-0) M (N+M) hM (by omega)]
    exact h
  · rw [splitBilateral 1 N M (by omega), map_add, stable m 1 N (N+M) hN (by omega),
        stable m (1-1) M (N+M) hM (by omega), add_comm]
    exact h

#print axioms denominator
#print axioms negativeDenominator
#print axioms weighted
#print axioms character
#print axioms unilateral
#print axioms interleave
#print axioms A113411
end OddLambert
end
