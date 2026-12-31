/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Peter Bala, A292042 (15 January 2021).
  A finite identity whose remainder starts beyond the requested degree.
  https://oeis.org/A292042
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace EulerNeighbors
open Finset
variable {K : Type*} [CommRing K]

def tri : ℕ → ℕ
  | 0 => 0
  | k+1 => tri k + (k+1)

def down (k : ℕ) := k*(k-1)/2

theorem triangle (k : ℕ) : 2*tri k = k*(k+1) := by
  induction k with
  | zero => simp [tri]
  | succ k ih => rw [tri,mul_add,ih]; ring

theorem down_next (k : ℕ) : down (k+1) = tri k := by
  unfold down
  rw [Nat.add_sub_cancel,mul_comm,←triangle]
  omega

theorem down_two (k : ℕ) : down (k+2) = down k + (2*k+1) := by
  cases k with
  | zero => rfl
  | succ k => rw [down_next,down_next,tri,tri]; omega

structure Denom (x : K) (D : ℕ → K) : Prop where
  first : D 0 = 1
  next (k : ℕ) : (1-x^(k+1))*D (k+1) = D k

variable {x i : K} {D : ℕ → K}

def t (x : K) (D : ℕ → K) (k : ℕ) := x^tri k * D k

theorem split (h : Denom x D) (k : ℕ) :
    x^tri k * D (k+1) = t x D k + t x D (k+1) := by
  unfold t
  rw [tri,pow_add]
  linear_combination x^tri k * h.next k

def E (x : K) (D : ℕ → K) (d : ℕ) (a : K) :=
  ∑ k ∈ range (d+1), a^k*t x D k

def P (x a : K) (m : ℕ) := ∏ j ∈ range m, (1+a*x^(j+1))

theorem euler_step (h : Denom x D) (d : ℕ) (a : K) :
    E x D d a - (1+a*x)*E x D d (a*x) =
      -(a*x)*((a*x)^d*t x D d) := by
  induction d with
  | zero =>
    simp [E]
    ring
  | succ d ih =>
    have r : t x D (d+1) = x^(d+1)*(t x D d+t x D (d+1)) := by
      rw [←split h]
      unfold t
      rw [tri,pow_add]
      ring
    unfold E at *
    rw [sum_range_succ,sum_range_succ (n:=d+1) (f:=fun k => (a*x)^k*t x D k)]
    simp only [mul_pow] at ih ⊢
    linear_combination ih + a^(d+1) * r

theorem iterate_step (h : Denom x D) (d m : ℕ) (a : K) :
    x^(d+1) ∣ E x D d a - P x a m * E x D d (a*x^m) := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    let b := a*x^m
    have e : x^(d+1) ∣ E x D d b - (1+b*x)*E x D d (b*x) := by
      rw [euler_step h]
      refine ⟨-(b^(d+1))*t x D d,?_⟩
      rw [mul_pow]
      ring
    have hp : P x a (m+1) = P x a m * (1+b*x) := by
      simp only [P,prod_range_succ,b,pow_succ,mul_assoc]
    rw [hp, show a*x^(m+1)=b*x by simp [b,pow_succ,mul_assoc]]
    have eq : E x D d a - P x a m * (1+b*x) * E x D d (b*x) =
        (E x D d a - P x a m * E x D d b) +
        P x a m * (E x D d b - (1+b*x)*E x D d (b*x)) := by ring
    rw [eq]
    exact dvd_add ih (dvd_mul_of_dvd_right e _)

theorem euler (h : Denom x D) (d : ℕ) (a : K) :
    x^(d+1) ∣ E x D d a - P x a d := by
  have e : x^(d+1) ∣ E x D d (a*x^d)-1 := by
    rw [E,sum_range_succ']
    simp only [pow_zero,t,tri,one_mul,h.first,add_sub_cancel_right]
    apply dvd_sum
    intro j _
    rw [mul_pow]
    have hd : x^d ∣ (x^d)^(j+1) := dvd_pow_self _ (by omega)
    have hx : x ∣ x^(tri j+(j+1)) := dvd_pow_self _ (by omega)
    rw [pow_succ]
    exact mul_dvd_mul (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left hx _)
  rw [show E x D d a - P x a d =
    (E x D d a - P x a d * E x D d (a*x^d)) +
    P x a d * (E x D d (a*x^d)-1) by ring]
  exact dvd_add (iterate_step h d d a) (dvd_mul_of_dvd_right e _)

def w (K : Type*) [CommRing K] (k : ℕ) : K := (-1:K)^down k

theorem shift (k : ℕ) : w K (k+2) = -w K k := by
  simp [w,down_two,pow_add,pow_mul]

theorem weights (hi : i^2 = -1) (k : ℕ) :
    w K k + w K (k+1) = i^k+(-i)^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [w,down]
  | one => simp [w,down]
  | more k ih _ =>
    rw [show k+2+1=k+1+2 by omega,shift,shift,pow_add i,pow_add (-i),neg_sq,hi]
    linear_combination -ih

def T (x : K) (D : ℕ → K) (j : ℕ) := (-x)^down j * D j

theorem neighbors (h : Denom x D) (k : ℕ) :
    T x D (k+1) = w K (k+1)*(t x D k+t x D (k+1)) := by
  rw [T,w,←split h,down_next,neg_eq_neg_one_mul x,mul_pow,mul_assoc]

theorem paired (h : Denom x D) (hi : i^2 = -1) (d : ℕ) :
    ∑ j ∈ range (d+2), T x D j =
      E x D d i + E x D d (-i) + w K (d+1)*t x D (d+1) := by
  induction d with
  | zero =>
    rw [sum_range_succ,neighbors h 0,sum_range_one]
    simp [T,E,w,t,down,tri,h.first]
    ring
  | succ d ih =>
    rw [show d+1+2=d+2+1 by omega,sum_range_succ,ih,neighbors h (d+1)]
    unfold E
    rw [sum_range_succ (n:=d+1),sum_range_succ (n:=d+1) (f:=fun k => (-i)^k*t x D k)]
    linear_combination (t x D (d+1))*weights hi (d+1)

theorem finite (h : Denom x D) (hi : i^2 = -1) (d : ℕ) :
    x^(d+1) ∣ (∑ j ∈ range (d+2), T x D j) - (P x i d + P x (-i) d) := by
  have r : x^(d+1) ∣ w K (d+1)*t x D (d+1) := by
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow
    rw [tri]
    omega
  rw [paired h hi,show E x D d i + E x D d (-i) + w K (d+1)*t x D (d+1) -
      (P x i d + P x (-i) d) =
    (E x D d i - P x i d) + (E x D d (-i) - P x (-i) d) + w K (d+1)*t x D (d+1) by ring]
  exact dvd_add (dvd_add (euler h d i) (euler h d (-i))) r

section Formal
open PowerSeries
variable {F : Type*} [Field F]

def Q (F : Type*) [Field F] (n : ℕ) : PowerSeries F :=
  ∏ j ∈ range n, (1-X^(j+1))

theorem qc (n : ℕ) : constantCoeff (Q F n) = 1 := by
  simp [Q,map_prod]

theorem qi (n : ℕ) : Q F n * (Q F n)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [qc]; exact one_ne_zero)

theorem denominator : Denom (X : PowerSeries F) (fun j => (Q F j)⁻¹) := by
  constructor
  · simp [Q]
  intro k
  have hn : Q F k ≠ 0 := by
    intro e
    have g := qc (F:=F) k
    rw [e,map_zero] at g
    exact zero_ne_one g
  apply mul_left_cancel₀ hn
  have hh : Q F (k+1) = Q F k * (1-X^(k+1)) := prod_range_succ _ _
  change Q F k * ((1-X^(k+1))*(Q F (k+1))⁻¹) = Q F k * (Q F k)⁻¹
  rw [←mul_assoc,←hh,qi,qi]

/-- Every truncation made at d gets every coefficient through d exactly right.
    Over the complex numbers the two products are complex conjugates. -/
theorem bala (i : F) (hi : i^2 = -1) (d m : ℕ) (hm : m ≤ d) :
    coeff m (∑ j ∈ range (d+2),
      (-(X:PowerSeries F))^(j*(j-1)/2) * (Q F j)⁻¹) =
    coeff m (∏ j ∈ range d, (1+C i*X^(j+1))) +
    coeff m (∏ j ∈ range d, (1-C i*X^(j+1))) := by
  have e : (C i : PowerSeries F)^2 = -1 := by rw [←map_pow,hi,map_neg,map_one]
  have h := (X_pow_dvd_iff.mp (finite denominator e d)) m (by omega)
  rw [map_sub,map_add,sub_eq_zero] at h
  simpa only [P,T,down,neg_mul,←sub_eq_add_neg] using h

#print axioms finite
#print axioms bala
end Formal
end EulerNeighbors
end
