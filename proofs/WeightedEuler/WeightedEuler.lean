/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Peter Bala's generating function in Ilya Gutkovskiy's A320591.
  A homogeneous, weighted form of Euler's product.
  https://oeis.org/A320591
-/
module
public import EulerNeighbors

@[expose] public section
noncomputable section
namespace WeightedEuler
open Finset PowerSeries
open EulerNeighbors (tri down Denom t P E)
variable {K : Type*} [CommRing K]
variable (q b z : K) (D : ℕ → K)

def scale (n : ℕ) := b^tri n * D n
def term (x b z : K) (D : ℕ → K) (n : ℕ) := (z*b)^n*x^down n*D n

theorem norm (h : Denom q (scale b D)) (n : ℕ) :
    term (q*b) b z D (n+1) =
    z^(n+1)*(t q (scale b D) n + t q (scale b D) (n+1)) := by
  rw [←EulerNeighbors.split h,term,EulerNeighbors.down_next,scale,tri,pow_add b]
  simp only [mul_pow]
  ring

theorem total (h : Denom q (scale b D)) (d : ℕ) :
    (∑ n ∈ range (d+2),term (q*b) b z D n) =
    (1+z)*E q (scale b D) d z + z^(d+1)*t q (scale b D) (d+1) := by
  induction d with
  | zero =>
    rw [sum_range_succ,norm q b z D h 0,sum_range_one]
    have f : D 0=1 := by simpa [scale,tri] using h.first
    simp [E,t,term,down,scale,tri,f]
    ring
  | succ d ih =>
    rw [show d+1+2=d+2+1 by omega,sum_range_succ,ih,norm q b z D h (d+1)]
    unfold E
    rw [sum_range_succ (n:=d+1)]
    ring

theorem weighted (h : Denom q (scale b D)) (d : ℕ) :
    q^(d+1) ∣ (∑ n ∈ range (d+2),term (q*b) b z D n) - (1+z)*P q z d := by
  have r : q^(d+1) ∣ z^(d+1)*t q (scale b D) (d+1) := by
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow
    rw [tri]
    omega
  rw [total q b z D h,add_sub_right_comm,←mul_sub]
  exact dvd_add (dvd_mul_of_dvd_right (EulerNeighbors.euler h d z) _) r

section Formal
variable {L : Type*} [Field L]
def Q (x b : PowerSeries L) (n : ℕ) :=
  ∏ j ∈ range n, (b^(j+1)-x^(j+1))

variable (x y r : PowerSeries L)
variable (hx : constantCoeff x = 0) (hy : constantCoeff y = 1)
include hx hy in
theorem inverse (n : ℕ) : Q x y n * (Q x y n)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [Q,map_prod,hx,hy]

include hx hy in
theorem denominators (e : r*y=x) :
    Denom r (scale y fun j => (Q x y j)⁻¹) := by
  have h (j : ℕ) := inverse x y hx hy j
  constructor
  · simp [scale,Q,tri]
  intro k
  have eq : (1-r^(k+1))*y^(k+1)=y^(k+1)-x^(k+1) := by
    rw [sub_mul,one_mul,←mul_pow,e]
  have eq' : Q x y (k+1) = Q x y k * (y^(k+1)-x^(k+1)) :=
    prod_range_succ _ _
  have nz : Q x y k ≠ 0 := by
    intro z
    have e' := h k
    rw [z,zero_mul] at e'
    exact zero_ne_one e'
  apply mul_left_cancel₀ nz
  simp only [scale]
  rw [tri,pow_add y]
  have h' : Q x y k * ((1-r^(k+1))*y^(k+1)) * (Q x y (k+1))⁻¹ = 1 := by
    rw [eq,←eq',h]
  linear_combination y^tri k*h' - y^tri k*h k

include hx hy in
/-- At z=1 and y=1+X this is exactly twice the conjectured series. -/
theorem transform (z : PowerSeries L) (d : ℕ) :
    x^(d+1) ∣ (∑ n ∈ range (d+2),
      (z*y)^n*x^(n*(n-1)/2)*(Q x y n)⁻¹) -
      (1+z)*∏ j ∈ range d, (1+z*(x*y⁻¹)^(j+1)) := by
  have e : x*y⁻¹*y=x := by rw [mul_assoc,PowerSeries.inv_mul_cancel y (by rw [hy]; simp),mul_one]
  have t := weighted (x*y⁻¹) y z _ (denominators x y _ hx hy e) d
  rw [e] at t
  rw [mul_pow] at t
  exact dvd_trans (dvd_mul_right _ _) t

theorem bala (L : Type*) [Field L] (d m : ℕ) (hm : m ≤ d) :
    coeff m (∑ n ∈ range (d+2),
      (1+X:PowerSeries L)^n * X^(n*(n-1)/2) * (Q X (1+X) n)⁻¹) =
    2 * coeff m (∏ j ∈ range d, (1 + (X*(1+X:PowerSeries L)⁻¹)^(j+1))) := by
  have h := transform (X:PowerSeries L) (1+X) (by simp) (by simp) 1 d
  simp only [one_mul,one_add_one_eq_two] at h
  have e := X_pow_dvd_iff.mp h m (by omega)
  rwa [map_sub,sub_eq_zero,coeff_ofNat_mul] at e

#print axioms transform
#print axioms bala
end Formal
end WeightedEuler
end
