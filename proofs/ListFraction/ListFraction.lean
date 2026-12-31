/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A090238. Peter Bala, 27 May 2017.
  The column definition is used, with factorials replaced by rising products.
  The preceding note WallFraction supplies the finite continuant identity.
-/
module
public import WallFraction
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
noncomputable section
open PowerSeries Finset
open WallFraction (left right alt frac residual)
namespace ListFraction
variable {R : Type*} [CommRing R] (z t : R)

def P (j n : ℕ) := ∏ i ∈ range n, (z+↑(j+i))
lemma front (j n : ℕ) : P z j (n+1) = (z+j)*P z (j+1) n := by
  simp only [P,prod_range_succ',Nat.add_zero,← Nat.add_assoc]
  simp only [show ∀ i, j+i+1=j+1+i by intros; omega]
  exact mul_comm _ _

lemma back (j n : ℕ) : P z j (n+1) = P z j n*(z+↑(j+n)) := prod_range_succ _ _

def G (j : ℕ) : PowerSeries R := mk fun n => ((j+n).choose j:R) * P z j n
def H (j : ℕ) : PowerSeries R := mk fun n => ((j+n).choose j:R) * P z (j+1) n

theorem factorial (n : ℕ) : coeff n (G (1:R) 0) = (n.factorial:R) := by
  simp only [G,coeff_mk,Nat.choose_zero_right,Nat.cast_one,one_mul]
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [back,ih,Nat.factorial_succ]
    push_cast
    ring

def a (j : ℕ) := z+j
def b (j : ℕ) := (j+1:R)
theorem entry : G z 0 = 1 + C z*X*H z 0 := by
  ext n
  cases n with
  | zero => simp [G,P]
  | succ n =>
    rw [G,H,map_add,coeff_mk,mul_assoc,coeff_C_mul,coeff_succ_X_mul,coeff_mk,coeff_one,front]
    simp

theorem even (j : ℕ) : G z (j+1) = H z j + C (a z (j+1))*X*H z (j+1) := by
  ext n
  cases n with
  | zero => simp [G,H,P]
  | succ n =>
    rw [G,H,H,map_add,coeff_mk,coeff_mk,mul_assoc,coeff_C_mul,coeff_succ_X_mul,coeff_mk,
      show j+1+(n+1) = j+(n+1)+1 by omega,Nat.choose_succ_succ',
      show j+1+n=j+(n+1) by omega,front,a]
    push_cast
    ring

theorem odd (j : ℕ) : H z j = G z j + C (b j)*X*G z (j+1) := by
  ext n
  cases n with
  | zero => simp [G,H,P]
  | succ n =>
    have h := Nat.choose_succ_right_eq (j+(n+1)) j
    rw [show j+(n+1)-j=n+1 by omega] at h
    have e := congrArg (Nat.cast : ℕ → R) h
    rw [H,G,G,map_add,coeff_mk,coeff_mk,mul_assoc,coeff_C_mul,coeff_succ_X_mul,coeff_mk,
      front z j,back,b,show j+1+n=j+(n+1) by omega]
    push_cast at e ⊢
    linear_combination -P z (j+1) n * e

def f : ℕ → PowerSeries R
  | 0 => 1
  | k+1 => alt (G z) (H z) k

def w := alt (a z) b

theorem ladder (k : ℕ) :
    f z (k+1) = f z k + C (w z k)*X*f z (k+2) := by
  cases k with
  | zero => simpa [f,w,alt,a] using entry z
  | succ k =>
    obtain ⟨j, hj⟩ : ∃ j, k = 2*j ∨ k = 2*j+1 := ⟨k/2, by omega⟩
    rcases hj with rfl | rfl
    · simp only [f,w,right,left,show 2*j+1+1=2*(j+1) by omega]
      exact odd z j
    · simp only [f,w,show 2*j+1+1=2*(j+1) by omega,right,left]
      rw [show 2*j+3 = 2*(j+1)+1 by omega,right]
      exact even z j

/-- T(n,k) with a rising product for each independent block. -/
def T (n k : ℕ) := coeff n ((G z 0 - 1)^k)
def u := C t * (G z 0 - 1)
def rows := invOfUnit (1-u z t) 1

lemma small : constantCoeff (u z t) = 0 := by simp [u,entry]
lemma cancels : (1-u z t)*rows z t = 1 := mul_invOfUnit _ _ (by simp [small])

theorem row (n : ℕ) : coeff n (rows z t) =
    ∑ k ∈ range (n+1), t^k * T z n k := by
  have e : rows z t - ∑ k ∈ range (n+1), u z t ^ k = u z t ^ (n+1)*rows z t := by
    linear_combination (∑ k ∈ range (n+1), u z t^k) * cancels z t -
      rows z t * mul_neg_geom_sum (u z t) (n+1)
  have d := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (small z t)) (n+1)
  have h := X_pow_dvd_iff.mp (dvd_mul_of_dvd_left d (rows z t)) n (by omega)
  rw [← e,map_sub,map_sum,sub_eq_zero] at h
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  rw [u,mul_pow,← map_pow,coeff_C_mul,T]

theorem ogf : (1+C t-C t*G z 0) * rows z t = 1 := by
  rw [show 1+C t-C t*G z 0 = 1-u z t by unfold u; ring]
  exact cancels z t
/-- Start at the second weight, so the tail has weights 1,z+1,2,z+2,... . -/
abbrev tail (h : ℕ) := frac (w z) h 1
def N (h : ℕ) := (tail z h).2 - C z * X * (tail z h).1
def D (h : ℕ) := (tail z h).2 - (1+C t) * C z * X * (tail z h).1

/-- Replacing the first tail denominator by itself minus t*z*X,
    then applying 1-t+t/(1-z*X/(...)), in polynomial coordinates. -/
theorem shape (h : ℕ) :
    let y := (tail z h).2 - C t * C z * X * (tail z h).1
    D z t h = y - C z*X*(tail z h).1 ∧
    N z h = (1-C t)*D z t h + C t*y := by
  dsimp only [N,D]
  constructor <;> ring

theorem error (h : ℕ) :
    D z t h*rows z t - N z h =
    X^(h+2)*C (t*z*(∏ i ∈ range (h+1), w z (1+i)))*f z (1+h+2)*rows z t := by
  have e : (tail z h).2 * H z 0 - (tail z h).1 * G z 0 =
      X^(h+1)*C (∏ i ∈ range (h+1), w z (1+i))*f z (1+h+2) :=
    residual (w z) (f z) (ladder z) h 1
  have c : D z t h - N z h*(1+C t-C t*G z 0) =
      X^(h+2)*C (t*z*(∏ i ∈ range (h+1), w z (1+i)))*f z (1+h+2) := by
    rw [N,D,map_mul,map_mul,pow_succ X (h+1)]
    linear_combination C t*(tail z h).2 * entry z + C t*C z*X * e
  linear_combination rows z t*c + N z h * ogf z t

theorem fraction (h : ℕ) :
    IsUnit (D z t h) ∧ X^(h+2) ∣ D z t h * rows z t - N z h := by
  constructor
  · simp [D,tail,PowerSeries.isUnit_iff_constantCoeff,WallFraction.norm]
  rw [error]
  simp only [mul_assoc]
  exact dvd_mul_right _ _

theorem weights (j : ℕ) : w z (2*j) = z+j ∧ w z (2*j+1) = (j+1:R) := by
  simp only [w,left,right,a,b,and_self]

#print axioms factorial
#print axioms row
#print axioms ogf
#print axioms weights
#print axioms shape
#print axioms error
#print axioms fraction

end ListFraction
end
