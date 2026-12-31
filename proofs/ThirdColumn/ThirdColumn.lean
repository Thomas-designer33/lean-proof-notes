/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Peter Bala, OEIS A333561.
  Adjacent truncated negative-binomial sums leave just a boundary.
  We use the positive staircase companion for A062747.
  https://oeis.org/A333561
-/
module
public import PositiveStairs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.PowerSeries.Exp

@[expose] public section
noncomputable section
namespace ThirdColumn
open Finset
open Staircase (R fac fp fs)

def b (n j : ℕ) : ℚ := ((n+j-1).choose j:ℚ)*2^j
def part (n m : ℕ) : ℚ := ∑ j ∈ range (m+1), b n j
def a (n : ℕ) := part n (2*n)

theorem adjacent (n j : ℕ) : b (n+1) (j+1) = b n (j+1) + 2*b (n+1) j := by
  unfold b
  rw [show n+1+(j+1)-1=n+j+1 by omega,show n+(j+1)-1=n+j by omega,
      show n+1+j-1=n+j by omega,Nat.choose_succ_succ',pow_succ]
  push_cast
  ring

theorem boundary (n m : ℕ) : part (n+1) m + part n m = 2*b (n+1) m := by
  induction m with
  | zero => simp [part,b]; norm_num
  | succ m ih =>
    unfold part at *
    rw [sum_range_succ,sum_range_succ (f:=b n)]
    linarith only [ih,adjacent n m]

theorem edge (n j : ℕ) :
    ((j:ℚ)+1)*b (n+1) (j+1)=2*(n+j+1:ℚ)*b (n+1) j := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (n+j) j)
  push_cast at h
  unfold b
  rw [show n+1+(j+1)-1=n+j+1 by omega,show n+1+j-1=n+j by omega,pow_succ]
  linear_combination -(2*2^j)*h

def q (n : ℕ) := 4^n * R 1 n
def p (n : ℚ) := 7*n^2+8*n+2

theorem top (n : ℕ) : b (n+1) (2*n)=(2*n+1:ℚ)*q n := by
  unfold b q
  rw [show n+1+2*n-1=3*n by omega,
    show 2*n=3*n-n by omega,Nat.choose_symm (by omega : n ≤ 3*n),
    show 3*n-n=2*n by omega,pow_mul,show (2:ℚ)^2=4 by norm_num,Staircase.choose]
  field_simp

theorem end_terms (n : ℕ) :
    a (n+1)+a n = 2*b (n+1) (2*n) + b (n+1) (2*n+1) + b (n+1) (2*n+2) := by
  have h := boundary n (2*n)
  unfold a part at *
  rw [show 2*(n+1)=2*n+2 by omega,sum_range_succ,sum_range_succ (f:=b (n+1)) (n:=2*n+1)]
  linarith

theorem main_step (n : ℕ) :
    ((n:ℚ)+1)*(a (n+1)+a n) = 4*p n*q n := by
  have h := edge n (2*n)
  have e := edge n (2*n+1)
  push_cast at h e
  rw [top] at h
  have g : b (n+1) (2*n+1)=2*(3*n+1:ℚ)*q n := by
    apply mul_left_cancel₀ (show (2*n+1:ℚ) ≠ 0 by positivity)
    linarith only [h]
  rw [end_terms,top,g]
  rw [g] at e
  unfold p
  linarith only [e]

theorem qstep (n : ℕ) :
    ((n:ℚ)+1)*(2*n+3)*q (n+1) = 6*(3*n+1)*(3*n+2)*q n := by
  unfold q
  rw [pow_succ]
  linear_combination (2*4^n)*Staircase.ratio n

theorem shorter (n : ℕ) :
    let m : ℚ := n+2
    m*(2*m-1)*p (m-2)*(a (n+2)+a (n+1)) =
      6*(3*m-5)*(3*m-4)*p (m-1)*(a (n+1)+a n) := by
  have h := main_step (n+1)
  have e := main_step n
  push_cast at h
  dsimp
  have g := qstep n
  unfold p at h e ⊢
  apply mul_left_cancel₀ (show (n:ℚ)+1 ≠ 0 by positivity)
  linear_combination
    ((n+1:ℚ)*(2*n+3)*(7*(n:ℚ)^2+8*n+2))*h -
    (6*(3*n+1:ℚ)*(3*n+2)*(7*((n:ℚ)+1)^2+8*(n+1)+2))*e +
    (4*(7*(n:ℚ)^2+8*n+2)*(7*((n:ℚ)+1)^2+8*(n+1)+2))*g

theorem bala (n : ℕ) :
    let m : ℚ := n+3
    m*(m-1)*(2*m-1)*(3098*m-6455)*a (n+3) =
    (m-1)*(172988*m^3-585840*m^2+550321*m-169824)*a (n+2) -
    12*(11825*m^4-168518*m^3+627675*m^2-853766*m+350744)*a (n+1) -
    36*(m-3)*(3*m-7)*(3*m-8)*(991*m-724)*a n := by
  have h := shorter (n+1)
  have e := shorter n
  dsimp [p] at h e ⊢
  push_cast at h
  apply mul_left_cancel₀ (show (7*((n:ℚ)+1)^2+8*(n+1)+2) ≠ 0 by positivity)
  linear_combination
    (((n:ℚ)+2)*(3098*(n+3)-6455))*h -
    (6*(n:ℚ)*(991*(n+3)-724))*e

open PowerSeries
abbrev S := PowerSeries ℚ
def U (k : ℕ) : S := PowerSeries.mk fun n => 4^n * R k n
def B := U 1
def A : S := PowerSeries.mk a
def G : S := PowerSeries.mk Staircase.a
def L : S := PowerSeries.mk fun n => if n=0 then 0 else a n / n

@[simp] theorem ucoeff (n k : ℕ) : coeff n (U k) = 4^n * R k n := coeff_mk _ _
@[simp] theorem bc (n : ℕ) : coeff n B = q n := ucoeff n 1

theorem u0 : U 0 = 1 := by
  ext n
  cases n <;> simp [R]

theorem up (k : ℕ) : U (k+1) = U k + X*(4*U (k+3)) := by
  ext n
  cases n with
  | zero => simp only [map_add,coeff_zero_X_mul,ucoeff,R,pow_zero,one_mul,add_zero]
  | succ n =>
    rw [ucoeff,map_add,ucoeff,coeff_succ_X_mul,coeff_ofNat_mul,ucoeff,
      pow_succ,Staircase.branch]
    ring

theorem vanish (D : ℕ → S) (init : D 0 = 0)
    (rule : ∀ k, D (k+1) = D k + X*(4*D (k+3))) (n k : ℕ) :
    coeff n (D k) = 0 := by
  induction n generalizing k with
  | zero =>
    induction k with
    | zero => rw [init,map_zero]
    | succ k ih => rw [rule,map_add,coeff_zero_X_mul,ih,add_zero]
  | succ n hn =>
    induction k with
    | zero => rw [init,map_zero]
    | succ k ih => rw [rule,map_add,coeff_succ_X_mul,coeff_ofNat_mul,hn,ih]; ring

theorem powers (k : ℕ) : U (k+1) = B * U k := by
  let D (i : ℕ) := U (i+1) - B * U i
  have init : D 0 = 0 := by simp [D,B,u0]
  have step (i : ℕ) : D (i+1) = D i + X*(4*D (i+3)) := by
    unfold D
    linear_combination up (i+1) - B*up i
  apply sub_eq_zero.mp
  ext n
  rw [map_zero]
  exact vanish D init step n k

theorem cubic : B = 1 + 4*X*B^3 := by
  have h := up 0
  rw [u0,powers 2,powers 1] at h
  change B = 1 + X*(4*(B*(B*B))) at h
  linear_combination h

theorem ratio_two (n : ℕ) :
    ((n:ℚ)+1)*R 2 n = (3*n+1:ℚ)*R 1 n := by
  rw [Staircase.ternary]
  cases n with
  | zero => simp [fac,R]
  | succ n =>
    rw [R,show 3*n+2+2=3*(n+1)+1 by omega,show 2*n+2+2=2*(n+1)+1+1 by omega,
      fs (3*(n+1)),fs (2*(n+1)+1)]
    push_cast
    have := fp (n+1)
    have := fp (2*(n+1)+1)
    field_simp
    ring

theorem second (n : ℕ) :
    ((n:ℚ)+1)*coeff n (B^2)=(3*n+1:ℚ)*q n := by
  have h : B^2=U 2 := (pow_two B).trans (powers 1).symm
  rw [h,ucoeff,q]
  linear_combination (4^n)*ratio_two n

theorem shift_d (n : ℕ) : coeff n (X * d⁄dX B) = n*q n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_derivative,bc,Nat.cast_succ,mul_comm]

theorem sum_id : A+X*A=1+X*(2*(14*(X*d⁄dX B)+5*B-B^2)) := by
  ext n
  cases n with
  | zero => simp [A,a,part,b]
  | succ n =>
    simp only [map_add,map_sub,coeff_succ_X_mul,coeff_ofNat_mul,shift_d,bc,
      coeff_one, Nat.succ_ne_zero,ite_false,A,coeff_mk]
    have h := main_step n
    unfold p at h
    apply mul_left_cancel₀ (show (n:ℚ)+1 ≠ 0 by positivity)
    linear_combination h + 2*second n

theorem stair_id : G+X*G=2*B-1 := by
  ext n
  cases n with
  | zero =>
    simp only [map_add,coeff_zero_X_mul,map_sub,coeff_one,coeff_ofNat_mul,bc,q,G,coeff_mk,R,
      Staircase.start.1]
    norm_num
  | succ n =>
    simp only [map_add,map_sub,coeff_succ_X_mul,coeff_ofNat_mul,bc,
      coeff_one,Nat.succ_ne_zero,ite_false,G,coeff_mk,q]
    linarith only [Staircase.consecutive n]

theorem nz {f : S} (h : constantCoeff f ≠ 0) : f ≠ 0 :=
  fun e => h (by rw [e,map_zero])

theorem bc0 : constantCoeff B = 1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,bc,q]
  simp [R]

theorem derivB : (3-2*B)*d⁄dX B = 4*B^4 := by
  have h := congrArg (d⁄dX : Derivation ℚ S S) cubic
  simp only [map_add,PowerSeries.derivative_one,Derivation.leibniz,smul_eq_mul,
    PowerSeries.derivative_X,PowerSeries.derivative_pow] at h
  have four : d⁄dX (4:S) = 0 := by
    rw [show (4:S)=1+1+1+1 by ring]
    simp
  norm_num [four] at h
  linear_combination B*h - (3*d⁄dX B)*cubic

theorem eliminate :
    (14*(X*d⁄dX B)+5*B-B^2)*(2*B-1) = (1+X)*d⁄dX B := by
  apply mul_left_cancel₀ (nz (f:=3-2*B) (by rw [map_sub,map_mul,bc0,map_ofNat,map_ofNat]; norm_num))
  linear_combination ((28*B-15)*X-1)*derivB - ((28*B-15)*B)*cubic

/-- Cleared denominators of the first generating function conjecture. -/
theorem generating :
    ((1+X)*A-1)*(2*B-1)=(1+X)*(2*X*d⁄dX B) := by
  rw [add_mul,one_mul,sum_id,add_sub_cancel_left]
  linear_combination (2*X)*eliminate


theorem log_input : X*d⁄dX L = A - 1 := by
  ext n
  cases n with
  | zero => simp [A,a,part,b]
  | succ n =>
    simp only [coeff_succ_X_mul,coeff_derivative,map_sub,coeff_one,Nat.succ_ne_zero,
      ite_false,L,A,coeff_mk,Nat.cast_succ,sub_zero]
    exact div_mul_cancel₀ _ (by positivity)

theorem log_output : d⁄dX G = G*d⁄dX L := by
  have nzx : (1+(X:S)) ≠ 0 := nz (by simp)
  have e : ((1+X)*A-1)*G = 2*X*d⁄dX B := by
    apply mul_left_cancel₀ nzx
    linear_combination generating + ((1+X)*A-1)*stair_id
  have g := congrArg (d⁄dX : Derivation ℚ S S) stair_id
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_X,
    PowerSeries.derivative_one] at g
  have two : d⁄dX (2:S) = 0 := by rw [←one_add_one_eq_two,map_add]; simp
  norm_num [two] at g
  have h : (A-1)*G = X*d⁄dX G := by
    apply mul_left_cancel₀ nzx
    linear_combination e - X*g
  rw [←log_input] at h
  apply mul_left_cancel₀ (show (X:S) ≠ 0 from PowerSeries.X_ne_zero)
  rw [←h]
  ring

theorem lc : constantCoeff L = 0 := by
  rw [←coeff_zero_eq_constantCoeff_apply]
  simp [L]

def E (f : S) : S := (PowerSeries.exp ℚ).subst f

theorem ec {f : S} (h : constantCoeff f=0) : constantCoeff (E f) = 1 := by
  have t := constantCoeff_subst_of_constantCoeff_zero
    (a:=f) h (PowerSeries.exp ℚ)
  simp at t
  exact t

theorem ed {f : S} (h : constantCoeff f=0) : d⁄dX (E f) = E f * d⁄dX f := by
  unfold E
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' h),derivative_exp]

theorem inverse_solution {Z : S} (h : constantCoeff Z = 1)
    (d : d⁄dX Z = Z * d⁄dX L) : Z * E (-L) = 1 := by
  have hn : constantCoeff (-L) = 0 := by simp [lc]
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz,ed hn,d,map_neg,PowerSeries.derivative_one]
    simp only [smul_eq_mul]
    ring
  · rw [map_mul,h,ec hn,map_one,one_mul]

/-- The exponential of the weighted series is the *unsigned* staircase series. -/
theorem exponential : E L = G := by
  have h : constantCoeff G = 1 := by
    rw [←coeff_zero_eq_constantCoeff_apply]
    exact (coeff_mk 0 Staircase.a).trans Staircase.start.1
  have hn : constantCoeff (-L) = 0 := by simp [lc]
  apply mul_right_cancel₀ (nz (f:=E (-L)) (by rw [ec hn]; exact one_ne_zero))
  exact (inverse_solution (ec lc) (ed lc)).trans (inverse_solution h log_output).symm

#print axioms main_step
#print axioms shorter
#print axioms bala
#print axioms generating
#print axioms exponential
end ThirdColumn
end
