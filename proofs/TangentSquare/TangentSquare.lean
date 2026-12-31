/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A024283, Peter Bala's continued fraction, 16 November 2020.
  The normalized powers of the formal tangent differentiate tridiagonally.
  Two derivatives and a regrouping give all the proposed weights.
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section
noncomputable section
namespace TangentSquare
open PowerSeries
abbrev R := PowerSeries ℚ

lemma fact (n : ℕ) : ((n+1).factorial:ℚ) = ((n:ℚ)+1)*n.factorial := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

lemma fp (n : ℕ) : (n.factorial:ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'

lemma pos (n : ℕ) : (n:ℚ)+1 ≠ 0 := by
  rw [← Nat.cast_add_one]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)

theorem sin_d : derivative (sin ℚ) = cos ℚ := by
  ext n
  rw [coeff_derivative,sin,cos,coeff_mk,coeff_mk]
  simp only [Nat.even_iff,Algebra.algebraMap_self_apply,fact]
  by_cases h : n%2=0
  · rw [ite_eq_left h,ite_eq_right (by omega),show (n+1)/2=n/2 by omega]
    field_simp [fp,pos]
  · rw [ite_eq_right h,ite_eq_left (by omega),zero_mul]

theorem cos_d : derivative (cos ℚ) = -sin ℚ := by
  ext n
  rw [coeff_derivative,map_neg,sin,cos,coeff_mk,coeff_mk]
  simp only [Nat.even_iff,Algebra.algebraMap_self_apply,fact]
  by_cases h : n%2=0
  · rw [ite_eq_left h,ite_eq_right (by omega),zero_mul,neg_zero]
  · rw [ite_eq_right h,ite_eq_left (by omega),show (n+1)/2=n/2+1 by omega,pow_succ]
    field_simp [fp,pos]

def T : R := sin ℚ * (cos ℚ)⁻¹

lemma cos_zero : constantCoeff (cos ℚ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff,cos,coeff_mk]
  simp

lemma T_zero : constantCoeff T = 0 := by
  rw [T,map_mul,← coeff_zero_eq_constantCoeff,sin,coeff_mk]
  simp

lemma T_mul : T * cos ℚ = sin ℚ := by
  rw [T,mul_assoc,mul_comm (cos ℚ)⁻¹,PowerSeries.mul_inv_cancel _ (by rw [cos_zero]; simp),mul_one]

lemma product (p q : R) : derivative (p*q) = derivative p*q + p*derivative q := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem tangent : derivative T = 1+T^2 := by
  have u : IsUnit (cos ℚ) := by simp [isUnit_iff_constantCoeff,cos_zero]
  have h := congrArg derivative T_mul
  rw [product,sin_d,cos_d,← T_mul] at h
  apply u.mul_right_cancel
  linear_combination h

def v (m : ℕ) : ℚ := (m+1:ℚ)*(m+2)
def B (m : ℕ) : R := C (1/(m.factorial:ℚ))*T^m

lemma scale (a : ℚ) (p : R) : derivative (C a * p) = C a * derivative p := by
  rw [product,derivative_C,zero_mul,zero_add]

theorem ladder (m : ℕ) : derivative (B (m+1)) = B m + C (v m)*B (m+2) := by
  have lo : 1/((m+1).factorial:ℚ)*((m:ℚ)+1) = 1/m.factorial := by
    rw [fact]; field_simp [pos,fp]
  have hi : v m*(1/((m+2).factorial:ℚ)) = 1/m.factorial := by
    rw [v,fact (m+1),fact,Nat.cast_add_one,show (m:ℚ)+1+1=m+2 by ring]
    have h : (m:ℚ)+2 ≠ 0 := by
      simpa only [Nat.cast_add_one,show (m:ℚ)+1+1=m+2 by ring] using pos (m+1)
    field_simp [h,pos,fp]
  rw [B,B,B,scale,derivative_pow,tangent,Nat.add_sub_cancel,
    show ((↑(m+1:ℕ):R)) = C ((m:ℚ)+1) by simp]
  calc
    _ = C (1/((m+1).factorial:ℚ)*((m:ℚ)+1)) * (T^m+T^(m+2)) := by
      rw [map_mul,pow_add T m 2]; ring
    _ = _ := by rw [lo,← mul_assoc (C (v m)),← map_mul,hi,mul_add]

def a (j : ℕ) : ℚ := (2*(j:ℚ)+1)^2
def b (j : ℕ) : ℚ := 4*j*(j+1:ℚ)

theorem second (j : ℕ) :
    derivative (derivative (B (2*(j+1)))) =
    B (2*j) + C (b j + a (j+1) - 1)*B (2*(j+1)) +
    C (a (j+1)*b (j+1))*B (2*(j+2)) := by
  have lo : v (2*j) + v (2*j+1) = b j + a (j+1) - 1 := by
    simp [v,b,a]; ring
  have hi : v (2*j+1) * v (2*j+2) = a (j+1)*b (j+1) := by
    simp [v,b,a]; ring
  rw [show 2*(j+1) = 2*j+1+1 by omega,show 2*(j+2) = 2*j+2+2 by omega,
    ladder (2*j+1),map_add,ladder (2*j),scale,ladder (2*j+2),
    ← lo,← hi,map_add,map_mul]
  ring

/-- Change the even exponential coefficients to ordinary coefficients. -/
def M (f : R) : R := mk fun n => ((2*n).factorial:ℚ)*coeff (2*n) f

lemma m_add (f g : R) : M (f+g) = M f + M g := by
  ext n
  simp [M,mul_add]

lemma m_scale (s : ℚ) (f : R) : M (C s*f) = C s*M f := by
  ext n
  simp [M,coeff_C_mul]
  ring

lemma shift (f : R) (h : constantCoeff f = 0) :
    M f = X*M (derivative (derivative f)) := by
  ext n
  cases n with
  | zero => simp [M,h]
  | succ n =>
    rw [M,M,coeff_mk,coeff_succ_X_mul,coeff_mk,coeff_derivative,coeff_derivative,
      show 2*(n+1)=2*n+1+1 by omega,fact,fact]
    ring

def S (j : ℕ) := M (B (2*j))
def U (j : ℕ) := S j + C (b j)*S (j+1)

theorem head : U 0 = 1 := by
  have e : M 1 = 1 := by
    ext n
    cases n <;> simp [M,coeff_one]
  simp [U,b,S,B,e]

theorem link (j : ℕ) : (1+X)*S (j+1) = X*U j + C (a (j+1))*X*U (j+1) := by
  have hv : constantCoeff (B (2*(j+1))) = 0 := by
    rw [B,map_mul,map_pow,T_zero,zero_pow (by omega),mul_zero]
  have e := shift _ hv
  rw [second,m_add,m_add,m_scale,m_scale,map_sub,map_add,map_one,map_mul] at e
  unfold U S
  linear_combination e

lemma low (j : ℕ) : X^j ∣ S j := by
  have e : X ∣ T := X_dvd_iff.mpr T_zero
  have E : X^(2*j) ∣ B (2*j) := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd e _) _
  apply X_pow_dvd_iff.mpr
  intro m hm
  rw [S,M,coeff_mk,X_pow_dvd_iff.mp E _ (by omega),mul_zero]

lemma lowU (j : ℕ) : X^j ∣ U j :=
  dvd_add (low _) (dvd_mul_of_dvd_right
    ((pow_dvd_pow X (Nat.le_succ j)).trans (low (j+1))) _)

theorem leading (j : ℕ) : coeff j (S j) = 1 ∧ coeff j (U j) = 1 := by
  have e : coeff j (S j) = 1 := by
    induction j with
    | zero => simpa [U,b] using congrArg (coeff 0) head
    | succ j ih =>
      have h := congrArg (coeff (j+1)) (link j)
      have hu : coeff j (U j) = 1 := by
        rw [U,map_add,coeff_C_mul,ih,X_pow_dvd_iff.mp (low (j+1)) j (by omega)]
        ring
      rw [add_mul,one_mul,map_add,coeff_succ_X_mul,map_add,coeff_succ_X_mul,
        mul_assoc,coeff_C_mul,coeff_succ_X_mul,hu,
        X_pow_dvd_iff.mp (low (j+1)) j (by omega),
        X_pow_dvd_iff.mp (lowU (j+1)) j (by omega)] at h
      simpa using h
  exact ⟨e,by rw [U,map_add,coeff_C_mul,e,X_pow_dvd_iff.mp (low (j+1)) j (by omega)];ring⟩

/-- The flag permits a final denominator 1+X in place of a zero tail. -/
def frac (extra : Bool) : ℕ → ℕ → R × R
  | 0,_ => if extra then (X,1+X) else (0,1)
  | r+1,j =>
    let v := frac extra r (j+1)
    let u := v.2-C (b (j+1))*v.1
    (X*u,(1+X)*u-C (a (j+1))*X*v.2)

lemma regular (extra : Bool) (r j : ℕ) :
    constantCoeff (frac extra r j).1 = 0 ∧ constantCoeff (frac extra r j).2 = 1 := by
  induction r generalizing j with
  | zero => cases extra <;> simp [frac]
  | succ r ih =>
    obtain ⟨e,f⟩ := ih (j+1)
    rw [frac]
    simp [e,f]

def err (extra : Bool) (r j : ℕ) :=
  (frac extra r j).2*S (j+1) - (frac extra r j).1*U j

theorem reduce (extra : Bool) (r j : ℕ) :
    err extra (r+1) j = C (a (j+1)*b (j+1))*X*err extra r (j+1) := by
  rw [err,err,frac,map_mul]
  dsimp only
  let d := (frac extra r (j+1)).2
  let p := (frac extra r (j+1)).1
  have h := link j
  simp only [U] at h ⊢
  linear_combination (d-C (b (j+1))*p)*h

def length (extra : Bool) (r : ℕ) := 2*r+extra.toNat

def errorCoeff (extra : Bool) : ℕ → ℕ → ℚ
  | 0,j => if extra then a (j+1) else 1
  | r+1,j => a (j+1)*b (j+1)*errorCoeff extra r (j+1)

theorem error (extra : Bool) (r j : ℕ) :
    X^(j+length extra r+1) ∣ err extra r j ∧
    coeff (j+length extra r+1) (err extra r j) = errorCoeff extra r j := by
  induction r generalizing j with
  | zero =>
    cases extra with
    | false =>
      simpa [err,frac,length,errorCoeff] using And.intro (low (j+1)) (leading (j+1)).1
    | true =>
      have e : err true 0 j = C (a (j+1))*(X*U (j+1)) := by
        simp [err,frac,link,mul_assoc]
      rw [e]
      change X^(j+1+1) ∣ _ ∧ coeff (j+1+1) _ = a (j+1)
      rw [pow_succ',coeff_C_mul,coeff_succ_X_mul,(leading _).2,mul_one]
      exact ⟨dvd_mul_of_dvd_right (mul_dvd_mul_left _ (lowU _)) _,rfl⟩
  | succ r ih =>
    obtain ⟨hd,hc⟩ := ih (j+1)
    have hl : j+length extra (r+1)+1 = (j+1+length extra r+1)+1 := by
      unfold length; omega
    rw [hl,reduce,mul_assoc,pow_succ',coeff_C_mul,coeff_succ_X_mul,hc,errorCoeff]
    exact ⟨dvd_mul_of_dvd_right (mul_dvd_mul_left _ hd) _,rfl⟩


def series : R := M (C (1/2:ℚ)*T^2)

theorem series_coeff (n : ℕ) :
    coeff n series = ((2*n).factorial:ℚ) * coeff (2*n) (T^2) / 2 := by
  rw [series,M,coeff_mk,coeff_C_mul]
  ring

theorem start : S 1 = series := by
  rw [S,B,series]
  norm_num [Nat.factorial]

theorem error_ne (extra : Bool) (r j : ℕ) : errorCoeff extra r j ≠ 0 := by
  have ha (k : ℕ) : a (k+1) ≠ 0 := by unfold a; positivity
  have hb (k : ℕ) : b (k+1) ≠ 0 := by unfold b; positivity
  induction r generalizing j with
  | zero => rw [errorCoeff]; split
            · exact ha _
            · exact one_ne_zero
  | succ r ih => rw [errorCoeff]; exact mul_ne_zero (mul_ne_zero (ha _) (hb _)) (ih _)

theorem A024283 (extra : Bool) (r : ℕ) :
    let p := (frac extra r 0).1
    let q := (frac extra r 0).2
    let m := length extra r + 1
    IsUnit q ∧ X^m ∣ q*series-p ∧ coeff m (q*series-p) = errorCoeff extra r 0 ∧
      errorCoeff extra r 0 ≠ 0 := by
  have h := error extra r 0
  simp only [err,zero_add,head,start,mul_one] at h
  exact ⟨isUnit_iff_constantCoeff.mpr (by rw [(regular extra r 0).2];exact isUnit_one),
    h.1,h.2,error_ne _ _ _⟩

#print axioms tangent
#print axioms second
#print axioms link
#print axioms series_coeff
#print axioms error
#print axioms A024283
end TangentSquare
end
