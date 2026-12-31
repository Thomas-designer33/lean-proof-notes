/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Two empirical series of Colin Barker, A270741 and A270708.
  The four-step shift is affine in one odd-index recurrence.
-/
module
public import HalfResidues
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace ResidueSeries
open HalfResidues PowerSeries
abbrev S := PowerSeries ℤ
variable {t c m : ℕ}

def tail (t n : ℕ) : S := mk fun j => (value t (n+j) : ℤ)
def T (t m : ℕ) := tail t (2*m)
def GF (t : ℕ) : S := X^2*T t 1
def V (t m : ℕ) : S := C (U t m : ℤ)
def K (t : ℕ) : S := C ((t : ℤ)^2+2)
def D (t : ℕ) : S := 1-K t*X^4+X^8
def B (c : ℕ) : S := X^3-X-C (c : ℤ)*(1+X)

theorem shift (t n : ℕ) : tail t n = C (value t n : ℤ)+X*tail t (n+1) := by
  ext j
  cases j with
  | zero => simp [tail]
  | succ j =>
    simp only [map_add,coeff_C,ite_eq_right (Nat.succ_ne_zero _),zero_add,
      coeff_succ_X_mul,tail,coeff_mk,show n+(j+1)=n+1+j by omega]

theorem two (t m : ℕ) :
    T t m = C (value t (2*m) : ℤ)+X*C (value t (2*m+1) : ℤ)+X^2*T t (m+1) := by
  unfold T
  rw [shift,shift t (2*m+1),show 2*(m+1)=2*m+1+1 by omega]
  ring

theorem head (h : c*t=2) : GF t = X^5*C ((1%t : ℕ) : ℤ)+X^6*T t 3 := by
  have a : T t 1 = X^2*T t 2 := by
    rw [two t 1]
    simp [value,U,Nat.mod_one]
  obtain ⟨b,d⟩ := evenBase (m:=2) h (by omega)
  have e : U t 2 = t := by rw [U,U,U];simp
  rw [GF,a,two t 2,b,d,e,Nat.cast_zero,map_zero]
  ring

theorem stride (h : c*t=2) (odd : m%2=1) (big : c+1 ≤ U t m) :
    T t m = (1+X)*V t m + B c + X^4*T t (m+2) := by
  have p : 1 ≤ t := by by_contra! z; rw [show t=0 by omega,mul_zero] at h;omega
  have cp : 0<c := by by_contra! z;rw [show c=0 by omega,zero_mul] at h;omega
  obtain ⟨a,b⟩ := oddBase h odd big
  obtain ⟨u,v⟩ := evenBase (m:=m+1) h (by omega)
  have j := monotone p (show m≤m+1 by omega)
  rw [two t m,two t (m+1),a,b,u,v,Nat.mod_eq_of_lt (by omega : 1<U t (m+1)),
    Nat.cast_sub (by omega : c ≤ U t m),Nat.cast_sub big,Nat.cast_add,Nat.cast_one,
    Nat.cast_zero,map_zero,map_one,map_sub,map_sub,map_add,map_one,V,B]
  ring

theorem recV (t m : ℕ) : V t (m+4)+V t m = K t*V t (m+2) := by
  have h : (U t (m+4) : ℤ)+U t m=((t:ℤ)^2+2)*U t (m+2) := by
    rw [U.eq_3 t (m+2),U.eq_3 t (m+1),U.eq_3 t m]
    push_cast
    ring
  rw [V,V,K,V,← map_add,← map_mul,h]

def err (t c m : ℕ) : S :=
  (1-X^4)*D t*T t m -
    ((1+X)*(1-X^4)*(V t m+X^4*(V t (m+2)-K t*V t m)) + D t*B c)

theorem errorStep (h : c*t=2) (odd : m%2=1) (big : c+1 ≤ U t m) :
    err t c m = X^4*err t c (m+2) := by
  unfold err
  have a := stride h odd big
  rw [a]
  unfold D
  linear_combination X^8*(1+X)*(1-X^4)*recV t m

theorem formula (h : c*t=2) (odd : m%2=1) (big : c+1 ≤ U t m) :
    (1-X^4)*D t*T t m =
      (1+X)*(1-X^4)*(V t m+X^4*(V t (m+2)-K t*V t m)) + D t*B c := by
  have p : 1 ≤ t := by by_contra! z;rw [show t=0 by omega,mul_zero] at h;omega
  have dv (n j : ℕ) (o : j%2=1) (b : c+1≤U t j) : (X:S)^n ∣ err t c j := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      rw [errorStep h o b,pow_succ']
      exact mul_dvd_mul (dvd_pow_self X (by omega : 4≠0))
        (ih (j+2) (by omega) (b.trans (monotone p (by omega))))
  apply sub_eq_zero.mp
  change err t c m = 0
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (dv (n+1) m odd big) n (by omega)

theorem fibHead : GF 1 = X^7+X^9+X^10*T 1 5 := by
  have z := head (t:=1) (c:=2) (by omega)
  obtain ⟨a,b⟩ := evenBase (t:=1) (c:=2) (m:=4) (by omega) (by omega)
  have u : U 1 4 = 3 := rfl
  rw [u] at b
  have k := fibStart
  rw [z,two 1 3,two 1 4,k.1,k.2,a,b]
  norm_num
  ring

theorem pellHead : GF 2 = X^5+X^6*T 2 3 := by
  simpa using head (t:=2) (c:=1) (by omega)

theorem fib :
    (1-X)*(1+X^2)*(1+X^2-X^4)*(1-X^2-X^4)*GF 1 =
      X^7*(1-X+2*X^2+X^3-3*X^4+3*X^5-6*X^6+5*X^7+X^8-X^9+2*X^10-2*X^11) := by
  have h := formula (m:=5) (c:=2) (t:=1) (by omega) (by omega)
    (show 3≤5 by omega)
  have u : U 1 5=5 := rfl
  have v : U 1 (5+2)=13 := rfl
  norm_num [D,V,K,B,u,v,map_ofNat] at h
  rw [fibHead]
  apply mul_left_cancel₀ (show (1+X : S)≠0 by
    intro e;have z := congrArg constantCoeff e;simp at z)
  linear_combination X^10*h

theorem pell :
    (1-X)*(1+X^2)*(1+2*X^2-X^4)*(1-2*X^2-X^4)*GF 2 =
      X^5*(1+3*X-6*X^4+6*X^5+X^8-X^9) := by
  have h := formula (m:=3) (c:=1) (t:=2) (by omega) (by omega)
    (show 2≤5 by omega)
  have u : U 2 3=5 := rfl
  have v : U 2 (3+2)=29 := rfl
  norm_num [D,V,K,B,u,v,map_ofNat] at h
  rw [pellHead]
  apply mul_left_cancel₀ (show (1+X : S)≠0 by
    intro e;have z := congrArg constantCoeff e;simp at z)
  linear_combination X^6*h

#print axioms stride
#print axioms formula
#print axioms fib
#print axioms pell

end ResidueSeries
end
