/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A272230. A first-order expansion around the hyperbolic secant.
  The remainder is X^2 times a series with integral exponential coefficients.
-/
module
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace SecantShift
open PowerSeries
abbrev R := PowerSeries ℚ

def e (n : ℕ) (f : R) : ℚ := (n.factorial : ℚ)*coeff n f
def integral (f : R) := ∀ n, ∃ a : ℤ, e n f = a

lemma e0 (f : R) : e 0 f = constantCoeff f := by simp [e]
lemma eD (n : ℕ) (f : R) : e n (derivative f) = e (n+1) f := by
  rw [e,e,coeff_derivative,Nat.factorial_succ]
  push_cast
  ring
lemma eX (n : ℕ) (f : R) : e (n+1) (X*f) = (n+1 : ℚ)*e n f := by
  rw [e,e,coeff_succ_X_mul,Nat.factorial_succ]
  push_cast
  ring
lemma eAdd (n : ℕ) (f g : R) : e n (f+g) = e n f + e n g := by
  simp [e,mul_add]
lemma eSub (n : ℕ) (f g : R) : e n (f-g) = e n f - e n g := by
  simp [e,mul_sub]

lemma product (n : ℕ) (f g : R)
    (u : ∀ i ≤ n, ∃ a : ℤ, e i f = a)
    (v : ∀ i ≤ n, ∃ a : ℤ, e i g = a) :
    ∃ c : ℤ, e n (f*g) = c := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨a,ha⟩ := u 0 le_rfl
    obtain ⟨b,hb⟩ := v 0 le_rfl
    rw [e0] at ha hb
    exact ⟨a*b,by rw [e0,map_mul,ha,hb,Int.cast_mul]⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih f (derivative g) (fun i hi => u i (by omega))
      (fun i hi => by rw [eD];exact v _ (by omega))
    obtain ⟨b,hb⟩ := ih g (derivative f) (fun i hi => v i (by omega))
      (fun i hi => by rw [eD];exact u _ (by omega))
    refine ⟨a+b,?_⟩
    rw [← eD,derivative.leibniz,smul_eq_mul,smul_eq_mul,eAdd,ha,hb,Int.cast_add]

lemma integral.mul {f g : R} (u : integral f) (v : integral g) : integral (f*g) :=
  fun n => product n f g (fun i _ => u i) (fun i _ => v i)

lemma integral.add {f g : R} (u : integral f) (v : integral g) : integral (f+g) := by
  intro n
  obtain ⟨a,ha⟩ := u n
  obtain ⟨b,hb⟩ := v n
  exact ⟨a+b,by rw [eAdd,ha,hb,Int.cast_add]⟩

lemma dInverse {f g : R} (t : f*g=1) : derivative g = -(derivative f*g*g) := by
  have u := congrArg (fun z : R => derivative z) t
  rw [derivative.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at u
  linear_combination g*u - derivative g*t

lemma reciprocal {f g : R} (h : integral f) (z : constantCoeff f=1) (t : f*g=1) :
    integral g := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have u := congrArg constantCoeff t
      rw [map_mul,z,one_mul,map_one] at u
      exact ⟨1,by rw [e0,u,Int.cast_one]⟩
    | succ n =>
      have hg (i : ℕ) (hi : i ≤ n) := ih i (by omega)
      have hf (i : ℕ) (_ : i ≤ n) : ∃ a : ℤ, e i (derivative f) = a := by
        rw [eD]
        exact h _
      obtain ⟨b,hb⟩ := product n (derivative f*g) g
        (fun j hj => product j _ _ (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))) hg
      refine ⟨-b,?_⟩
      rw [← eD,dInverse t,show ∀ r : R,e n (-r) = -e n r by intro r; simp [e],hb,Int.cast_neg]

def E : R := exp ℚ
def H : R := evalNegHom E
def B : R := C (1/2)*(E+H)
def S : R := B⁻¹
def A : R := (B+X*H)⁻¹
def W : R := H*H*S*S*A

lemma EH : E*H=1 := exp_mul_exp_neg_eq_one
lemma E0 : constantCoeff E=1 := constantCoeff_exp
lemma H0 : constantCoeff H=1 := by
  have u := congrArg constantCoeff EH
  rwa [map_mul,E0,one_mul,map_one] at u
lemma B0 : constantCoeff B=1 := by norm_num [B,E0,H0]
lemma BS : B*S=1 := PowerSeries.mul_inv_cancel _ (by rw [B0];norm_num)
lemma BA : (B+X*H)*A=1 := PowerSeries.mul_inv_cancel _ (by simp [B0])
lemma twoB : 2*B=E+H := by
  have u : (2:R)*C (1/2)=1 := by
    rw [← map_ofNat (C : ℚ →+* R) 2,← map_mul]
    norm_num
  rw [B,← mul_assoc,u,one_mul]

lemma cancelTwo {a b : R} (t : 2*a=2*b) : a=b := by
  have u : (2:R) ≠ 0 := by
    intro h
    have v := congrArg constantCoeff h
    rw [map_ofNat,map_zero] at v
    norm_num at v
  exact mul_left_cancel₀ u t

lemma dH : derivative H = -H := by
  have t := dInverse EH
  rw [show derivative E=E from derivative_exp _,EH,one_mul] at t
  exact t

lemma dB : derivative B = B-H := by
  have u := twoB
  rw [two_mul] at u
  have v := congrArg (fun z : R => derivative z) u
  rw [map_add,map_add,show derivative E=E from derivative_exp _,dH] at v
  apply cancelTwo
  linear_combination v-u

lemma dS : derivative S = -S+H*S*S := by
  rw [dInverse BS,dB]
  linear_combination -S*BS

lemma intE : integral E := by
  intro n
  refine ⟨1,?_⟩
  induction n with
  | zero => rw [e0,E0,Int.cast_one]
  | succ n ih => rw [← eD,show derivative E=E from derivative_exp _,ih]
lemma intH : integral H := reciprocal intE E0 EH
lemma intB : integral B := by
  intro n
  induction n with
  | zero => exact ⟨1,by rw [e0,B0,Int.cast_one]⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := intH n
    exact ⟨a-b,by rw [← eD,dB,eSub,ha,hb,Int.cast_sub]⟩
lemma intX : integral (X : R) := by
  intro n
  by_cases h : n=1
  · subst n;exact ⟨1,by simp [e]⟩
  · exact ⟨0,by simp [e,coeff_X,h]⟩
lemma intS : integral S := reciprocal intB B0 BS
lemma intA : integral A := reciprocal (intB.add (intX.mul intH)) (by simp [B0]) BA
lemma intW : integral W := (((intH.mul intH).mul intS).mul intS).mul intA

theorem generating : (rescale 2 E + 1 + 2*X)*A = 2*E := by
  have p : E^2 = rescale 2 E := by
    simpa [E] using (exp_pow_eq_rescale_exp (A:=ℚ) 2)
  rw [← p]
  linear_combination 2*E*BA - E*A*twoB - (1+2*X)*A*EH

theorem expansion : A = S - X*S - X*(derivative S) + X*(X*W) := by
  have t : A-S = -X*H*S*A := by linear_combination S*BA - A*BS
  unfold W
  linear_combination t + X*dS - X*H*S*t

#print axioms intA
#print axioms intW
#print axioms generating
#print axioms expansion
theorem symmetry : evalNegHom S = S := by
  have h : evalNegHom H = E := by simp [H,evalNegHom,rescale_rescale]
  have v : evalNegHom B = B := by
    have u := congrArg (evalNegHom (A := ℚ)) twoB
    rw [map_mul,map_ofNat,map_add,h,show evalNegHom E=H by rfl,add_comm H,← twoB] at u
    exact cancelTwo u
  have t := congrArg (evalNegHom (A := ℚ)) BS
  rw [map_mul,map_one,v] at t
  linear_combination S*t - evalNegHom S*BS

theorem vanishes (n : ℕ) (odd : n%2=1) : e n S = 0 := by
  have h := congrArg (coeff n) symmetry
  have o : Odd n := by exact ⟨n/2,by omega⟩
  rw [evalNegHom,coeff_rescale,o.neg_one_pow] at h
  rw [e,show coeff n S = 0 by linarith,mul_zero]

theorem congruence (n : ℕ) :
    e (n+2) A = -((n:ℚ)+1)*e (n+2) S - (n+2:ℚ)*e (n+1) S +
      (n+2:ℚ)*(n+1)*e n W := by
  rw [expansion,eAdd,eSub,eSub,eX,eX,eX,eX,eD]
  push_cast
  ring

theorem ernst (n : ℕ) :
    ∃ a : ℤ, e n A = a ∧ (n%2=1 → (n:ℤ) ∣ a) ∧ (n%2=0 → (n:ℤ)-1 ∣ a) := by
  obtain ⟨a,ha⟩ := intA n
  refine ⟨a,ha,?_⟩
  by_cases small : n<2
  · constructor <;> intro t
    · rw [show n=1 by omega,Nat.cast_one]
      exact one_dvd _
    · rw [show n=0 by omega,Nat.cast_zero,zero_sub]
      exact ⟨-a,by ring⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2≤n by omega)
  obtain ⟨c,hc⟩ := intW m
  have r := congruence m
  rw [ha,hc] at r
  constructor
  · intro t
    obtain ⟨b,hb⟩ := intS (m+1)
    rw [vanishes (m+2) t,hb] at r
    refine ⟨-b+(m+1:ℤ)*c,?_⟩
    apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination r
  · intro t
    obtain ⟨b,hb⟩ := intS (m+2)
    rw [hb,vanishes (m+1) (by omega)] at r
    refine ⟨-b+(m+2:ℤ)*c,?_⟩
    apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination r

#print axioms congruence
#print axioms ernst

end SecantShift
end
