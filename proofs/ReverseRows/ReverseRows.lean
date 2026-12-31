/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A271647. The right-to-left rows have lengths 1,1,2,2,3,3,...
  Move down by two rows for each step to the right. This gives a
  quadratic in the column index, summable by finite differences.
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ReverseRows
open PowerSeries
abbrev R := PowerSeries ℤ
abbrev S := PowerSeries R

def peak (m : ℕ) : ℤ := ((m/2+1:ℕ):ℤ)*(((m+1)/2+1:ℕ):ℤ)
def column (j : ℕ) : R := mk fun m => peak (m+2*j)-j
def triangle : S := mk fun j => X^(2*j+1)*column j

theorem row (m j : ℕ) :
    coeff (m+1) (coeff j triangle) = if 2*j≤m then peak m-j else 0 := by
  rw [triangle,coeff_mk,coeff_X_pow_mul']
  by_cases h : 2*j≤m
  · rw [ite_eq_left (by omega),ite_eq_left h,column,coeff_mk,
      show m+1-(2*j+1)+2*j=m by omega]
  · rw [ite_eq_right (by omega),ite_eq_right h]

theorem translate (m j : ℕ) : peak (m+2*j) - j = peak m + j*((m:ℤ)+1) + (j:ℤ)^2 := by
  have h : ((m/2+1:ℕ):ℤ)+(((m+1)/2+1:ℕ):ℤ)=(m:ℤ)+2 := by omega
  rw [peak,peak,show (m+2*j)/2+1=m/2+1+j by omega,
    show (m+2*j+1)/2+1=(m+1)/2+1+j by omega,
    Nat.cast_add (m/2+1),Nat.cast_add ((m+1)/2+1)]
  linear_combination (j:ℤ) * h

def F : R := mk peak
def G : R := mk fun n => (n:ℤ)+1
def H : R := mk fun _ => 1

lemma shifted (j : ℕ) : column j = F + j*G + (j:R)*((j:R)*H) := by
  ext m
  rw [column,coeff_mk,translate,map_add,map_add,coeff_natCast_mul,coeff_natCast_mul,
    coeff_natCast_mul,F,G,H,coeff_mk,coeff_mk,coeff_mk]
  ring

lemma first : (1-X^2)*F=G := by
  ext n
  rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul',F,G,coeff_mk,coeff_mk,coeff_mk]
  by_cases e : 2≤n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [ite_eq_left (by omega),show 2+m-2=m by omega]
    have h := translate m 1
    rw [show m+2*1=2+m by omega] at h
    omega
  · rw [ite_eq_right e,sub_zero,peak,show n/2+1=1 by omega,Nat.cast_one,one_mul]
    omega

lemma second : (1-X)*G=H := by
  ext n
  rw [sub_mul,one_mul,map_sub,G,H,coeff_mk,coeff_mk]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_mk];omega

lemma third : (1-X)*H=1 := by
  ext n
  rw [sub_mul,one_mul,map_sub,H,coeff_mk,coeff_one]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_mk];simp

def A : R := (1+X)*(1-X)^3

theorem cleared (j : ℕ) : A*column j =
    1 + (j:R)*(1-X^2) + (j:R)^2*((1-X)*(1-X^2)) := by
  have a : A*F=1 := by
    calc
      _ = (1-X)*((1-X)*((1-X^2)*F)) := by unfold A;ring
      _ = 1 := by rw [first,second,third]
  have b : A*G=1-X^2 := by rw [← first,mul_left_comm,a,mul_one]
  have c : A*H=(1-X)*(1-X^2) := by rw [← second,mul_left_comm,b]
  rw [shifted,mul_add,mul_add,a,mul_left_comm A _ G,b,mul_left_comm A _ (_*H),
    mul_left_comm A _ H,c]
  ring

def pack (z : R) (u : ℕ → R) : S := mk fun j => z^j*u j

lemma shift (z : R) (u v : ℕ → R) (h : ∀ i, u (i+1) - u i = v i) :
    (1-X*C z)*pack z u = C (u 0)+X*C z*pack z v := by
  rw [sub_mul,one_mul,mul_assoc,mul_assoc]
  ext i : 1
  rw [map_sub,map_add,coeff_C]
  cases i with
  | zero => simp [pack]
  | succ i =>
    rw [coeff_succ_X_mul,coeff_succ_X_mul,coeff_C_mul,coeff_C_mul,
      ite_eq_right (Nat.succ_ne_zero i),zero_add,pack,pack,coeff_mk,coeff_mk,coeff_mk,
      ← h,pow_succ']
    ring

def quadratic (a b c : R) (i : ℕ) : R := a+i*b+(i:R)^2*c
def linear (b c : R) (i : ℕ) : R := b+c+2*(i:R)*c

theorem sumQuadratic (z a b c : R) :
    (1-X*C z)^3*pack z (quadratic a b c) =
      C a*(1-X*C z)^2 + C b*(X*C z)*(1-X*C z) + C c*(X*C z)*(1+X*C z) := by
  have h := shift z (quadratic a b c) (linear b c) (by
    intro i
    simp only [quadratic,linear,Nat.cast_add,Nat.cast_one]
    ring)
  have g := shift z (linear b c) (fun _ => 2*c) (by
    intro i
    simp only [linear,Nat.cast_add,Nat.cast_one]
    ring)
  have f := shift z (fun _ => 2*c) (fun _ => 0) (by simp)
  have q : pack z (fun _ => 0) = 0 := by
    ext i : 1
    simp [pack]
  rw [show quadratic a b c 0=a by simp [quadratic]] at h
  rw [show linear b c 0=b+c by simp [linear],map_add] at g
  rw [q,mul_zero,add_zero,map_mul,map_ofNat] at f
  linear_combination (1-X*C z)^2*h + (1-X*C z)*(X*C z)*g + (X*C z)^2*f

theorem transform :
    C A*triangle = C X*pack (X^2) (quadratic 1 (1-X^2) ((1-X)*(1-X^2))) := by
  ext j : 1
  rw [coeff_C_mul,coeff_C_mul,triangle,pack,coeff_mk,coeff_mk,mul_left_comm,
    cleared,quadratic,← pow_mul,pow_succ']
  ring

def x : S := C X
def y : S := X

theorem israel :
    (1+x)*(1-x)^3*(1-y*x^2)^3*triangle =
    (1-y*x^3+y^2*x^4-2*y*x^4-y^2*x^5+y*x^5+y^2*x^7)*x := by
  have e : (1+x)*(1-x)^3 = C A := by simp only [x,A,map_mul,map_add,map_sub,map_pow,map_one]
  have s := sumQuadratic (X^2) 1 (1-X^2) ((1-X)*(1-X^2))
  have v : 1-y*x^2=1-X*C ((X:R)^2) := by rw [y,x,map_pow]
  rw [e,v,mul_comm (C A),mul_assoc,transform,mul_left_comm, s]
  simp only [x,y,map_mul,map_sub,map_one,map_pow]
  ring

#print axioms row
#print axioms translate
#print axioms sumQuadratic
#print axioms israel

end ReverseRows
end
