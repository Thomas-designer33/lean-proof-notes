/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Central diagonals of A276472. Formal elimination using the small
  Catalan root gives a correction to the proposed A026671 index.
-/
module
public import PascalEdges
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace CentralPaths
open PowerSeries PascalEdges
abbrev S := PowerSeries ℤ

def g : S := X * PowerSeries.map (Nat.castRingHom ℤ) catalanSeries
def B : S := 1-2*g
def A : S := B-X
def paths : S := invOfUnit A 1
def binoms : S := invOfUnit B 1
def conv : S := paths * binoms

theorem root : g = X+g^2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  rw [map_add,map_mul,map_pow,map_one,map_X] at h
  unfold g
  linear_combination -X*h

theorem zeroG : constantCoeff g = 0 := by simp [g]
theorem ap : A*paths = 1 := mul_invOfUnit _ _ (by simp [A,B,zeroG])
theorem bb : B*binoms = 1 := mul_invOfUnit _ _ (by simp [B,zeroG])
theorem factor : X = g*(1-g) := by linear_combination -root
theorem poly : A = 1-3*g+g^2 := by unfold A B; linear_combination root
theorem discriminant : B^2 = 1-4*X := by unfold B; linear_combination -4*root

def jump (a : ℤ) (d : ℕ) : S := C (a*E d+3*O d)
theorem trace (a : ℤ) (d : ℕ) :
    jump a (d+2) + jump a d = 3*jump a (d+1) := by
  simp only [jump,evenStep,oddStep,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    map_add,map_mul,map_ofNat]
  ring

def H (D : ℕ → S) (j : ℕ) : S := D j - (1-g)*D (j+1)
theorem move (D : ℕ → S) (j : ℕ) (u : S)
    (v : D (j+1) = D j + X*D (j+2)+u) :
    H D j = g*H D (j+1)-u := by
  unfold H
  linear_combination -v - D (j+2)*factor

theorem vanish (e : ℕ → S) (step : ∀ d, e d = g * e (d+1)) (d : ℕ) : e d = 0 := by
  have allpow (k : ℕ) (j : ℕ) : X^k ∣ e j := by
    induction k generalizing j with
    | zero => simp
    | succ k ih =>
      rw [step j,pow_succ']
      exact mul_dvd_mul (X_dvd_iff.mpr zeroG) (ih (j+1))
  ext k
  rw [map_zero]
  exact X_pow_dvd_iff.mp (allpow (k+1) d) k (by omega)

theorem tailEq (D : ℕ → S) (a : ℤ)
    (v : ∀ d, D (d+2) = D (d+1)+X*D (d+3)+jump a d) :
    A*H D 1 = -3+(3-C a)*g := by
  let e := fun d => A*H D (d+1)+jump a d+g*(jump a (d+1)-3*jump a d)
  have eq (d : ℕ) : e d = g*e (d+1) := by
    unfold e
    linear_combination A * move D (d+1) _ (v d) - jump a d * poly - g^2 * trace a d
  have t := vanish e eq 0
  have z : jump a 0 = 3 := by simp [jump,E,O]
  have o : jump a (0+1) = C a+6 := by
    rw [jump,evenStep,oddStep]
    simp [E,O]
  unfold e at t
  rw [z,o] at t
  linear_combination t

def L (T : ℕ → ℕ → ℕ) (d : ℕ) : S := mk fun i => (T (2*i+d+1) (i+1) : ℤ)
def R (T : ℕ → ℕ → ℕ) (d : ℕ) : S := mk fun i => (T (2*i+d+1) (i+d+1) : ℤ)
variable {T : ℕ → ℕ → ℕ} (h : Triangle T)
include h

theorem lStep (d : ℕ) :
    L T (d+1) = L T d + X*L T (d+2) + C ((T (d+2) 1 : ℤ)-T (d+1) 1) := by
  ext i
  cases i with
  | zero => simp [L]
  | succ i =>
    simp only [map_add,coeff_succ_X_mul,L,coeff_mk,coeff_C,ite_eq_right (Nat.succ_ne_zero _),add_zero]
    rw [show 2*(i+1)+(d+1)+1=2*(i+1)+d+1+1 by omega,
      h.pascal _ _ (by omega) (by omega),Nat.cast_add,
      show 2*i+(d+2)+1=2*(i+1)+d+1 by omega,add_comm]

theorem rStep (d : ℕ) :
    R T (d+1) = R T d + X*R T (d+2) +
      C ((T (d+2) (d+2) : ℤ)-T (d+1) (d+1)) := by
  ext i
  cases i with
  | zero => simp [R]
  | succ i =>
    simp only [map_add,coeff_succ_X_mul,R,coeff_mk,coeff_C,ite_eq_right (Nat.succ_ne_zero _),add_zero]
    rw [show 2*(i+1)+(d+1)+1=2*(i+1)+d+1+1 by omega,
      show i+1+(d+1)+1=i+1+d+1+1 by omega,
      h.pascal _ _ (by omega) (by omega),Nat.cast_add,
      show 2*i+(d+2)+1=2*(i+1)+d+1 by omega,show i+(d+2)+1=i+1+d+1+1 by omega]

theorem join : L T 0 = 1+X*(L T 1+R T 1) := by
  ext i
  cases i with
  | zero => simp [L,h.top]
  | succ i =>
    simp only [map_add,coeff_succ_X_mul,L,R,coeff_mk,coeff_one,ite_eq_right (Nat.succ_ne_zero _),
      zero_add,add_zero]
    rw [show 2*(i+1)+1=2*i+1+1+1 by omega,h.pascal _ _ (by omega) (by omega),Nat.cast_add]

theorem left : A*(L T 0-(1-g)*L T 1) = g*(-3+2*g) := by
  have e := tailEq (L T) 1 (by
    intro d
    rw [lStep h (d+1),(edges h (d+1)).1,(edges h d).1,evenStep,oddStep,jump]
    push_cast
    congr 1
    apply congrArg C
    ring)
  have v := lStep h 0
  rw [h.start,h.top] at v
  simp only [Nat.cast_one,sub_self,map_zero] at v
  change A * H (L T) 0 = _
  rw [move (L T) 0 0 v,map_one] at *
  linear_combination g*e

theorem right : A*(L T 0-(1-g)*R T 1) = -1 := by
  have e := tailEq (R T) 2 (by
    intro d
    rw [rStep h (d+1),(edges h (d+1)).2.2.2,(edges h d).2.2.2,evenStep,oddStep,jump]
    push_cast
    congr 1
    apply congrArg C
    ring)
  have v := rStep h 0
  rw [base h,h.top] at v
  norm_num at v
  have m := move (R T) 0 1 (by simpa using v)
  rw [map_ofNat] at e
  have z : R T 0 = L T 0 := by simp [L,R]
  unfold H at m e
  rw [z] at m
  linear_combination A*m + g*e - poly

#print axioms left
#print axioms right
#print axioms join

omit h in
theorem unitA : IsUnit A := by simp [isUnit_iff_constantCoeff,A,B,zeroG]
omit h in
theorem unitB : IsUnit B := by simp [isUnit_iff_constantCoeff,B,zeroG]

omit h in
theorem invAB : A*B*conv = 1 := by
  unfold conv
  linear_combination (B*binoms)*ap + bb

omit h in
theorem subEq : paths-binoms = X*conv := by
  have q := ap
  unfold A at q
  unfold conv
  linear_combination binoms*q - paths*bb

theorem centerGF : L T 0 = 1+3*(paths-binoms) := by
  have m : A*B*(L T 0-1) = 3*X := by
    unfold B
    linear_combination A * join h - g * left h - g * right h +
      (A*(L T 1 + R T 1)-3) * factor + 2*g * poly
  rw [subEq]
  apply (unitA.mul unitB).mul_right_inj.mp
  linear_combination m - 3*X * invAB

theorem diffGF : R T 1 - L T 1 = 1+X*paths := by
  have m : A*(R T 1-L T 1) = B := by
    have z : IsUnit (1-g) := by simp [isUnit_iff_constantCoeff,zeroG]
    apply z.mul_right_inj.mp
    unfold B
    linear_combination left h - right h
  apply unitA.mul_right_inj.mp
  have u : A = B-X := rfl
  linear_combination m - u - X*ap

theorem centerEntry (n : ℕ) :
    (T (2*n+3) (n+2) : ℤ) = 3*(coeff (n+1) paths - coeff (n+1) binoms) := by
  have u := congrArg (coeff (n+1)) (centerGF h)
  simpa [L,coeff_one,show 2*(n+1)+1=2*n+3 by omega] using u

theorem corrected (n : ℕ) :
    (T (2*n+4) (n+3) : ℤ) - T (2*n+4) (n+2) = coeff n paths := by
  have u := congrArg (coeff (n+1)) (diffGF h)
  simpa [L,R,coeff_one,coeff_succ_X_mul,show 2*(n+1)+1+1=2*n+4 by omega] using u

omit h in
theorem pathsZero : coeff 0 paths = 1 := by
  have u := congrArg constantCoeff ap
  simpa [A,B,zeroG,coeff_zero_eq_constantCoeff] using u

omit h in
theorem pathStep (n : ℕ) (pos : ∀ i ≤ n, 0 < coeff i paths) :
    coeff n paths < coeff (n+1) paths := by
  let c := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries
  have t : paths = 1 + X*(paths+2*(c*paths)) := by
    have v := ap
    unfold A B g at v
    unfold c
    linear_combination v
  have u := congrArg (coeff (n+1)) t
  simp only [map_add,coeff_one,ite_eq_right (Nat.succ_ne_zero _),zero_add,coeff_succ_X_mul,
    coeff_ofNat_mul] at u
  have z : 0 < coeff n (c*paths) := by
    rw [coeff_mul]
    apply Finset.sum_pos'
    · intro p hp
      have e := Finset.mem_antidiagonal.mp hp
      apply mul_nonneg _ (pos p.2 (by omega)).le
      simp [c,coeff_map]
    · refine ⟨(0,n),Finset.mem_antidiagonal.mpr (zero_add _),?_⟩
      simpa [c,coeff_map] using pos n le_rfl
  linarith only [u,z]

omit h in
theorem grows : StrictMono (fun n => coeff n paths) := by
  have pos (n : ℕ) : 0 < coeff n paths := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [pathsZero]; norm_num
      | succ n => exact (ih n (by omega)).trans (pathStep n fun i hi => ih i (by omega))
  exact strictMono_nat_of_lt_succ fun n => pathStep n fun i _ => pos i

theorem proposedTooLarge (n : ℕ) :
    (T (2*n+2) (n+2) : ℤ) - T (2*n+2) (n+1) < coeff (n+1) paths := by
  cases n with
  | zero =>
    have z : coeff 0 paths < coeff 1 paths := grows (by omega : 0 < 1)
    rw [pathsZero] at z
    simpa [base h,h.start] using z
  | succ n =>
    rw [show 2*(n+1)+2=2*n+4 by omega,corrected h]
    exact grows (show n < n+1+1 by omega)

#print axioms centerEntry
#print axioms corrected
#print axioms proposedTooLarge

theorem near :
    L T 1 = (1+2*X)*conv ∧ R T 1 = 2*(1-X)*conv := by
  have m : L T 1+R T 1 = 3*conv := by
    have q := centerGF h
    rw [subEq] at q
    apply X_mul_cancel
    linear_combination q - join h
  have d : R T 1-L T 1 = (1-4*X)*conv := by
    have u : B*conv = paths := by unfold conv; linear_combination paths*bb
    have v : B*paths = 1+X*paths := by
      have w := ap
      unfold A at w
      linear_combination w
    linear_combination diffGF h - v - B*u + conv*discriminant
  have nz : (2:S) ≠ 0 := by
    intro w
    have r := congrArg constantCoeff w
    rw [map_ofNat,map_zero] at r
    norm_num at r
  constructor <;> apply mul_left_cancel₀ nz
  · linear_combination m-d
  · linear_combination m+d

theorem leftTwo : L T 2 = 2*(2-g)*conv := by
  have z := lStep h 0
  rw [h.start,h.top] at z
  simp only [Nat.cast_one,sub_self,map_zero,add_zero] at z
  have u := centerGF h
  rw [subEq] at u
  have v : A*B = 1-X-2*X*(2-g) := by
    unfold A
    have k : B = 1-2*g := rfl
    linear_combination discriminant - X*k
  apply X_mul_cancel
  linear_combination (near h).1 - z - u + invAB - conv*v

theorem rightFour (m : ℕ) : 4 ∣ T (2*m+4) (m+3) := by
  have u : R T 1 = 2+4*(X*((2-g)*conv)) := by
    have z := lStep h 0
    rw [h.start,h.top] at z
    simp only [Nat.cast_one,sub_self,map_zero,add_zero] at z
    have v := centerGF h
    rw [subEq] at v
    linear_combination (near h).2 - 2*(near h).1 + 2*z + 2*v + 2*X*leftTwo h
  have w : R T 1 = 2* (1+2*(X*((2-g)*conv))) := by linear_combination u
  have z := congrArg (coeff (m+1)) w
  simp only [R,coeff_mk,coeff_ofNat_mul,map_add,coeff_one,ite_eq_right (Nat.succ_ne_zero _),
    zero_add,coeff_succ_X_mul,show 2*(m+1)+1+1=2*m+4 by omega] at z
  have e : (4 : ℤ) ∣ (T (2*m+4) (m+3) : ℤ) :=
    ⟨coeff m ((2-g)*conv),by linarith only [z]⟩
  exact_mod_cast e

omit h in
def mid : S := (1-g)*paths

theorem leftThree : X*L T 3 = L T 1 + 2*mid - 3 := by
  have z := lStep h 1
  have o := (edges h 1).1
  change T 3 1 = 2*E (0+1)+O (0+1) at o
  rw [evenStep,oddStep] at o
  norm_num [o,E,O,h.start] at z
  have u : B*conv = paths := by unfold conv; linear_combination paths*bb
  have v : (1-g-2*X)*conv = mid := by
    unfold mid
    have b : B=1-2*g := rfl
    linear_combination (1-g)*u - (1-g)*conv*b - 2*conv*factor
  linear_combination -z + leftTwo h - 2*(near h).1 + 2*v

theorem offsetTwo (m : ℕ) :
    (T (2*m+4) (m+1) : ℤ) - T (2*m+4) (m+2) = 2*coeff (m+1) mid := by
  have u : X*L T 3 = L T 1 + 2*mid - 3*1 := by simpa using leftThree h
  have z := congrArg (coeff (m+1)) u
  simp only [map_sub,map_add,coeff_ofNat_mul,coeff_succ_X_mul,coeff_one,
    ite_eq_right (Nat.succ_ne_zero _),L,coeff_mk,
    show 2*(m+1)+1+1=2*m+4 by omega] at z
  linarith only [z]

theorem outerEven (m : ℕ) : 2 ∣ T (2*m+6) (m+1) := by
  have e (j : ℕ) : L T (j+2) = L T (j+1)+X*L T (j+3)+jump 1 j := by
    rw [lStep h (j+1),(edges h (j+1)).1,(edges h j).1,evenStep,oddStep,jump]
    push_cast
    congr 1
    apply congrArg C
    ring
  have u := e 1
  have v := e 2
  norm_num [jump,E,O,Nat.fib_add_two] at u v
  have w : X*L T 2 = (1-X)*conv-1 := by
    have z := lStep h 0
    rw [h.start,h.top] at z
    simp only [Nat.cast_one,sub_self,map_zero,add_zero] at z
    have b := centerGF h
    rw [subEq] at b
    linear_combination (near h).1 - b - z
  let f : S := (1-X)*(X*conv+mid)-1-2*X-9*X^2
  have t : X*(X*(X*L T 5)) = 2*f := by
    unfold f
    linear_combination -X^2*v - X*u + (1-X)*leftThree h + (1-X)*(near h).1 - w
  have p := congrArg (coeff (m+3)) t
  simp only [coeff_ofNat_mul,coeff_succ_X_mul,L,coeff_mk] at p
  have a : (2 : ℤ) ∣ (T (2*m+6) (m+1) : ℤ) := ⟨coeff (m+3) f,p⟩
  exact_mod_cast a

#print axioms rightFour
#print axioms offsetTwo
#print axioms outerEven

end CentralPaths
end
