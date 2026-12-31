/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Peter Bala's Stieltjes fraction for all rows of OEIS A226513.
  https://oeis.org/A226513, 27 August 2023.
  Start from the Stirling formula of Ahlbach, Usatine and Pippenger.
-/
module
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace BarredFractions
open Finset PowerSeries
abbrev Seq := ℕ → ℚ
abbrev S := PowerSeries ℚ

def row (n k : ℕ) : ℕ :=
  ∑ i ∈ range (k+1), k.stirlingSecond i * i.factorial * (n+i).choose i
def series (n : ℕ) : S := PowerSeries.mk (fun k => (row n k : ℚ))

def M (k : ℕ) (u : Seq) : ℚ := ∑ i ∈ range (k+1), (k.stirlingSecond i:ℚ) * u i
def shift (u : Seq) : Seq := fun i => i*u i + u (i+1)

theorem step (k : ℕ) (u : Seq) : M (k+1) u = M k (shift u) := by
  rw [M,M,sum_range_succ']
  simp only [Nat.stirlingSecond_succ_succ,Nat.stirlingSecond_succ_zero,Nat.cast_add,
    Nat.cast_mul,Nat.cast_zero,zero_mul,add_zero,add_mul,shift,mul_add,sum_add_distrib]
  congr 1
  let t := fun i => (k.stirlingSecond i:ℚ) * ((i:ℚ) * u i)
  have h := (sum_range_succ' t (k+1)).symm.trans (sum_range_succ t (k+1))
  simp only [t,Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self k),Nat.cast_zero,
    zero_mul,add_zero,mul_zero,Nat.cast_add] at h
  rw [← h,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem combine (u v w : Seq) (k : ℕ) (s : ℚ)
    (h : ∀ i, u i = v i + s*w i) : M k u = M k v+s*M k w := by
  simp only [M,h,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

def a (n j : ℕ) : ℚ := n+(j:ℚ)+1
def b (j : ℕ) : ℚ := 2*((j:ℚ)+1)
def f (n i : ℕ) : ℚ := (n+i).factorial
def B (i j : ℕ) : ℚ := i.choose j

@[simp] theorem nz (n j : ℕ) : f n j ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
theorem fs (n i : ℕ) : f n (i+1) = a n i*f n i := by
  rw [f,← Nat.add_assoc,Nat.factorial_succ,Nat.cast_mul]
  simp only [f,a,Nat.cast_add,Nat.cast_one]

theorem pascal (i j : ℕ) : B (i+1) (j+1) = B i j + B i (j+1) := by
  simp only [B,Nat.choose_succ_succ,Nat.cast_add]

theorem absorb (i j : ℕ) :
    (i:ℚ)*B i j = j*B i j + ((j:ℚ)+1)*B i (j+1) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq i j)
  rw [Nat.choose_succ_succ] at h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at h
  unfold B
  linear_combination h

/-- A binomial change of basis isolates the two alternating levels. -/
def U (n j : ℕ) : Seq := fun i => B i j*f n i / f n j
def V (n j : ℕ) : Seq := fun i => U n j i + b j * U n (j+1) i

theorem scaled (n j i : ℕ) : U n j i * f n j = B i j*f n i := div_mul_cancel₀ _ (nz _ _)

theorem scaledV (n j i : ℕ) : V n j i * f n (j+1) =
    (a n j*B i j + b j*B i (j+1))*f n i := by
  rw [V,add_mul,mul_assoc (b j),scaled,fs,mul_left_comm,scaled]
  ring

theorem base (n i : ℕ) : shift (U n 0) i = a n 0*V n 0 i := by
  apply mul_right_cancel₀ (nz n 0)
  rw [shift,add_mul,mul_assoc,scaled,scaled,fs,mul_right_comm (a n 0),
    ← fs n 0,mul_comm (f n (0+1)),scaledV]
  simp [B,b,a]
  ring

theorem ladder (n j i : ℕ) :
    shift (U n (j+1)) i = V n j i + a n (j+1)*V n (j+1) i := by
  apply mul_right_cancel₀ (nz n (j+1))
  rw [shift,add_mul,mul_assoc,scaled,scaled,fs,pascal,add_mul (V n j i),
    scaledV,mul_right_comm (a n (j+1)),← fs n (j+1),mul_comm (f n (j+1+1)),scaledV]
  simp only [a,b,Nat.cast_add,Nat.cast_one]
  have h := absorb i (j+1)
  simp only [Nat.cast_add,Nat.cast_one] at h
  linear_combination f n i * (absorb i j + 2*h)

theorem diagonal (n j : ℕ) : M j (U n j) = 1 := by
  rw [M,sum_range_succ]
  have w : (∑ i ∈ range j, (j.stirlingSecond i:ℚ)*U n j i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [U,B,Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  rw [w]
  simp [U,B,Nat.stirlingSecond_self]

theorem zero_above (n j : ℕ) : M j (U n (j+1)) = 0 := by
  refine sum_eq_zero fun i hi => ?_
  simp [U,B,Nat.choose_eq_zero_of_lt (mem_range.mp hi)]

theorem start (n k : ℕ) : M k (U n 0) = row n k := by
  rw [M,row,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_choose_mul_factorial_mul_factorial n i)
  simp only [Nat.cast_mul] at h
  have v : U n 0 i = i.factorial * ((n+i).choose i : ℚ) := by
    apply mul_right_cancel₀ (nz n 0)
    rw [scaled]
    simp only [f,B,Nat.choose_zero_right,Nat.cast_one,one_mul,add_zero]
    nlinarith only [h]
  rw [v,Nat.cast_mul,Nat.cast_mul,mul_assoc]

def G (n j : ℕ) : S := PowerSeries.mk fun k => M (k+j) (U n j)
def H (n j : ℕ) : S := PowerSeries.mk fun k => M (k+j) (V n j)
def D (n j : ℕ) := G n j - C (a n j)*X*H n j

theorem first (n : ℕ) : G n 0 = series n := by
  ext k
  rw [G,series,coeff_mk,coeff_mk,add_zero,start]

theorem expansion (n j k : ℕ) :
    M k (V n j) = M k (U n j) + b j * M k (U n (j+1)) :=
  combine _ _ _ _ _ fun _ => rfl

theorem top (n : ℕ) : D n 0 = 1 := by
  ext k
  rw [D,G,H,map_sub,mul_assoc,coeff_C_mul,coeff_mk]
  cases k with
  | zero => rw [coeff_zero_X_mul,mul_zero,sub_zero,diagonal,coeff_zero_one]
  | succ k =>
    rw [coeff_succ_X_mul,coeff_mk,coeff_one,ite_eq_right (by omega),
      add_zero,add_zero,step,sub_eq_zero,M,M,mul_sum]
    exact sum_congr rfl fun i _ => by rw [base,mul_left_comm]

theorem even_level (n j : ℕ) : H n j = G n j + C (b j)*X*G n (j+1) := by
  ext k
  rw [H,G,G,map_add,mul_assoc,coeff_C_mul,coeff_mk,coeff_mk,expansion]
  cases k with
  | zero => rw [zero_add,zero_above,coeff_zero_X_mul]
  | succ k => rw [coeff_succ_X_mul,coeff_mk,show k.succ+j=k+(j+1) by omega]

theorem odd_level (n j : ℕ) : D n (j+1) = H n j := by
  ext k
  rw [D,G,H,H,map_sub,mul_assoc,coeff_C_mul,coeff_mk,coeff_mk]
  cases k with
  | zero => rw [coeff_zero_X_mul,mul_zero,sub_zero,zero_add,zero_add,expansion,
      diagonal,diagonal,zero_above,mul_zero,add_zero]
  | succ k =>
    rw [coeff_succ_X_mul,coeff_mk,show k.succ+(j+1)=k+(j+1)+1 by omega,step,
      combine _ _ _ _ _ (ladder n j),add_sub_cancel_right,show k.succ+j=k+(j+1) by omega]

/-- Finite Stieltjes convergent at level j. Pairs are numerator, denominator.
    The flag selects an additional single level at the bottom. -/
def frac (n : ℕ) (extra : Bool) : ℕ → ℕ → S × S
  | 0,j => (1, if extra then 1-C (a n j)*X else 1)
  | r+1,j =>
    let v := frac n extra r (j+1)
    let p := v.2-C (b j)*X*v.1
    (p,p-C (a n j)*X*v.2)

def err (n : ℕ) (extra : Bool) (r j : ℕ) :=
  (frac n extra r j).2*G n j - (frac n extra r j).1*D n j

theorem error_step (n : ℕ) (extra : Bool) (r j : ℕ) :
    err n extra (r+1) j = C (a n j*b j)*X^2*err n extra r (j+1) := by
  rw [err,err,odd_level,D,frac,map_mul]
  dsimp only
  rw [even_level]
  ring

theorem error_bound (n : ℕ) (extra : Bool) (r j : ℕ) :
    X^(2*r+extra.toNat+1) ∣ err n extra r j := by
  induction r generalizing j with
  | zero =>
    cases extra with
    | false =>
      refine ⟨C (a n j)*H n j,?_⟩
      simp only [err,frac,D,Bool.false_eq_true,↓reduceIte,Bool.toNat_false]
      ring
    | true =>
      refine ⟨C (a n j*b j)*G n (j+1),?_⟩
      simp only [err,frac,D,↓reduceIte,Bool.toNat_true,map_mul,even_level n j]
      ring
  | succ r ih =>
    rw [error_step,show 2*(r+1)+extra.toNat+1=2+(2*r+extra.toNat+1) by omega,pow_add,
      mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ (ih (j+1))) _

theorem constant (n : ℕ) (extra : Bool) (r j : ℕ) :
    constantCoeff (frac n extra r j).2 = 1 := by
  induction r generalizing j with
  | zero => unfold frac; split <;> simp
  | succ r ih => rw [frac]; simp [ih]

theorem A226513 (n r : ℕ) (extra : Bool) :
    IsUnit (frac n extra r 0).2 ∧
    X^(2*r+extra.toNat+1) ∣ ((frac n extra r 0).2*series n - (frac n extra r 0).1) := by
  constructor
  · simp [PowerSeries.isUnit_iff_constantCoeff,constant]
  · simpa only [err,top,first,mul_one] using error_bound n extra r 0

/-- Product of the first length+1 weights, starting at pair j. -/
def leading (n : ℕ) (extra : Bool) : ℕ → ℕ → ℚ
  | 0,j => if extra then a n j*b j else a n j
  | r+1,j => a n j*b j*leading n extra r (j+1)

theorem leading_pos (n : ℕ) (extra : Bool) (r j : ℕ) : 0 < leading n extra r j := by
  have ap (i : ℕ) : 0<a n i := by unfold a; linarith [Nat.cast_nonneg (α:=ℚ) n, Nat.cast_nonneg (α:=ℚ) i]
  have bp (i : ℕ) : 0<b i := by unfold b; linarith [Nat.cast_nonneg (α:=ℚ) i]
  induction r generalizing j with
  | zero => rw [leading]; split
            · exact mul_pos (ap _) (bp _)
            · exact ap _
  | succ r ih => rw [leading]; exact mul_pos (mul_pos (ap _) (bp _)) (ih _)

theorem first_missed (n : ℕ) (extra : Bool) (r j : ℕ) :
    coeff (2*r+extra.toNat+1) (err n extra r j) = leading n extra r j := by
  have z (i : ℕ) : coeff 0 (G n i) = 1 := by rw [G,coeff_mk,zero_add,diagonal]
  induction r generalizing j with
  | zero =>
    cases extra with
    | false =>
      have e : err n false 0 j = C (a n j)*(X*H n j) := by
        simp [err,frac,D,mul_assoc]
      rw [e,coeff_C_mul,coeff_succ_X_mul,show 2*0+false.toNat=0 by rfl,even_level,map_add,z,mul_assoc,coeff_C_mul,coeff_zero_X_mul]
      simp [leading]
    | true =>
      have e : err n true 0 j = C (a n j*b j)*(X^2*G n (j+1)) := by
        simp only [err,frac,D,↓reduceIte,map_mul,even_level n j]
        ring
      rw [e,coeff_C_mul]
      change a n j*b j*coeff (0+2) (X^2*G n (j+1)) = _
      rw [coeff_X_pow_mul,z,mul_one]
      rfl
  | succ r ih =>
    rw [error_step,mul_assoc,coeff_C_mul,show 2*(r+1)+extra.toNat+1=2*r+extra.toNat+1+2 by omega,
      coeff_X_pow_mul,ih,leading]

#print axioms leading_pos
#print axioms first_missed
#print axioms start
#print axioms even_level
#print axioms odd_level
#print axioms error_step
#print axioms A226513
end BarredFractions
end

