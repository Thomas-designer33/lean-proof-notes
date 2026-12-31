/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Signed row-Fishburn matrices, Peter Bala, OEIS A289313.
  Pair each even dimension with the following odd dimension.
  https://oeis.org/A289313
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace FishburnRows
open Finset PowerSeries
abbrev S := PowerSeries ℚ

structure Family where
  objects : ℕ → Type
  finite : ∀ d, Fintype (objects d)

instance (A : Family) (d : ℕ) : Fintype (A.objects d) := A.finite d

def gen (A : Family) : S := PowerSeries.mk fun d => Fintype.card (A.objects d)

def empty : Family where
  objects d := Fin (if d=0 then 1 else 0)
  finite _ := inferInstance

/-- A cell of weight zero has one value, a cell of positive weight has two signs. -/
def cell : Family where
  objects d := Fin (if d=0 then 1 else 2)
  finite _ := inferInstance

theorem signs (d : ℕ) (z : ℤ) : z.natAbs=d ↔ z=d ∨ z=-(d:ℤ) := by omega

def append (A B : Family) : Family where
  objects d := Σ p : ↥(antidiagonal d), A.objects p.val.1 × B.objects p.val.2
  finite _ := inferInstance

def nonzero (A : Family) : Family where
  objects d := Fin (if d=0 then 0 else 1) × A.objects d
  finite _ := inferInstance

def row : ℕ → Family
  | 0 => empty
  | k+1 => append cell (row k)

/-- A matrix is a nonzero row of length k+1 followed by a size-k triangle. -/
def matrix : ℕ → Family
  | 0 => empty
  | k+1 => append (nonzero (row (k+1))) (matrix k)

theorem generated (A B : Family) : gen (append A B) = gen A * gen B := by
  ext d
  rw [gen,coeff_mk,coeff_mul]
  change ((Fintype.card (Σ p : ↥(antidiagonal d),
      A.objects p.val.1 × B.objects p.val.2)):ℚ) = _
  rw [Fintype.card_sigma,Nat.cast_sum,Finset.sum_coe_sort_eq_attach]
  simp only [Fintype.card_prod,Nat.cast_mul,gen,coeff_mk]
  exact sum_attach (antidiagonal d) (fun p =>
    (Fintype.card (A.objects p.1):ℚ) * Fintype.card (B.objects p.2))

theorem drop_zero (A : Family) (h : constantCoeff (gen A)=1) :
    gen (nonzero A) = gen A - 1 := by
  ext d
  rw [map_sub,coeff_one]
  rw [←coeff_zero_eq_constantCoeff_apply] at h
  by_cases hd : d=0
  · subst d
    rw [h]
    rw [gen,coeff_mk]
    change (Fintype.card (Fin 0 × A.objects 0):ℚ) = _
    simp
  · rw [gen,coeff_mk,gen,coeff_mk]
    change (Fintype.card (Fin (if d=0 then 0 else 1) × A.objects d):ℚ) = _
    rw [Fintype.card_prod,Fintype.card_fin]
    simp [hd]

theorem unit : gen empty = 1 := by
  ext d
  rw [gen,coeff_mk,coeff_one]
  change (Fintype.card (Fin (if d=0 then 1 else 0)):ℚ) = _
  rw [Fintype.card_fin]
  split <;> simp

def B : S := gen cell

theorem cell_coeff (d : ℕ) : coeff d B = if d=0 then 1 else 2 := by
  rw [B,gen,coeff_mk]
  change (Fintype.card (Fin (if d=0 then 1 else 2)):ℚ) = _
  rw [Fintype.card_fin]
  split <;> simp

theorem cell_gf : B*(1-X)=1+X := by
  rw [mul_sub,mul_one]
  ext d
  cases d with
  | zero => rw [map_sub,coeff_zero_mul_X,map_add,cell_coeff,coeff_one,coeff_X]; simp
  | succ d =>
    rw [map_sub,coeff_succ_mul_X,map_add,cell_coeff,cell_coeff,coeff_one,coeff_X]
    by_cases hd : d=0 <;> simp [hd]
    norm_num

theorem B0 : constantCoeff B=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,cell_coeff]
  simp

theorem rows (k : ℕ) : gen (row k) = B^k := by
  induction k with
  | zero => simp [row,unit]
  | succ k ih => rw [row,generated,ih,pow_succ',B]

def P (m : ℕ) := ∏ j ∈ range m, (B^(j+1)-1)

theorem matrices (m : ℕ) : gen (matrix m) = P m := by
  induction m with
  | zero => simp [matrix,unit,P]
  | succ m ih =>
    have h : constantCoeff (gen (row (m+1)))=1 := by rw [rows,map_pow,B0,one_pow]
    rw [matrix,generated,drop_zero _ h,rows,ih,P,P,prod_range_succ,mul_comm]

theorem min_degree (m : ℕ) : (X:S)^m ∣ P m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [P,prod_range_succ,pow_succ]
    apply mul_dvd_mul ih
    apply X_dvd_iff.mpr
    simp [B0]

theorem pair (n : ℕ) : P (2*n)+P (2*n+1)=P (2*n)*B^(2*n+1) := by
  rw [P,P,prod_range_succ]
  ring

theorem plus : B=(1+X)*(1-X:S)⁻¹ := by
  rw [←cell_gf,mul_assoc,PowerSeries.mul_inv_cancel _ (by simp),mul_one]

theorem minus : B⁻¹=(1-X)*(1+X:S)⁻¹ := by
  have h := PowerSeries.inv_mul_cancel B (by rw [B0]; exact one_ne_zero)
  calc
    _ = B⁻¹*((1+X)*(1+X:S)⁻¹) := by
        rw [PowerSeries.mul_inv_cancel _ (by simp),mul_one]
    _ = _ := by rw [←mul_assoc,←cell_gf,←mul_assoc,h,one_mul]

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + (n+1)

def R (m : ℕ) : S :=
  B^tri m * ∏ j ∈ range m, ((B⁻¹)^(j+1)-1)

theorem advance (m : ℕ) : R (m+1) = R m * (1-B^(m+1)) := by
  have h : B^(m+1)*(B⁻¹)^(m+1)=1 := by
    rw [←mul_pow,PowerSeries.mul_inv_cancel _ (by rw [B0]; exact one_ne_zero),one_pow]
  have g : B^(m+1)*((B⁻¹)^(m+1)-1) = 1-B^(m+1) := by rw [mul_sub,h,mul_one]
  rw [R,R,tri,pow_add,prod_range_succ,←g]
  ring

theorem even (k : ℕ) : R (2*k) = P (2*k) := by
  induction k with
  | zero => simp [P,R,tri]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,advance,advance,ih,P,P,prod_range_succ,
      prod_range_succ]
    ring

def term (k : ℕ) : S :=
  B^((k+1)*(2*k+1))*∏ j ∈ range (2*k), ((B⁻¹)^(j+1)-1)

theorem recover (k : ℕ) : term k = P (2*k) + P (2*k+1) := by
  have h : tri (2*k)=k*(2*k+1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1)=2*k+1+1 by omega,tri,tri,ih]
      ring
  rw [pair,←even,R,h,term,show (k+1)*(2*k+1)=k*(2*k+1)+(2*k+1) by ring,pow_add]
  ring

theorem group (N : ℕ) :
    ∑ k ∈ range N, term k = ∑ m ∈ range (2*N), P m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,recover,show 2*(N+1)=2*N+1+1 by omega,
      sum_range_succ (n:=2*N+1),sum_range_succ (n:=2*N)]
    rw [add_assoc]

def count (d : ℕ) := ∑ m ∈ range (d+1), Fintype.card ((matrix m).objects d)

theorem matrix_zero (m d : ℕ) (h : d < m) :
    Fintype.card ((matrix m).objects d) = 0 := by
  have e := X_pow_dvd_iff.mp (min_degree m) d h
  rw [←matrices,gen,coeff_mk] at e
  exact_mod_cast e

theorem bala (d N : ℕ) (h : d < 2*N) :
    coeff d (∑ k ∈ range N, term k) = (count d:ℚ) := by
  rw [group,map_sum,count,Nat.cast_sum]
  symm
  calc
    _ = ∑ m ∈ range (d+1), coeff d (P m) := by
      apply sum_congr rfl
      intro m _
      rw [←matrices,gen,coeff_mk]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro m _ hm
      exact X_pow_dvd_iff.mp (min_degree m) d (by rw [mem_range] at hm; omega)

#print axioms signs
#print axioms generated
#print axioms matrices
#print axioms cell_gf
#print axioms plus
#print axioms minus
#print axioms matrix_zero
#print axioms bala
end FishburnRows
end
