/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Colin Barker's conjectures of April 24, 2016
  https://oeis.org/A272266 and https://oeis.org/A272267
  Index 0 in this file is term 1 of each union.
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace PolygonMerge

/-- Positive decagonal numbers, starting with 1. -/
def D (r : ℕ) := (r+1)*(4*r+1)
def S (r : ℕ) := 2*r*(r+1)+1
/-- Centered nonagonal numbers. -/
def E (r : ℕ) := 9*r*(r+1)/2+1

theorem evenE (r : ℕ) : E (2*r) = 9*r*(2*r+1)+1 := by
  unfold E
  rw [show 9*(2*r)*(2*r+1) = 9*r*(2*r+1)*2 by ring, Nat.mul_div_cancel _ (by omega)]

theorem oddE (r : ℕ) : E (2*r+1) = 9*(2*r+1)*(r+1)+1 := by
  unfold E
  rw [show 9*(2*r+1)*(2*r+1+1) = 9*(2*r+1)*(r+1)*2 by ring, Nat.mul_div_cancel _ (by omega)]

/-- Drop r whole blocks from the ordinary union. -/
def f : ℕ → ℕ → ℕ
  | r, 0 => D r
  | r, 1 => (2*r+2)^2
  | r, 2 => (2*r+3)^2
  | r, n+3 => f (r+1) n

/-- Drop r whole blocks from the centered union. -/
def g : ℕ → ℕ → ℕ
  | r, 0 => E (2*r)
  | r, 1 => S (3*r+1)
  | r, 2 => E (2*r+1)
  | r, 3 => S (3*r+2)
  | r, 4 => S (3*r+3)
  | r, n+5 => g (r+1) n

theorem increasingF (r : ℕ) : StrictMono (f r) := by
  apply strictMono_nat_of_lt_succ
  intro n
  fun_induction f r n <;> simp only [f,D] at * <;> first | assumption | (apply Nat.pow_lt_pow_left <;> omega) | nlinarith

theorem increasingG (r : ℕ) : StrictMono (g r) := by
  apply strictMono_nat_of_lt_succ
  intro n
  fun_induction g r n <;> simp only [g,S,evenE,oddE] at * <;> first | assumption | nlinarith

theorem insideF (r n : ℕ) : (∃ j, f r n = D j) ∨ (∃ j, f r n = (j+1)^2) := by
  fun_induction f r n with
  | case1 r => exact .inl ⟨r,rfl⟩
  | case2 r => exact .inr ⟨2*r+1,rfl⟩
  | case3 r => exact .inr ⟨2*r+2,rfl⟩
  | case4 _ _ ih => exact ih

theorem insideG (r n : ℕ) : (∃ j, g r n = E j) ∨ (∃ j, g r n = S j) := by
  fun_induction g r n with
  | case1 r => exact .inl ⟨2*r,rfl⟩
  | case2 r => exact .inr ⟨3*r+1,rfl⟩
  | case3 r => exact .inl ⟨2*r+1,rfl⟩
  | case4 r => exact .inr ⟨3*r+2,rfl⟩
  | case5 r => exact .inr ⟨3*r+3,rfl⟩
  | case6 _ _ ih => exact ih

theorem place {a : ℕ → ℕ → ℕ} {h : ℕ} (shift : ∀ r n, a r (n+h) = a (r+1) n)
    (j i : ℕ) : ∃ n, a 0 n = a j i := by
  suffices ∀ r, ∃ n, a r n = a (r+j) i by simpa using this 0
  intro r
  induction j generalizing r with
  | zero => exact ⟨i,rfl⟩
  | succ j ih =>
    obtain ⟨n,hn⟩ := ih (r+1)
    exact ⟨n+h, by rw [shift,hn,show r+1+j = r+j.succ by omega]⟩

theorem placeF : ∀ j i, ∃ n, f 0 n = f j i := @place f 3 (fun _ _ => rfl)
theorem placeG : ∀ j i, ∃ n, g 0 n = g j i := @place g 5 (fun _ _ => rfl)

theorem firstUnion (m : ℕ) : (∃ n, f 0 n = m) ↔
    (∃ j, m = D j) ∨ (∃ j, m = (j+1)^2) := by
  constructor
  · rintro ⟨n,rfl⟩
    exact insideF 0 n
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact placeF j 0
  cases j with
  | zero => exact ⟨0,rfl⟩
  | succ j =>
    obtain ⟨r,hr⟩ : ∃ r, j = 2*r ∨ j = 2*r+1 := ⟨j/2, by omega⟩
    rcases hr with rfl | rfl
    · exact placeF r 1
    · exact placeF r 2

theorem secondUnion (m : ℕ) : (∃ n, g 0 n = m) ↔
    (∃ j, m = E j) ∨ (∃ j, m = S j) := by
  constructor
  · rintro ⟨n,rfl⟩
    exact insideG 0 n
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · obtain ⟨r,hr⟩ : ∃ r, j = 2*r ∨ j = 2*r+1 := ⟨j/2, by omega⟩
    rcases hr with rfl | rfl
    · exact placeG r 0
    · exact placeG r 2
  cases j with
  | zero => exact ⟨0,rfl⟩
  | succ j =>
    obtain ⟨r,hr⟩ : ∃ r, j = 3*r ∨ j = 3*r+1 ∨ j = 3*r+2 := ⟨j/3, by omega⟩
    rcases hr with rfl | rfl | rfl
    · exact placeG r 1
    · exact placeG r 3
    · exact placeG r 4

theorem bendF (r n : ℕ) : f (r+2) n + f r n = 2*f (r+1) n + 8 := by
  fun_induction f r n <;> simp only [f,D] at * <;> first | assumption | ring

theorem bendG (r n : ℕ) : g (r+2) n + g r n = 2*g (r+1) n + 36 := by
  fun_induction g r n <;> simp only [g,S,evenE,oddE] at * <;> first | assumption | ring

/-- Subtract at two neighboring places. All signs are encoded by moving
    negative terms across the equality, so this even works over ℕ. -/
theorem recurrence {a : ℕ → ℕ} {h c : ℕ}
    (d : ∀ n, a (n+h+h) + a n = 2*a (n+h) + c) (n : ℕ) :
    a (n+h+h+1) + 2*a (n+h) + a (n+1) =
    a (n+h+h) + 2*a (n+h+1) + a n := by
  have e := d (n+1)
  rw [show n+1+h+h = n+h+h+1 by omega, show n+1+h = n+h+1 by omega] at e
  have := d n
  omega

abbrev a := f 0
abbrev b := g 0

theorem recA (n : ℕ) : a (n+7) + 2*a (n+3) + a (n+1) =
    a (n+6) + 2*a (n+4) + a n := @recurrence a 3 8 (bendF 0) n

theorem recB (n : ℕ) : b (n+11) + 2*b (n+5) + b (n+1) =
    b (n+10) + 2*b (n+6) + b n := @recurrence b 5 36 (bendG 0) n

open PowerSeries
abbrev R := PowerSeries ℤ
def gen (u : ℕ → ℕ) : R := PowerSeries.mk fun j => (u j : ℤ)

theorem pull (u : ℕ → ℕ) : gen u = C (u 0 : ℤ) + X * gen (fun i => u (i+1)) := by
  ext n
  cases n with
  | zero => simp only [gen,coeff_mk,map_add,coeff_zero_C,coeff_zero_X_mul,add_zero]
  | succ n => simp only [gen,coeff_mk,map_add,coeff_succ_C,coeff_succ_X_mul,zero_add]

def geom : R := gen (fun _ => 1)
theorem geom_eq : (1-X)*geom = 1 := by
  have h := pull (fun _ => 1)
  rw [Nat.cast_one, map_one] at h
  unfold geom
  linear_combination h

theorem block {u v w : ℕ → ℕ} {P Q t : R} {c : ℕ}
    (hu : gen u = P + t*gen v)
    (hv : gen v = Q + t*gen w)
    (hw : ∀ i, w i + u i = 2*v i + c) :
    (1-X)*(1-t)^2 * gen u = (1-X)*(P+t*(Q-2*P)) + (c : R)*t^2 := by
  have h : gen w + gen u = 2*gen v + (c : R)*geom := by
    ext n
    rw [map_add,map_add,two_mul,map_add,coeff_natCast_mul]
    simp only [geom,gen,coeff_mk,Nat.cast_one,mul_one]
    have e := congrArg (Nat.cast : ℕ → ℤ) (hw n)
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two_mul] using e
  linear_combination (1-X)*(1-2*t)*hu + (1-X)*t*hv + (1-X)*t^2*h + (c : R)*t^2*geom_eq

theorem three (u : ℕ → ℕ) : gen u =
    (u 0:R) + (u 1:R)*X + (u 2:R)*X^2 + X^3*gen (fun i => u (i+3)) := by
  rw [pull,pull,pull]
  simp only [map_natCast]
  ring

theorem five (u : ℕ → ℕ) : gen u =
    (u 0:R) + (u 1:R)*X + (u 2:R)*X^2 + (u 3:R)*X^3 + (u 4:R)*X^4 + X^5*gen (fun i => u (i+5)) := by
  rw [three,pull,pull]
  simp only [map_natCast]
  ring


/-- Both denominator identities hold in the formal power series ring
    over ℤ. X * gen puts the initial term at exponent 1. -/
theorem A272266 :
    (1-X)^3*(1+X+X^2)^2 * (X * gen a) = X*(1+3*X+5*X^2-X^3-X^5+X^6) := by
  have h := block (u:=f 0) (v:=f 1) (w:=f 2) (c:=8) (t:=X^3)
    (three (f 0)) (three (f 1)) (bendF 0)
  norm_num [f,D] at h
  unfold a
  linear_combination X*h

theorem A272267 :
    (1-X)^3*(1+X+X^2+X^3+X^4)^2 * (X * gen b) =
    X*(1+4*X+5*X^2+3*X^3+12*X^4+X^5+5*X^6+4*X^7+X^10) := by
  have h := block (u:=g 0) (v:=g 1) (w:=g 2) (c:=36) (t:=X^5)
    (five (g 0)) (five (g 1)) (bendG 0)
  norm_num [g,E,S] at h
  unfold b
  linear_combination X*h

theorem denominators :
    IsUnit ((1-X)^3*(1+X+X^2)^2 : R) ∧ IsUnit ((1-X)^3*(1+X+X^2+X^3+X^4)^2 : R) := by
  simp [PowerSeries.isUnit_iff_constantCoeff]

#print axioms increasingF
#print axioms increasingG
#print axioms firstUnion
#print axioms secondUnion
#print axioms recA
#print axioms recB
#print axioms A272266
#print axioms A272267
#print axioms denominators
end PolygonMerge
end

