/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A273958. Eliminate the Catalan series in characteristic two.
  The only surviving positions of x*A(x) are twice powers of four.
-/
module
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace FourthPowers
open PowerSeries
abbrev K := ZMod 2
abbrev R := K⟦X⟧
abbrev Z := ℤ⟦X⟧
def red := PowerSeries.map (Int.castRingHom K)

theorem twice (f : R) : f+f = 0 := by
  have h : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have e : (2:R) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (C : K →+* R) h
  rw [← two_mul,e,zero_mul]

theorem square (f g : R) : (f+g)^2 = f^2+g^2 := by
  linear_combination twice (f*g)

theorem eliminate {B D : R} (h : B+B^2 = D^2) (u : D = X+D^2) :
    B+B^4 = X^2 := by
  have a := congrArg (fun f : R => f^2) h
  have b := congrArg (fun f : R => f^2) u
  change (B+B^2)^2 = (D^2)^2 at a
  change D^2 = (X+D^2)^2 at b
  rw [square] at a b
  linear_combination h + a + b - twice (B^2) + twice ((D^2)^2)

theorem reduce {A D : Z} (h : X*A+X^2*A^2 = D^2) (u : D = X+D^2) :
    red (X*A) + red (X*A)^4 = X^2 := by
  apply eliminate (D:=red D)
  · rw [← map_pow, mul_pow, ← map_add, h, map_pow]
  · have a := congrArg red u
    rwa [map_add, map_pow, show red X=X by simp [red]] at a

theorem frob (f : R) (n : ℕ) : coeff n (f^2) = if 2 ∣ n then coeff (n/2) f else 0 := by
  rw [← PowerSeries.map_frobenius_expand 2 (by omega), coeff_map, frobenius_def,
    ZMod.pow_card, coeff_expand]

theorem fourth (f : R) (n : ℕ) : coeff n (f^4) =
    if 4 ∣ n then coeff (n/4) f else 0 := by
  rw [show (4:ℕ)=2*2 by rfl, pow_mul, frob, frob]
  by_cases d : 2 ∣ n
  · rw [ite_eq_left d, Nat.div_div_eq_div_mul]
    simp only [show (2 ∣ n/2) ↔ (2*2 ∣ n) by omega]
  · rw [ite_eq_right d, ite_eq_right (by omega)]

variable {B : R} (h : B+B^4 = X^2)
include h

theorem coeffRule (n : ℕ) : coeff n B = (if n=2 then 1 else 0) +
    (if 4 ∣ n then coeff (n/4) B else 0) := by
  have a : B = X^2 + B^4 := by
    rw [← h, add_assoc, twice, add_zero]
  exact (congrArg (coeff n) a).trans (by rw [map_add, coeff_X_pow, fourth])

theorem hits (i : ℕ) : coeff (2*4^i) B = 1 := by
  induction i with
  | zero => rw [coeffRule h]; norm_num
  | succ j ih =>
    have t : 0 < (4:ℕ)^j := by positivity
    rw [coeffRule h, pow_succ, ← mul_assoc, ite_eq_right (by omega), zero_add,
      ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega), ih]

theorem misses (n : ℕ) (hn : 0 < n) (e : ∀ i : ℕ, n ≠ 2*4^i) : coeff n B = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeffRule h, ite_eq_right (by simpa using e 0), zero_add]
    split
    · apply ih _ (by omega) (by omega)
      intro j v
      apply e (j+1)
      rw [pow_succ,← mul_assoc,← v]
      omega
    · rfl

omit h in
theorem Hanna {A D : Z} (hA : X*A+X^2*A^2=D^2) (hD : D=X+D^2) (n : ℕ) :
    coeff n A % 2 = 1 ↔ ∃ i : ℕ, n = 2*4^i-1 := by
  have e := reduce hA hD
  have a : coeff n A % 2 = 1 ↔ coeff (n+1) (red (X*A)) = 1 := by
    rw [red, coeff_map, mul_comm X A, show (X:Z) = X^1 by rw [pow_one],
      coeff_mul_X_pow, Int.coe_castRingHom, ← Int.cast_one (R:=K), ZMod.intCast_eq_intCast_iff]
    rfl
  rw [a]
  constructor
  · intro u
    by_contra! k
    have d := misses e (n+1) (by omega) (fun i eq => k i (by omega))
    exact zero_ne_one (d.symm.trans u)
  · rintro ⟨i,rfl⟩
    have t : 0 < (4:ℕ)^i := by positivity
    rw [Nat.sub_add_cancel (by omega)]
    exact hits e _

#print axioms eliminate
#print axioms coeffRule
#print axioms hits
#print axioms misses
#print axioms Hanna
end FourthPowers
end
