/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A367872, F. Chapoton (Feb 22 2024), on square and hexagon dissections.
  Start from the displayed binomial formula. The quotient by n+1 is
  expressed without a single denominator, including n = 0.
-/
module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace HexagonQuotient

def center (n : ℕ) : ℤ := (5*n+2).choose n
def left (n : ℕ) : ℤ := if n=0 then 0 else ((5*n+2).choose (n-1):ℤ)
def right (n : ℕ) : ℤ := (5*n+2).choose (n+1)
def q (n : ℕ) := right n - center n - 12*left n

lemma lower (n : ℕ) : (4*n+3:ℤ)*left n = n*center n := by
  cases n with
  | zero => simp [left]
  | succ n =>
    have h := Nat.choose_succ_right_eq (5*(n+1)+2) n
    rw [show 5*(n+1)+2-n=4*(n+1)+3 by omega] at h
    have e := congrArg (Nat.cast : ℕ → ℤ) h
    rw [left,ite_eq_right (by omega),center,Nat.succ_sub_one]
    push_cast at e ⊢
    linear_combination -e

lemma upper (n : ℕ) : (n+1:ℤ)*right n = (4*n+2:ℤ)*center n := by
  have h := Nat.choose_succ_right_eq (5*n+2) n
  rw [show 5*n+2-n=4*n+2 by omega] at h
  have e := congrArg (Nat.cast : ℕ → ℤ) h
  rw [right,center]
  push_cast at e ⊢
  linear_combination e

/-- Adjacent binomial coefficients pay for both denominators. -/
theorem certificate (n : ℕ) :
    (4*n+3:ℤ)*(n+1)*q n = (n+3:ℤ)*center n := by
  rw [q]
  linear_combination (4*n+3:ℤ)*upper n - 12*(n+1:ℤ)*lower n

lemma nonnegative (n : ℕ) : 0 ≤ q n := by
  have h := certificate n
  have h0 : 0 ≤ (n+3:ℤ)*center n := by unfold center;positivity
  exact nonneg_of_mul_nonneg_right (h.symm ▸ h0 : 0 ≤ (4*n+3:ℤ)*(n+1)*q n) (by positivity)

def a (n : ℕ) := ((n+3)*(5*n+2).choose n)/(4*n+3)

theorem quotient (n : ℕ) : a n = (n+1)*(q n).toNat := by
  have e : (4*n+3)*((n+1)*(q n).toNat) = (n+3)*(5*n+2).choose n := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg (nonnegative n)]
    rw [← mul_assoc]
    exact certificate n
  rw [a,← e,Nat.mul_div_cancel_left _ (by omega)]

theorem exactDivision (n : ℕ) :
    (4*n+3)*a n = (n+3)*(5*n+2).choose n := by
  rw [quotient]
  apply Int.ofNat_inj.mp
  push_cast
  rw [Int.toNat_of_nonneg (nonnegative n),← mul_assoc]
  exact certificate n

theorem conjecture (n : ℕ) : n+1 ∣ a n := ⟨_,quotient n⟩

/-- General cancellation criterion for adjacent columns and any slope. -/
theorem general (m n t y : ℕ) (hm : n≤m) (ht : t*(n+1)=m+3)
    (h : (m-n+1)*y=(n+3)*m.choose n) : n+1 ∣ y := by
  have b := Nat.choose_succ_right_eq m n
  have e : (n+1)*(m.choose (n+1)+t*y) =
      (n+1)*(t*m.choose n) + (n+2)*y := by
    have t0 : m-n+n=m := Nat.sub_add_cancel hm
    nlinarith [congrArg (fun s : ℕ => s*y) ht,congrArg (fun s : ℕ => s*m.choose n) ht,
      congrArg (fun s : ℕ => s*m.choose n) t0,congrArg (fun s : ℕ => s*y) t0]
  have d : n+1 ∣ (n+2)*y := (Nat.dvd_add_right (dvd_mul_right (n+1) (t*m.choose n))).mp
      (e ▸ dvd_mul_right (n+1) (m.choose (n+1)+t*y))
  rw [show n+2=n+1+1 by omega,add_mul,one_mul] at d
  exact (Nat.dvd_add_right (dvd_mul_right (n+1) y)).mp d

#print axioms certificate
#print axioms exactDivision
#print axioms quotient
#print axioms conjecture
#print axioms general
end HexagonQuotient
end
