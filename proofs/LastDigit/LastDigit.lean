/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A238740. An exact last digit for a terminating hypergeometric sum.
  A prime truncation and Fermat's identity replace residue tables.
-/
module
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace LastDigit
open Nat Finset

/-- Rising product, with the empty product equal to one. -/
def poch (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => poch x k * (x + k)

/-- The displayed normalization of the terminating hypergeometric series. -/
def value (n : ℕ) : ℚ :=
  ((n+2)! : ℚ)^2 * ((n+1)! : ℚ) / 4 *
    ∑ k ∈ range (n+1), (poch (-(n:ℚ)) k * (-1)^k) /
      (poch 2 k * poch 3 k ^ 2 * k !)

def term (n j : ℕ) : ℕ :=
  n.choose j * (n+1).descFactorial j * (n+2).descFactorial j ^ 2

def a (n : ℕ) : ℕ := ∑ j ∈ range (n+1), term n j

private theorem positivePoch (m k : ℕ) :
    poch ((m:ℚ)+1) k = ((m+k)! : ℚ) / m ! := by
  induction k with
  | zero => simp [poch, Nat.factorial_ne_zero]
  | succ k ih =>
    rw [poch, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    ring

private theorem negativePoch (n k : ℕ) (hk : k ≤ n) :
    poch (-(n:ℚ)) k * (-1)^k = (n.descFactorial k : ℚ) := by
  induction k with
  | zero => simp [poch]
  | succ k ih =>
    have h := Nat.le_of_succ_le hk
    rw [poch, pow_succ, descFactorial_succ, Nat.cast_mul, Nat.cast_sub h, ← ih h]
    ring

private theorem shift {n k : ℕ} (h : k ≤ n) (r : ℕ) :
    ((k+r)! : ℚ) * ((n+r).descFactorial (n-k) : ℚ) = ((n+r)! : ℚ) := by
  have e := factorial_mul_descFactorial (show n-k ≤ n+r by omega)
  rw [show n+r-(n-k)=k+r by omega] at e
  exact_mod_cast e

theorem integral (n : ℕ) : value n = a n := by
  unfold value a
  rw [mul_sum, Nat.cast_sum, ← sum_range_reflect (fun j => (term n j : ℚ))]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have p := positivePoch 1 k
  have q := positivePoch 2 k
  rw [Nat.add_comm 1 k] at p
  rw [Nat.add_comm 2 k] at q
  norm_num [Nat.factorial_one, Nat.factorial_two] at p q
  rw [negativePoch n k h, p, q, descFactorial_eq_factorial_mul_choose,
    Nat.add_sub_cancel, term, Nat.choose_symm h, ← shift h 1, ← shift h 2]
  push_cast
  have nz (i : ℕ) : (i ! : ℚ) ≠ 0 := by exact_mod_cast factorial_ne_zero i
  field_simp
  ring

/-- A prime p divides every positive-index term with j+2 at least p. -/
theorem cut {p n j : ℕ} (hp : Nat.Prime p) (hj : 0 < j) (hle : p ≤ j+2) :
    p ∣ term n j := by
  by_cases hb : p ≤ j
  · have f := dvd_trans (hp.dvd_factorial.mpr hb) (factorial_dvd_descFactorial (n+1) j)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right f _) _
  have key := dvd_trans (hp.dvd_factorial.mpr hle)
    (factorial_dvd_descFactorial (n+2) (j+2))
  suffices p ∣ j ! * term n j from
    (hp.dvd_mul.mp this).resolve_left (fun h => hb (hp.dvd_factorial.mp h))
  apply dvd_trans key
  rw [succ_descFactorial_succ, succ_descFactorial_succ,
    descFactorial_eq_factorial_mul_choose]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold term
  rw [succ_descFactorial_succ, succ_descFactorial_succ]
  refine ⟨n.descFactorial t * (n+2) * (n+1).descFactorial t ^ 2, ?_⟩
  ring

#print axioms integral
#print axioms cut

private theorem pad {n b : ℕ} (h : n < b) : a n = ∑ j ∈ range b, term n j := by
  rw [← sum_range_add_sum_Ico (term n) (show n+1 ≤ b from h)]
  have z : ∑ j ∈ Ico (n+1) b, term n j = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [term, choose_eq_zero_of_lt (show n < j from (mem_Ico.mp hj).1)]
  rw [z, add_zero]
  rfl

theorem truncate {p : ℕ} (hp : Nat.Prime p) (n b : ℕ) (hb : 0 < b) (h : p ≤ b+2) :
    (a n : ZMod p) = ∑ j ∈ range b, (term n j : ZMod p) := by
  rw [pad (show n < b+(n+1) by omega), Nat.cast_sum, sum_range_add]
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro j _
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (cut hp (by omega) (by omega))

theorem odd (n : ℕ) : a n % 2 = 1 := by
  have h := truncate Nat.prime_two n 1 (by norm_num) (by norm_num)
  simp [term] at h
  simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod] using congrArg ZMod.val h

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem five_zero : (5 : ZMod 5) = 0 := by
  simpa only [Nat.cast_ofNat] using ZMod.natCast_self 5

local instance : NeZero (2 : ZMod 5) := ⟨by
  rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
  norm_num⟩

private theorem polynomial (x : ZMod 5) :
    1 + x*(x+1)*(x+2)^2 + x*(x-1)/(2 : ZMod 5) * ((x+1)*x) * ((x+2)*(x+1))^2 =
      2*(x-1)^4-1 := by
  have hf := ZMod.pow_card x
  have z := five_zero
  field_simp
  linear_combination (x^3 + 6*x^2 + 12*x + 6) * hf + (-2*x^4 + 4*x^3 + 6*x) * z

theorem modFive (n : ℕ) : (a n : ZMod 5) = 2 * ((n:ZMod 5)-1)^4 - 1 := by
  have hp := Nat.prime_five
  rw [truncate hp n 3 (by norm_num) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, zero_add, term, choose_zero_right,
    descFactorial_zero, choose_one_right, descFactorial_one, one_mul, one_pow]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_two,
    Nat.cast_descFactorial_two, Nat.cast_choose_two]
  convert polynomial (n : ZMod 5) using 1
  ring

theorem last (n : ℕ) : a n % 10 = if n % 5 = 1 then 9 else 1 := by
  have o := odd n
  have f := modFive n
  have e : (n : ZMod 5) = 1 ↔ n % 5 = 1 := by
    rw [← Nat.cast_one (R := ZMod 5), ZMod.natCast_eq_natCast_iff]
    rfl
  split
  next h =>
    rw [e.mpr h] at f
    have eq : (a n : ZMod 5) = ((4:ℕ) : ZMod 5) := by
      rw [f]
      norm_num
      linear_combination -five_zero
    have u : a n % 5 = 4 := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
    omega
  next h =>
    have nz : (n : ZMod 5)-1 ≠ 0 := sub_ne_zero.mpr (mt e.mp h)
    have hf : ((n : ZMod 5)-1)^4 = 1 := ZMod.pow_card_sub_one_eq_one nz
    have eq : (a n : ZMod 5) = ((1:ℕ) : ZMod 5) := by rw [f,hf]; norm_num
    have u : a n % 5 = 1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
    omega

#print axioms truncate
#print axioms odd
#print axioms modFive
#print axioms last

/-- Swapping the factorial avoids division modulo a composite. -/
private theorem swap (x y j d : ℕ) :
    ((x.choose j : ℕ) : ZMod d) * (y.descFactorial j : ZMod d) =
      (x.descFactorial j : ZMod d) * (y.choose j : ZMod d) := by
  rw [descFactorial_eq_factorial_mul_choose, descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

theorem preserves {d m n : ℕ} (h : m ≡ n [MOD d]) : a m ≡ a n [MOD d] := by
  rw [← ZMod.natCast_eq_natCast_iff] at h ⊢
  rw [pad (show m < m+n+1 by omega), pad (show n < m+n+1 by omega),
    Nat.cast_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  clear hj
  have nextFall (x k : ℕ) : (x.descFactorial (k+1) : ZMod d) =
      ((x : ZMod d) - k) * (x.descFactorial k : ZMod d) := by
    rw [descFactorial_succ, Nat.cast_mul]
    rcases le_or_gt k x with hle | hlt
    · rw [Nat.cast_sub hle]
    · simp [descFactorial_of_lt hlt]
  have fall {x y : ℕ} (e : (x : ZMod d) = y) :
      (x.descFactorial j : ZMod d) = (y.descFactorial j : ZMod d) := by
    induction j with
    | zero => simp
    | succ k ih => rw [nextFall, nextFall, e, ih]
  have step (k : ℕ) : ((m+k : ℕ) : ZMod d) = ((n+k : ℕ) : ZMod d) := by
    rw [Nat.cast_add, Nat.cast_add, h]
  simp only [term, Nat.cast_mul, Nat.cast_pow]
  rw [swap m (m+1), fall h, ← swap n (m+1), fall (step 1), fall (step 2)]

/-- The same periods work on every tail. -/
theorem periods (N d : ℕ) :
    (∀ n ≥ N, a (n+d) % 10 = a n % 10) ↔ 5 ∣ d := by
  simp only [last]
  constructor
  · intro h
    specialize h (5*N+1) (by omega)
    rw [ite_eq_left (show (5*N+1)%5 = 1 by omega)] at h
    by_contra bad
    rw [ite_eq_right (show (5*N+1+d)%5 ≠ 1 by omega)] at h
    contradiction
  · intro h n _
    rw [show (n+d)%5 = n%5 by omega]

#print axioms preserves
#print axioms periods

end LastDigit
end
