/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Two arithmetic observations of F. Chapoton (OEIS A367872 and A185113).
  We start with the binomial formulas in those entries. No assumption about
  the enumeration of polygon dissections is used to prove the identities.
-/
module
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ChapotonBinomials

def top (t n : ℕ) := (t + 3) * n + t
def den (t n : ℕ) := (t + 2) * n + t + 1
def base (t n : ℕ) := (top t n).choose n
def upper (t n : ℕ) := (top t n + 1).choose (n + 1)
def left (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (top t (m + 1)).choose m

/-- The common formula, with parameter 2 for A367872 and 1 for A185113. -/
def value (t n : ℕ) := base t n * (n + t + 1) / den t n

theorem adjacent (t n : ℕ) : den t n * left t n = n * base t n := by
  cases n with
  | zero => simp [left]
  | succ m =>
    have ht : top t (m + 1) - m = den t (m + 1) := by
      unfold top den
      rw [show (t + 3) * (m + 1) + t = (t + 2) * (m + 1) + t + 1 + m by ring]
      exact Nat.add_sub_cancel _ _
    unfold base
    rw [left, mul_comm, mul_comm (m + 1), Nat.choose_succ_right_eq, ht]


private theorem balance (t n : ℕ) :
    base t n * (n + t + 1) + den t n * ((t + 1) * left t n) = den t n * base t n := by
  rw [mul_left_comm (den t n), adjacent]
  unfold den
  ring

/-- The denominator cancels exactly, including at n = 0. -/
theorem exact_value (t n : ℕ) :
    den t n * value t n = base t n * (n + t + 1) := by
  unfold value
  apply Nat.mul_div_cancel'
  rw [Nat.dvd_add_iff_left (dvd_mul_right (den t n) ((t + 1) * left t n)), balance]
  exact dvd_mul_right _ _

theorem value_add_left (t n : ℕ) :
    value t n + (t + 1) * left t n = base t n := by
  apply Nat.mul_left_cancel (show 0 < den t n from Nat.succ_pos _)
  rw [mul_add, exact_value, balance]

/-- Use the next row of Pascal's triangle to keep track of the factor of two. -/
theorem twice (t n : ℕ) :
    2 * value t n + (n + 1) * ((t + 1) * (t + 2) * base t n) =
    (n + 1) * (t * upper t n + 2 * ((t + 2) * value t n)) := by
  have hu : (top t n + 1) * base t n = upper t n * (n + 1) :=
    Nat.add_one_mul_choose_eq _ _
  have hd := exact_value t n
  unfold top at hu
  unfold den at hd
  have ht := congrArg (t * ·) hu
  linarith only [hd, ht]

theorem twice_dvd (t n : ℕ) : n + 1 ∣ 2 * value t n := by
  rw [Nat.dvd_add_iff_left (dvd_mul_right (n + 1) ((t + 1) * (t + 2) * base t n)), twice]
  exact dvd_mul_right _ _

/-- Pointwise obstruction to removing the two. -/
theorem divides_iff (t n : ℕ) :
    n + 1 ∣ value t n ↔ 2 ∣ t ∨ 2 ∣ upper t n := by
  have he : 2 ∣ (t + 1) * (t + 2) * base t n :=
    dvd_mul_of_dvd_left (Nat.two_dvd_mul_add_one (t + 1)) _
  have hc := (Nat.mul_dvd_mul_iff_left (Nat.succ_pos n)).mpr he
  rw [← Nat.mul_dvd_mul_iff_left (show 0 < 2 by omega), mul_comm 2 (n + 1),
    Nat.dvd_add_iff_left hc, twice, Nat.mul_dvd_mul_iff_left (Nat.succ_pos n),
    ← Nat.dvd_add_iff_left (dvd_mul_right 2 _), Nat.prime_two.dvd_mul]

theorem always_divides_iff (t : ℕ) :
    (∀ n, n + 1 ∣ value t n) ↔ 2 ∣ t := by
  constructor
  · intro h
    have h1 := h 1
    have eq := value_add_left t 1
    simp [left, base, top] at eq
    omega
  · exact fun ht n => (divides_iff t n).mpr (.inl ht)

/-- A367872 (Chapoton). -/
theorem square_hexagons (n : ℕ) :
    n + 1 ∣ (5 * n + 2).choose n * (n + 3) / (4 * n + 3) :=
  (divides_iff 2 n).mpr (.inl (dvd_refl _))


/-- The two low binary digits of the top are 01. Read both at once. -/
private theorem strip (n : ℕ) :
    base 1 n % 2 = 1 ↔ n % 4 < 2 ∧ n.choose (n / 4) % 2 = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 4 * n + 1) (k := n) (p := 2)
  have g := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n) (k := n / 2) (p := 2)
  rw [show (4 * n + 1) % 2 = 1 by omega, show (4 * n + 1) / 2 = 2 * n by omega,
    Nat.choose_eq_one_iff.mpr (show n % 2 = 0 ∨ 1 = n % 2 by omega), one_mul] at h
  rw [show 2 * n % 2 = 0 by omega, show 2 * n / 2 = n by omega,
    show n / 2 / 2 = n / 4 by omega] at g
  change (4 * n + 1).choose n % 2 = 1 ↔ _
  rw [show (4 * n + 1).choose n % 2 = _ from h.trans g]
  by_cases hl : n % 4 < 2
  · rw [show n / 2 % 2 = 0 by omega, Nat.choose_zero_right, one_mul, and_iff_right hl]
  · rw [Nat.choose_eq_zero_of_lt (show 0 < n / 2 % 2 by omega), zero_mul]
    simp [hl]

private theorem next_digit {n : ℕ} (hn : 0 < n) :
    base 1 n % 2 = 1 ↔ n % 4 = 1 ∧ base 1 (n / 4) % 2 = 1 := by
  have step (h : n % 4 = 1) : n.choose (n / 4) = base 1 (n / 4) :=
    congrArg (fun m : ℕ => m.choose (n / 4)) (show n = 4 * (n / 4) + 1 by omega)
  rw [strip]
  constructor
  · rintro ⟨h, hg⟩
    have h1 : n % 4 = 1 := by
      by_contra he
      have hx : n.choose (n / 4) = (4 * (n / 4)).choose (n / 4) :=
        congrArg (fun m : ℕ => m.choose (n / 4)) (show n = 4 * (n / 4) by omega)
      rw [hx, Nat.choose_mul_right (by omega)] at hg
      omega
    exact ⟨h1, step h1 ▸ hg⟩
  · rintro ⟨h, hg⟩
    exact ⟨by omega, (step h).symm ▸ hg⟩

theorem odd_power (n : ℕ) : base 1 n % 2 = 1 ↔ ∃ k : ℕ, 3 * n + 1 = 4 ^ k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    rw [next_digit (by omega), ih (n / 4) (by omega)]
    constructor
    · rintro ⟨hr, k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, ← hk]
      omega
    · rintro ⟨k, hk⟩
      cases k with
      | zero => rw [pow_zero] at hk; omega
      | succ k =>
        rw [pow_succ] at hk
        exact ⟨by omega, k, by omega⟩

/-- A185113 has precisely the odd terms at indices in A002450, including the empty repunit 0. -/
theorem triangle_pentagons (n : ℕ) :
    ((4 * n + 1).choose n * (n + 2) / (3 * n + 2)) % 2 = 1 ↔
      ∃ k : ℕ, n = (4 ^ k - 1) / 3 := by
  have hr := value_add_left 1 n
  change value 1 n % 2 = 1 ↔ _
  rw [show value 1 n % 2 = base 1 n % 2 by omega, odd_power]
  have hm (k : ℕ) : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; simp
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := hm k
    generalize 4 ^ k = p at *
    omega

#print axioms exact_value
#print axioms value_add_left
#print axioms twice
#print axioms twice_dvd
#print axioms divides_iff
#print axioms always_divides_iff
#print axioms square_hexagons
#print axioms odd_power
#print axioms triangle_pentagons

end ChapotonBinomials
end
