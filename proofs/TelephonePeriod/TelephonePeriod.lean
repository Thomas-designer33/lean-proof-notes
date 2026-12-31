/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A277614. Uniform eventual periods for weighted telephone numbers.
  The weight and the number of subscribers are kept separate until the end.
-/
module
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace TelephonePeriod
open Nat Finset

def term (c n j : ℕ) := n.choose (2*j) * (2*j-1)‼ * c^j
def M (c n : ℕ) := ∑ j ∈ range (n+1), term c n j
def a (n : ℕ) := M n n

theorem base (c n : ℕ) : term c n 0 = 1 := by simp [term]

theorem outside {n j : ℕ} (c : ℕ) (h : n < 2*j) : term c n j = 0 := by
  rw [term, choose_eq_zero_of_lt h, zero_mul, zero_mul]

theorem init (c : ℕ) : M c 0 = 1 ∧ M c 1 = 1 := by
  unfold M
  rw [sum_range_succ _ 1, outside c (by omega), add_zero]
  simp [base]

theorem pascal (c n j : ℕ) :
    term c (n+2) (j+1) = term c (n+1) (j+1) + (n+1)*c*term c n j := by
  unfold term
  rw [show 2*(j+1)-1=2*j+1 by omega, Nat.doubleFactorial_add_one,
    show 2*(j+1)=2*j+1+1 by omega, Nat.choose_succ_succ' (n+1) (2*j+1),
    pow_succ]
  have h := Nat.add_one_mul_choose_eq n (2*j)
  apply Nat.cast_injective (R:=ℤ)
  have z := congrArg (fun x : ℕ => (x:ℤ)) h
  push_cast at z ⊢
  linear_combination -(((2*j-1)‼ : ℤ) * (c:ℤ)^j * c) * z

theorem recM (c n : ℕ) : M c (n+2) = M c (n+1) + (n+1)*c*M c n := by
  unfold M
  rw [sum_range_succ' _ (n+2), sum_range_succ' (term c (n+1)) (n+1)]
  simp only [pascal, base, sum_add_distrib, ← mul_sum]
  rw [sum_range_succ (fun j => term c (n+1) (j+1)) (n+1),
    sum_range_succ (term c n) (n+1), outside c (by omega : n+1 < 2*(n+1+1)),
    outside c (by omega : n < 2*(n+1))]
  ring

theorem param {c d k : ℕ} (h : c ≡ d [MOD k]) (n : ℕ) : M c n ≡ M d n [MOD k] := by
  induction n using Nat.twoStepInduction with
  | zero => rw [(init c).1, (init d).1]
  | one => rw [(init c).2, (init d).2]
  | more n u v =>
    rw [recM, recM d]
    exact v.add ((h.mul_left _).mul u)

theorem shift (c k n : ℕ) : M c (k+n) ≡ M c k * M c n [MOD k] := by
  induction n using Nat.twoStepInduction with
  | zero => rw [add_zero, (init c).1, mul_one]
  | one =>
    rw [(init c).2, mul_one]
    cases k with
    | zero => rw [(init c).2, (init c).1]
    | succ k =>
      rw [recM]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  | more n u v =>
    rw [← add_assoc, recM, recM c n, mul_add, mul_left_comm (M c k) ((n+1)*c)]
    have w : k+n+1 ≡ n+1 [MOD k] := by rw [add_assoc, Nat.modulus_add_modEq_iff]
    exact v.add ((w.mul_right _).mul u)

theorem pairFactor (j : ℕ) :
    (2*(j+1)-1)‼ * 2^(j+1) = (2*(j+1)).descFactorial (j+1) := by
  have h := Nat.factorial_mul_descFactorial (show j+1 ≤ 2*(j+1) by omega)
  rw [show 2*(j+1)-(j+1)=j+1 by omega] at h
  apply Nat.eq_of_mul_eq_mul_left (factorial_pos (j+1))
  rw [h, show 2*(j+1)=2*j+1+1 by omega, factorial_eq_mul_doubleFactorial (2*j+1),
    show 2*j+1+1=2*(j+1) by omega, doubleFactorial_two_mul]
  rw [show 2*(j+1)-1=2*j+1 by omega]
  ring

theorem multiple (t k j : ℕ) : k ∣ term (2*t) k (j+1) := by
  cases k with
  | zero => rw [outside _ (by omega)]
  | succ k =>
    unfold term
    rw [mul_pow, mul_assoc, ← mul_assoc _ (2^(j+1)), pairFactor,
      show 2*(j+1)=2*j+1+1 by omega, Nat.succ_descFactorial_succ,
      ← mul_assoc, ← mul_assoc, ← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

theorem evenBlock (t k : ℕ) : M (2*t) k ≡ 1 [MOD k] := by
  rw [M, sum_range_succ', base, Nat.add_modEq_right_iff]
  exact dvd_sum fun j _ => multiple t k j

theorem periodOf (k n q : ℕ) (h : q ∣ k) (hc : ∃ t, n ≡ 2*t [MOD q]) :
    a (n+k) ≡ a n [MOD q] := by
  obtain ⟨t,ht⟩ := hc
  have b := (param ht k).trans ((evenBlock t k).of_dvd h)
  have w : n+k ≡ n [MOD q] := Nat.add_modEq_left_iff.mpr h
  unfold a
  have u := (param w (n+k))
  rw [add_comm n k] at u
  have z := (u.trans ((shift n k n).of_dvd h)).trans (b.mul_right (M n n))
  simpa only [one_mul, add_comm n k] using z

theorem oddPart {q : ℕ} (hq : Odd q) (k n : ℕ) (h : q ∣ k) :
    a (n+k) ≡ a n [MOD q] := by
  apply periodOf k n q h
  obtain ⟨b,hb⟩ := hq
  by_cases hn : 2 ∣ n
  · obtain ⟨j,rfl⟩ := hn
    exact ⟨j, Nat.ModEq.refl _⟩
  · refine ⟨(n+q)/2, ?_⟩
    rw [show 2*((n+q)/2) = n+q by omega, Nat.modEq_add_modulus_iff]

theorem four (c r : ℕ) :
    M c (r+4) = (1+(2*r+5)*c) * M c (r+1) +
      ((r+1)*c*(1+(r+3)*c)) * M c r := by
  rw [recM c (r+2), recM c (r+1), recM c r]
  ring

theorem tail {c : ℕ} (hc : Odd c) (e n : ℕ) (hn : 4*e ≤ n) : 2^e ∣ M c n := by
  induction e generalizing n with
  | zero => simp
  | succ e ih =>
    obtain ⟨r,rfl⟩ : ∃ r, n = r + 4 := ⟨n-4, by omega⟩
    rw [four, pow_succ']
    have ha : 2 ∣ 1+(2*r+5)*c := by
      obtain ⟨b,hb⟩ := hc
      rw [hb]
      refine ⟨2*r*b+r+5*b+3, by ring⟩
    have hb : 2 ∣ (r+1)*c*(1+(r+3)*c) := by
      let x := (r+1)*c
      rw [show (r+1)*c*(1+(r+3)*c) = x*(x+1)+2*(x*c) by unfold x; ring]
      exact dvd_add (even_iff_two_dvd.mp (Nat.even_mul_succ_self _)) (dvd_mul_right 2 _)
    exact dvd_add (mul_dvd_mul ha (ih (r+1) (by omega))) (mul_dvd_mul hb (ih r (by omega)))

theorem uniform {q : ℕ} (hq : Odd q) (e n : ℕ) (hn : 4*e ≤ n) :
    a (n+2^e*q) ≡ a n [MOD 2^e*q] := by
  by_cases h : 2 ∣ n
  · exact periodOf _ _ _ (dvd_refl _) (by obtain ⟨j,rfl⟩ := h; exact ⟨j,Nat.ModEq.refl _⟩)
  have on : Odd n := Nat.not_even_iff_odd.mp fun u => h u.two_dvd
  apply (Nat.modEq_and_modEq_iff_modEq_mul (hq.coprime_two_left.pow_left e)).mp
  refine ⟨?_, oddPart hq _ _ (dvd_mul_left _ _)⟩
  have hp : n+2^e*q ≡ n [MOD 2^e] := Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  exact ((param hp _).trans (tail on e _ (by omega)).modEq_zero_nat).trans
    (tail on e n hn).zero_modEq_nat

theorem Bala (k : ℕ) (hk : 0 < k) : ∃ N, ∀ n ≥ N, a (n+k) ≡ a n [MOD k] := by
  obtain ⟨e,q,hq,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  exact ⟨4*e,uniform hq e⟩

#print axioms recM
#print axioms shift
#print axioms evenBlock
#print axioms oddPart
#print axioms tail
#print axioms uniform
#print axioms Bala
end TelephonePeriod
end
