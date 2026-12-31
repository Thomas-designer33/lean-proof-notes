/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Leo Hennig's observation in OEIS A394710, 2 May 2026.
  The sum in the comment uses the first power at every proper divisor.
  We prove a sharp upper bound and find the equality case.
-/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Nat Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
namespace ProperTau

def d := ζ * ζ
def T := ζ * d
def S (n : ℕ) := ∑ k ∈ n.properDivisors, k.divisors.card

theorem tau (n : ℕ) : d n = n.divisors.card := by
  rw [d,zeta_mul_apply]
  calc
    _ = ∑ _k ∈ n.divisors, 1 := sum_congr rfl fun _ hk =>
      zeta_apply_ne (pos_of_mem_divisors hk).ne'
    _ = _ := by simp

theorem total {n : ℕ} (hn : n ≠ 0) : T n = d n + S n := by
  rw [T,zeta_mul_apply,← insert_self_properDivisors hn,sum_insert self_notMem_properDivisors]
  simp only [S,tau]

lemma dm : IsMultiplicative d := isMultiplicative_zeta.mul isMultiplicative_zeta
lemma tm : IsMultiplicative T := isMultiplicative_zeta.mul dm

lemma dp {p : ℕ} (hp : Nat.Prime p) (e : ℕ) : d (p^e) = e+1 := by
  rw [tau,divisors_prime_pow hp,card_map,card_range]

lemma tp {p : ℕ} (hp : Nat.Prime p) (e : ℕ) : 2*T (p^e) = (e+1)*(e+2) := by
  rw [T,zeta_mul_apply,sum_divisors_prime_pow hp]
  simp only [dp hp]
  induction e with
  | zero => simp
  | succ e ih => rw [sum_range_succ,Nat.mul_add,ih];ring

lemma growth {p : ℕ} (hp : Nat.Prime p) (e : ℕ) (he : 1 ≤ e) :
    T (p^(e+1)) ≤ 2*T (p^e) := by
  nlinarith [tp hp e,tp hp (e+1),Nat.mul_le_mul_right e he]

lemma two (e : ℕ) : 2*T (2^e) ≤ 3*2^e := by
  cases e with
  | zero => rw [tp prime_two];norm_num
  | succ e =>
    induction e with
    | zero => rw [tp prime_two];norm_num
    | succ e ih =>
      have h := growth prime_two (e+1) (by omega)
      rw [pow_succ 2 (e+1)] at h ⊢
      omega

/-- Only 1 and 3 escape a factor 2/3 on the odd part. -/
lemma oddPart (m : ℕ) (hm : ¬2 ∣ m) : m=1 ∨ m=3 ∨ 3*T m ≤ 2*m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact False.elim (hm (dvd_zero 2))
  | one => exact .inl rfl
  | prime_pow p e hp he =>
    have h2 : p ≠ 2 := by rintro rfl; exact hm (dvd_pow_self _ he.ne')
    have p3 : 3 ≤ p := by have := hp.two_le;omega
    right
    by_cases h : e=1
    · subst e
      rw [pow_one]
      have t := tp hp 1
      rw [pow_one] at t
      obtain ⟨k,hk⟩ := hp.odd_of_ne_two h2
      omega
    right
    have ee : 2 ≤ e := by omega
    induction e, ee using Nat.le_induction with
    | base =>
      have t := tp hp 2
      nlinarith [Nat.mul_le_mul p3 p3]
    | succ e ee ih =>
      have hp2 := growth hp e (by omega)
      have b := ih (by omega) (fun hd => hm (by rw [pow_succ];exact dvd_mul_of_dvd_left hd _)) (by omega)
      have g := Nat.mul_le_mul_left (p^e) p3
      rw [pow_succ p e] at hp2 ⊢
      nlinarith
  | coprime u v hu hv cop iu iv =>
    specialize iu (fun h => hm (dvd_mul_of_dvd_left h _))
    specialize iv (fun h => hm (dvd_mul_of_dvd_right h _))
    have lu : T u ≤ u := by
      rcases iu with h|h|h
      · omega
      · rw [h];have e := tp prime_three 1; rw [pow_one] at e;omega
      · omega
    have lv : T v ≤ v := by
      rcases iv with h|h|h
      · omega
      · rw [h];have e := tp prime_three 1;rw [pow_one] at e;omega
      · omega
    right;right
    rw [tm.map_mul_of_coprime cop]
    have h : 3*T u ≤ 2*u ∨ 3*T v ≤ 2*v := by
      by_contra! hn
      have x : u=3 := by omega
      have y : v=3 := by omega
      rw [x,y] at cop
      norm_num [Nat.Coprime] at cop
    rcases h with h|h
    · nlinarith [Nat.mul_le_mul h lv]
    · nlinarith [Nat.mul_le_mul lu h]

/-- After scaling by the appropriate power of 2, the only peak is e = 2. -/
lemma peak (e : ℕ) :
    3*(e+1)*(e+2) ≤ 6*2^e+4*(e+1) ∧
    (3*(e+1)*(e+2) = 6*2^e+4*(e+1) ↔ e = 2) := by
  suffices h : ∀ j : ℕ, 3*(j+2+1)*(j+2+2) ≤ 6*2^(j+2)+4*(j+2+1) ∧
      (3*(j+2+1)*(j+2+2) = 6*2^(j+2)+4*(j+2+1) ↔ j+2=2) by
    cases e with
    | zero => norm_num
    | succ e =>
      cases e with
      | zero => norm_num
      | succ e => exact h e
  intro j
  induction j with
  | zero => norm_num
  | succ j ih =>
    have w := ih.1
    have q : 3*(j+1+2+1)*(j+1+2+2) < 6*2^(j+1+2)+4*(j+1+2+1) := by
      rw [show j+1+2=j+2+1 by omega,pow_succ 2 (j+2)]
      nlinarith
    exact ⟨q.le,iff_of_false q.ne (by omega)⟩

theorem sharp {n : ℕ} (hn : 0<n) : S n ≤ n ∧ (S n = n ↔ n=12) := by
  obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by omega)
  have cop := (prime_two.coprime_iff_not_dvd.mpr hm).pow_left e
  have h := total hn.ne'
  have de := dp prime_two e
  have te := tp prime_two e
  have pk := peak e
  have hd : 0 < d (2^e*m) := by
    rw [tau]
    exact card_pos.mpr ⟨_,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩
  have key : S (2^e*m) ≤ 2^e*m ∧ (S (2^e*m) = 2^e*m → 2^e*m=12) := by
    rcases oddPart m hm with rfl|rfl|hm'
    · rw [mul_one] at h ⊢
      have lt : S (2^e) < 2^e := by nlinarith [pk.1]
      exact ⟨lt.le,fun eq => False.elim (lt.ne eq)⟩
    · rw [tm.map_mul_of_coprime cop,dm.map_mul_of_coprime cop,de] at h
      have u := dp prime_three 1
      have v := tp prime_three 1
      rw [pow_one] at u v
      rw [u,show T 3=3 by omega] at h
      constructor
      · nlinarith [pk.1]
      intro eq
      have he := pk.2.mp (by nlinarith)
      rw [he];norm_num
    · rw [tm.map_mul_of_coprime cop] at h
      have lt : S (2^e*m) < 2^e*m := by nlinarith [Nat.mul_le_mul (two e) hm']
      exact ⟨lt.le,fun eq => False.elim (lt.ne eq)⟩
  refine ⟨key.1,key.2,?_⟩
  intro he
  rw [he]
  have c : Nat.Coprime (2^2) 3 := by norm_num [Nat.Coprime]
  have t := total (show 2^2*3 ≠ 0 by norm_num)
  rw [tm.map_mul_of_coprime c,dm.map_mul_of_coprime c,dp prime_two] at t
  have u := dp prime_three 1
  have v := tp prime_three 1
  rw [pow_one] at u v
  have w := tp prime_two 2
  rw [u] at t
  rw [show T 3=3 by omega,show T (2^2) = 6 by omega] at t
  change S (2^2*3) = _
  omega

#print axioms oddPart
#print axioms peak
#print axioms sharp
end ProperTau
end
