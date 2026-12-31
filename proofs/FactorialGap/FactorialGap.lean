/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A230032. An infinite family of terms not divisible by three.
  The only large numbers enter through Lucas primality certificates.
-/
module
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace FactorialGap
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Repeated squaring. The first input after n and a is the bit budget. -/
def residue (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | k+1, e => ((residue n a k (e/2))^2 * a^(e%2)) % n

theorem residue_spec (n a k e : ℕ) (hk : e < 2^k) :
    (residue n a k e : ZMod n) = (a:ZMod n)^e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using hk
    rw [this, residue, ZMod.natCast_mod, Nat.cast_one, pow_zero]
  | succ k ih =>
    rw [pow_succ] at hk
    rw [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih _ (by omega), ← pow_mul, ← pow_add, Nat.div_add_mod' _ _]

/-- For each prime factor of n-1 the certificate supplies a nontrivial
residue. The order criterion then proves primality. -/
def Covers (n a k d : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ d → residue n a k ((n-1)/q) ≠ 1

private theorem atom {n a k p : ℕ} (hp : p.Prime)
    (h : residue n a k ((n-1)/p) ≠ 1) (r : ℕ) : Covers n a k (p^r) := by
  intro q hq hq'
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq')
  exact this.symm ▸ h

private theorem combine {n a k s t : ℕ} (hs : Covers n a k s) (ht : Covers n a k t) :
    Covers n a k (s*t) := fun q hq hd =>
  (hq.dvd_mul.mp hd).elim (hs q hq) (ht q hq)

private theorem certify {n a k d : ℕ} (hn : 1 < n) (hk : n-1 < 2^k)
    (h₁ : residue n a k (n-1) = 1) (he : d=n-1) (h : Covers n a k d) : n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · rw [← residue_spec n a k _ hk, h₁, Nat.cast_one]
  · intro q hq hd hh
    rw [← residue_spec n a k _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)] at hh
    apply h q hq (he.symm ▸ hd)
    have : NeZero n := ⟨by omega⟩
    have hw := congrArg ZMod.val hh
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] at hw
    have hmod (k e : ℕ) : residue n a k e % n = residue n a k e := by
      cases k <;> simp only [residue, Nat.mod_mod]
    rwa [hmod] at hw

#print axioms residue_spec

private theorem nonunit {x : ℕ} (y : ℕ) (he : x=y) (hy : y ≠ 1) : x ≠ 1 :=
  he.symm ▸ hy

/- The Lucas certificates are arranged so that every new factor
   certificate refers only to smaller primes already proved. -/
section Certificates
set_option maxRecDepth 8192

private theorem prime5 : Nat.Prime 5 := by
  refine certify (a := 3) (k := 3) (d := 2^2)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (atom Nat.prime_two (nonunit 4 rfl (by norm_num)) 2)

private theorem prime11 : Nat.Prime 11 := by
  refine certify (a := 2) (k := 4) (d := 2^1 * 5^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (atom Nat.prime_two (nonunit 10 rfl (by norm_num)) 1)
      (atom prime5 (nonunit 4 rfl (by norm_num)) 1))

private theorem prime23 : Nat.Prime 23 := by
  refine certify (a := 21) (k := 5) (d := 2^1 * 11^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (atom Nat.prime_two (nonunit 22 rfl (by norm_num)) 1)
      (atom prime11 (nonunit 4 rfl (by norm_num)) 1))

private theorem prime3 : Nat.Prime 3 := by
  refine certify (a := 2) (k := 2) (d := 2^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (atom Nat.prime_two (nonunit 2 rfl (by norm_num)) 1)

private theorem prime7 : Nat.Prime 7 := by
  refine certify (a := 5) (k := 3) (d := 2^1 * 3^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (atom Nat.prime_two (nonunit 6 rfl (by norm_num)) 1)
      (atom prime3 (nonunit 4 rfl (by norm_num)) 1))

private theorem prime13 : Nat.Prime 13 := by
  refine certify (a := 2) (k := 4) (d := 2^2 * 3^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (atom Nat.prime_two (nonunit 12 rfl (by norm_num)) 2)
      (atom prime3 (nonunit 3 rfl (by norm_num)) 1))

private theorem prime641 : Nat.Prime 641 := by
  refine certify (a := 76) (k := 10) (d := 2^7 * 5^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (atom Nat.prime_two (nonunit 640 rfl (by norm_num)) 7)
      (atom prime5 (nonunit 531 rfl (by norm_num)) 1))

private theorem prime13999441 : Nat.Prime 13999441 := by
  refine certify (a := 5845192) (k := 24) (d := 2^4 * 3^1 * 5^1 * 7^1 * 13^1 * 641^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (combine (combine (combine (combine (atom Nat.prime_two (nonunit 13999440 rfl (by norm_num)) 4)
      (atom prime3 (nonunit 11727246 rfl (by norm_num)) 1))
      (atom prime5 (nonunit 13431738 rfl (by norm_num)) 1))
      (atom prime7 (nonunit 12429794 rfl (by norm_num)) 1))
      (atom prime13 (nonunit 6658150 rfl (by norm_num)) 1))
      (atom prime641 (nonunit 12258114 rfl (by norm_num)) 1))

private theorem prime6439742861 : Nat.Prime 6439742861 := by
  refine certify (a := 290473068) (k := 33) (d := 2^2 * 5^1 * 23^1 * 13999441^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (combine (combine (atom Nat.prime_two (nonunit 6439742860 rfl (by norm_num)) 2)
      (atom prime5 (nonunit 5258990575 rfl (by norm_num)) 1))
      (atom prime23 (nonunit 590867542 rfl (by norm_num)) 1))
      (atom prime13999441 (nonunit 1463669376 rfl (by norm_num)) 1))

private theorem prime127 : Nat.Prime 127 := by
  refine certify (a := 56) (k := 7) (d := 2^1 * 3^2 * 7^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (combine (atom Nat.prime_two (nonunit 126 rfl (by norm_num)) 1)
      (atom prime3 (nonunit 107 rfl (by norm_num)) 2))
      (atom prime7 (nonunit 16 rfl (by norm_num)) 1))

private theorem prime19 : Nat.Prime 19 := by
  refine certify (a := 10) (k := 5) (d := 2^1 * 3^2)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (atom Nat.prime_two (nonunit 18 rfl (by norm_num)) 1)
      (atom prime3 (nonunit 11 rfl (by norm_num)) 2))

private theorem prime761 : Nat.Prime 761 := by
  refine certify (a := 630) (k := 10) (d := 2^3 * 5^1 * 19^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (combine (atom Nat.prime_two (nonunit 760 rfl (by norm_num)) 3)
      (atom prime5 (nonunit 602 rfl (by norm_num)) 1))
      (atom prime19 (nonunit 232 rfl (by norm_num)) 1))

private theorem prime1483 : Nat.Prime 1483 := by
  refine certify (a := 285) (k := 11) (d := 2^1 * 3^1 * 13^1 * 19^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (combine (combine (atom Nat.prime_two (nonunit 1482 rfl (by norm_num)) 1)
      (atom prime3 (nonunit 1444 rfl (by norm_num)) 1))
      (atom prime13 (nonunit 737 rfl (by norm_num)) 1))
      (atom prime19 (nonunit 1438 rfl (by norm_num)) 1))

private theorem prime22571261 : Nat.Prime 22571261 := by
  refine certify (a := 8161232) (k := 25) (d := 2^2 * 5^1 * 761^1 * 1483^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (combine (combine (atom Nat.prime_two (nonunit 22571260 rfl (by norm_num)) 2)
      (atom prime5 (nonunit 8896984 rfl (by norm_num)) 1))
      (atom prime761 (nonunit 18605515 rfl (by norm_num)) 1))
      (atom prime1483 (nonunit 2994918 rfl (by norm_num)) 1))

private theorem prime53 : Nat.Prime 53 := by
  refine certify (a := 22) (k := 6) (d := 2^2 * 13^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (atom Nat.prime_two (nonunit 52 rfl (by norm_num)) 2)
      (atom prime13 (nonunit 49 rfl (by norm_num)) 1))

private theorem prime107 : Nat.Prime 107 := by
  refine certify (a := 17) (k := 7) (d := 2^1 * 53^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (atom Nat.prime_two (nonunit 106 rfl (by norm_num)) 1)
      (atom prime53 (nonunit 75 rfl (by norm_num)) 1))

private theorem prime17 : Nat.Prime 17 := by
  refine certify (a := 14) (k := 5) (d := 2^4)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (atom Nat.prime_two (nonunit 16 rfl (by norm_num)) 4)

private theorem prime647 : Nat.Prime 647 := by
  refine certify (a := 421) (k := 10) (d := 2^1 * 17^1 * 19^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (combine (atom Nat.prime_two (nonunit 646 rfl (by norm_num)) 1)
      (atom prime17 (nonunit 221 rfl (by norm_num)) 1))
      (atom prime19 (nonunit 279 rfl (by norm_num)) 1))

private theorem prime43 : Nat.Prime 43 := by
  refine certify (a := 34) (k := 6) (d := 2^1 * 3^1 * 7^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (combine (atom Nat.prime_two (nonunit 42 rfl (by norm_num)) 1)
      (atom prime3 (nonunit 6 rfl (by norm_num)) 1))
      (atom prime7 (nonunit 4 rfl (by norm_num)) 1))

private theorem prime163 : Nat.Prime 163 := by
  refine certify (a := 79) (k := 8) (d := 2^1 * 3^4)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (atom Nat.prime_two (nonunit 162 rfl (by norm_num)) 1)
      (atom prime3 (nonunit 58 rfl (by norm_num)) 4))

private theorem prime653 : Nat.Prime 653 := by
  refine certify (a := 538) (k := 10) (d := 2^2 * 163^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (atom Nat.prime_two (nonunit 652 rfl (by norm_num)) 2)
      (atom prime163 (nonunit 452 rfl (by norm_num)) 1))

private theorem prime1235477 : Nat.Prime 1235477 := by
  refine certify (a := 989908) (k := 21) (d := 2^2 * 11^1 * 43^1 * 653^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (combine (combine (atom Nat.prime_two (nonunit 1235476 rfl (by norm_num)) 2)
      (atom prime11 (nonunit 1086595 rfl (by norm_num)) 1))
      (atom prime43 (nonunit 1172060 rfl (by norm_num)) 1))
      (atom prime653 (nonunit 434326 rfl (by norm_num)) 1))

private theorem prime171061674467 : Nat.Prime 171061674467 := by
  refine certify (a := 122462852935) (k := 38) (d := 2^1 * 107^1 * 647^1 * 1235477^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (combine (combine (atom Nat.prime_two (nonunit 171061674466 rfl (by norm_num)) 1)
      (atom prime107 (nonunit 20650390477 rfl (by norm_num)) 1))
      (atom prime647 (nonunit 76267229996 rfl (by norm_num)) 1))
      (atom prime1235477 (nonunit 19209545554 rfl (by norm_num)) 1))

private theorem prime20594988459756689859259 : Nat.Prime 20594988459756689859259 := by
  refine certify (a := 3891245547912217015252) (k := 75) (d := 2^1 * 3^1 * 7^1 * 127^1 * 22571261^1 * 171061674467^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (combine (combine (combine (combine (atom Nat.prime_two (nonunit 20594988459756689859258 rfl (by norm_num)) 1)
      (atom prime3 (nonunit 7269474557185990705815 rfl (by norm_num)) 1))
      (atom prime7 (nonunit 7980648125710476327729 rfl (by norm_num)) 1))
      (atom prime127 (nonunit 11168763774497309409368 rfl (by norm_num)) 1))
      (atom prime22571261 (nonunit 8086161544687082110214 rfl (by norm_num)) 1))
      (atom prime171061674467 (nonunit 14017425038346535634639 rfl (by norm_num)) 1))

private theorem prime265252859812191058636308479999999 : Nat.Prime 265252859812191058636308479999999 := by
  refine certify (a := 84891839256103425163478595842658) (k := 108) (d := 2^1 * 6439742861^1 * 20594988459756689859259^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (combine (atom Nat.prime_two (nonunit 265252859812191058636308479999998 rfl (by norm_num)) 1)
      (atom prime6439742861 (nonunit 181833677908548969098732777958241 rfl (by norm_num)) 1))
      (atom prime20594988459756689859259 (nonunit 8430160828556355751132878553133 rfl (by norm_num)) 1))

private theorem prime29 : Nat.Prime 29 := by
  refine certify (a := 10) (k := 5) (d := 2^2 * 7^1)
    (by norm_num) (by norm_num) rfl rfl ?_
  exact (combine (atom Nat.prime_two (nonunit 28 rfl (by norm_num)) 2)
      (atom prime7 (nonunit 24 rfl (by norm_num)) 1))

end Certificates

/-- Adding factors to a modulus cannot increase its totient ratio. -/
theorem totient_bound (m n : ℕ) : (m*n).totient ≤ m*n.totient := by
  induction m using Nat.recOnMul generalizing n with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases h : p ∣ n
    · exact (Nat.totient_mul_of_dvd h).le
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)
  | mul a b ha hb =>
    rw [mul_assoc, mul_assoc]
    exact (ha _).trans (Nat.mul_le_mul_left _ (hb _))

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
  simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp

private theorem sigma_step {p : ℕ} (hp : p.Prime) (m : ℕ) :
    σ 1 (p^(m+1)) = σ 1 (p^m) + p^(m+1) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ]

private theorem sigma_geom {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p-1)*σ 1 (p^m) + 1 = p^(m+1) := by
  induction m with
  | zero => simp [Nat.sub_add_cancel hp.one_le]
  | succ m ih =>
    rw [sigma_step hp, mul_add, add_right_comm, ih, pow_succ _ (m+1)]
    have he := Nat.sub_add_cancel hp.one_le
    nlinarith only [congrArg (p^(m+1) * ·) he]

/-- Pair consecutive powers. The multiplier contains only the even powers. -/
theorem paired {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ h : ℕ, h ≤ σ 1 (p^(2*k)) ∧ σ 1 (p^(2*k+1)) = h*(p+1) := by
  induction k with
  | zero =>
    refine ⟨1, ?_, ?_⟩ <;> simp [sigma_prime hp]
  | succ k ih =>
    obtain ⟨h, hh, he⟩ := ih
    rw [show 2*(k+1)=2*k+1+1 by omega]
    refine ⟨h + p^(2*k+1+1), ?_, ?_⟩
    · rw [sigma_step hp (2*k+1), sigma_step hp (2*k)]
      omega
    · rw [sigma_step hp (2*k+1+1), sigma_step hp (2*k+1), he]
      ring

def term (n : ℕ) : Prop := (σ 1 n).totient + σ 1 n.totient < n

/-- A sufficient condition involving only p-1 and p+1 gives a whole
family of strict inequalities, including the exponent one. -/
theorem all_odd {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : (3*(p+1)).totient + σ 1 (p-1) ≤ 2*(p-1)) (k : ℕ) :
    term (2*p^(2*k+1)) := by
  obtain ⟨w, hw, he⟩ := paired hp k
  have hcop := (Nat.coprime_two_left.mpr ho).pow_right (2*k+1)
  have hc := ((Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right _)).pow_left (2*k)
  have hs : σ 1 (2*p^(2*k+1)) = w*(3*(p+1)) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop.gcd_eq_one, he, sigma_prime Nat.prime_two]
    ring
  have ht : σ 1 (2*p^(2*k+1)).totient = σ 1 (p^(2*k))*σ 1 (p-1) := by
    rw [Nat.totient_two_mul_of_odd (Nat.coprime_two_left.mp hcop),
      Nat.totient_prime_pow_succ hp, isMultiplicative_sigma.map_mul_of_coprime hc.gcd_eq_one]
  unfold term
  rw [hs, ht]
  calc
    _ ≤ σ 1 (p^(2*k))*(3*(p+1)).totient + σ 1 (p^(2*k))*σ 1 (p-1) :=
      Nat.add_le_add_right ((totient_bound _ _).trans (Nat.mul_le_mul_right _ hw)) _
    _ ≤ σ 1 (p^(2*k))*(2*(p-1)) := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
    _ < _ := by nlinarith only [sigma_geom hp (2*k)]

#print axioms all_odd

/-- The known factorial prime 30! - 1. -/
def P : ℕ := 265252859812191058636308479999999

theorem factorial : P+1 = Nat.factorial 30 := by rfl

theorem large_prime : Nat.Prime P := prime265252859812191058636308479999999

theorem totient_value :
    (3*(P+1)).totient = 125687857881561006593802240000000 := by
  rw [show 3*(P+1) = 2^26*3^15*5^7*7^4*11^2*13^2*17*19*23*29 by rfl]
  rw [Nat.totient_mul (m := 2^26*3^15*5^7*7^4*11^2*13^2*17*19*23) (n := 29) (by norm_num [Nat.Coprime])]
  rw [Nat.totient_mul (m := 2^26*3^15*5^7*7^4*11^2*13^2*17*19) (n := 23) (by norm_num [Nat.Coprime])]
  rw [Nat.totient_mul (m := 2^26*3^15*5^7*7^4*11^2*13^2*17) (n := 19) (by norm_num [Nat.Coprime])]
  rw [Nat.totient_mul (m := 2^26*3^15*5^7*7^4*11^2*13^2) (n := 17) (by norm_num [Nat.Coprime])]
  rw [Nat.totient_mul (m := 2^26*3^15*5^7*7^4*11^2) (n := 13^2) (by norm_num [Nat.Coprime])]
  rw [Nat.totient_mul (m := 2^26*3^15*5^7*7^4) (n := 11^2) (by norm_num [Nat.Coprime])]
  rw [Nat.totient_mul (m := 2^26*3^15*5^7) (n := 7^4) (by norm_num [Nat.Coprime])]
  rw [Nat.totient_mul (m := 2^26*3^15) (n := 5^7) (by norm_num [Nat.Coprime])]
  rw [Nat.totient_mul (m := 2^26) (n := 3^15) (by norm_num [Nat.Coprime])]
  rw [Nat.totient_prime_pow Nat.prime_two (n := 26) (by norm_num),
    Nat.totient_prime_pow prime3 (n := 15) (by norm_num),
    Nat.totient_prime_pow prime5 (n := 7) (by norm_num),
    Nat.totient_prime_pow prime7 (n := 4) (by norm_num),
    Nat.totient_prime_pow prime11 (n := 2) (by norm_num),
    Nat.totient_prime_pow prime13 (n := 2) (by norm_num),
    Nat.totient_prime prime17,
    Nat.totient_prime prime19,
    Nat.totient_prime prime23,
    Nat.totient_prime prime29]
  rfl

private theorem sigma_triple {a b m v : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (h₂ : Nat.Coprime 2 (a*b)) (h₁ : Nat.Coprime a b)
    (he : m=2*(a*b)) (hv : 3*((a+1)*(b+1))=v) : σ 1 m = v := by
  rw [he, isMultiplicative_sigma.map_mul_of_coprime h₂.gcd_eq_one,
    isMultiplicative_sigma.map_mul_of_coprime h₁.gcd_eq_one,
    sigma_prime Nat.prime_two, sigma_prime ha, sigma_prime hb]
  exact hv

theorem sigma_value :
    σ 1 (P-1) = 397879289780071553333752108806360 :=
  sigma_triple prime6439742861 prime20594988459756689859259
    (by norm_num [Nat.Coprime]) (by norm_num [Nat.Coprime]) rfl rfl

theorem family (k : ℕ) : term (2*P^(2*k+1)) ∧ ¬6 ∣ 2*P^(2*k+1) := by
  constructor
  · apply all_odd large_prime (Nat.odd_iff.mpr rfl)
    rw [totient_value, sigma_value]
    norm_num [P]
  · have hc : Nat.Coprime 3 P := by norm_num [P, Nat.Coprime]
    have h2 : Nat.Coprime 3 2 := by norm_num [Nat.Coprime]
    intro hd
    exact Nat.prime_three.ne_one ((h2.mul_right (hc.pow_right _)).eq_one_of_dvd
      ((show 3 ∣ 6 from ⟨2, rfl⟩).trans hd))

theorem exampleTerm : term 530505719624382117272616959999998 ∧
    ¬6 ∣ 530505719624382117272616959999998 := family 0

theorem infinitelyMany : {n : ℕ | term n ∧ ¬6 ∣ n}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨m, hm⟩
  have h₁ : m < P^m := (show m < 2^m from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left large_prime.two_le _)
  have h₂ : P^m ≤ P^(2*m+1) := Nat.pow_le_pow_right large_prime.pos (by omega)
  have h₃ : 2*P^(2*m+1) ≤ m := hm (family m)
  omega

#print axioms factorial
#print axioms large_prime
#print axioms totient_value
#print axioms sigma_value
#print axioms family
#print axioms exampleTerm
#print axioms infinitelyMany

end FactorialGap
end
