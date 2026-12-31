/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A033686. Two bilateral Lambert series for the divisor sum on 3m+2.
  Give each complementary pair a common weight before summing.
-/
module
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace PairedDivisors
open Finset PowerSeries

def W (N d : ℕ) : ℕ := N/d/3 + if d%3 = 2 then 1 else 0

lemma residues {d q m : ℕ} (h : d*q = 3*m+2) :
    (d%3 = 2 ∧ q%3 = 1) ∨ (d%3 = 1 ∧ q%3 = 2) := by
  have e : (d%3 * (q%3))%3 = 2 := by rw [← Nat.mul_mod, h]; omega
  have nz : d%3 ≠ 0 := by intro hz; simp [hz] at e
  by_cases hd : d%3 = 2
  · rw [hd] at e
    left; omega
  · rw [show d%3 = 1 by omega] at e
    right; omega

theorem balance (m d : ℕ) (hd : d ∣ 3*m+2) :
    3 * (W (3*m+2) d + W (3*m+2) ((3*m+2)/d)) = d + (3*m+2)/d := by
  have h := residues (Nat.mul_div_cancel' hd)
  unfold W
  rw [Nat.div_div_self hd (by omega)]
  have hsum : (if d%3 = 2 then 1 else 0) +
      (if (3*m+2)/d%3 = 2 then 1 else 0) = 1 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  omega

theorem total (m : ℕ) :
    3 * ∑ d ∈ (3*m+2).divisors, W (3*m+2) d = ∑ d ∈ (3*m+2).divisors, d := by
  let N := 3*m+2
  have h := sum_congr (s₁ := N.divisors) rfl
    (fun d hd => balance m d (Nat.mem_divisors.mp hd).1)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib,
      Nat.sum_div_divisors N (W N), Nat.sum_div_divisors N (fun d => d)] at h
  let u := ∑ d ∈ N.divisors, W N d
  let v := ∑ d ∈ N.divisors, d
  change 3 * (u + u) = v + v at h
  change 3 * u = v
  omega

/-- Integer formal power series for the first and second powers of a geometric denominator. -/
def G (d : ℕ) : PowerSeries ℤ := mk fun m => if d ∣ m then 1 else 0
def H (d : ℕ) : PowerSeries ℤ := mk fun m => if d ∣ m then ((m/d:ℕ):ℤ)+1 else 0
def ray (a d : ℕ) := X^a * H d

lemma denominator1 (d : ℕ) (hd : 0 < d) : (1-X^d)*G d = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
  simp only [G, coeff_mk]
  by_cases he : d ≤ m
  · have hm : (d ∣ m-d) ↔ d ∣ m := by
      rw [Nat.dvd_add_iff_left (dvd_refl d), Nat.sub_add_cancel he]
    simp [he, hm, show m ≠ 0 by omega]
  · have hm : (d ∣ m) ↔ m = 0 :=
      ⟨fun h => by by_contra hh; exact he (Nat.le_of_dvd (by omega) h),
       fun h => h ▸ dvd_zero _⟩
    simp [he, hm]

lemma denominator2 (d : ℕ) (hd : 0 < d) : (1-X^d)*H d = G d := by
  ext m
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  simp only [G, H, coeff_mk]
  by_cases he : d ≤ m
  · have hm : (d ∣ m-d) ↔ d ∣ m := by
      rw [Nat.dvd_add_iff_left (dvd_refl d), Nat.sub_add_cancel he]
    have q : m/d = (m-d)/d + 1 := by
      rw [← Nat.add_div_right _ hd, Nat.sub_add_cancel he]
    by_cases v : d ∣ m
    · simp [he, hm, v, q]
    · simp [he, hm, v]
  · simp [he, Nat.div_eq_of_lt (by omega : m < d)]

theorem clear (a d : ℕ) (hd : 0 < d) : (1-X^d)^2 * ray a d = X^a := by
  rw [ray, mul_left_comm, sq, mul_assoc (1-X^d), denominator2 d hd, denominator1 d hd, mul_one]

lemma hit (a d j : ℕ) (hd : 0 < d) :
    coeff (a+d*j) (ray a d) = (j:ℤ)+1 := by
  rw [ray, Nat.add_comm, coeff_X_pow_mul, H, coeff_mk, ite_eq_left (dvd_mul_right d j),
    Nat.mul_div_cancel_left j hd]

lemma miss (m a d : ℕ) (h : ∀ j, m ≠ a+d*j) : coeff m (ray a d) = 0 := by
  rw [ray, coeff_X_pow_mul', H, coeff_mk]
  by_cases he : a ≤ m
  · have hn : ¬d ∣ m-a := by
      rintro ⟨j, hj⟩
      exact h j (by omega)
    rw [ite_eq_left he, ite_eq_right hn]
  · rw [ite_eq_right he]

lemma lowerRay (m j : ℕ) :
    coeff m (ray j (3*j+2)) =
      if 3*j+2 ∣ 3*m+2 then (W (3*m+2) (3*j+2):ℤ) else 0 := by
  by_cases hd : 3*j+2 ∣ 3*m+2
  · rw [ite_eq_left hd]
    let q := (3*m+2)/(3*j+2)
    have e : (3*j+2)*q = 3*m+2 := Nat.mul_div_cancel' hd
    have h := residues e
    have eq : q = 3*(q/3)+1 := by omega
    have hm : m = j+(3*j+2)*(q/3) := by
      rw [eq] at e
      nlinarith
    have t := hit j (3*j+2) (q/3) (by omega)
    rw [← hm] at t
    rw [t, W, ite_eq_left (by omega), Nat.cast_add, Nat.cast_one]
  · rw [ite_eq_right hd]
    apply miss
    intro k h
    exact hd ⟨3*k+1, by rw [h]; ring⟩

lemma upperRay (m j : ℕ) :
    coeff m (ray (5*j+1) (3*j+1)) =
      if 3*j+1 ∣ 3*m+2 then (W (3*m+2) (3*j+1):ℤ) else 0 := by
  by_cases hd : 3*j+1 ∣ 3*m+2
  · rw [ite_eq_left hd, W, ite_eq_right (by omega : (3*j+1)%3 ≠ 2), Nat.add_zero]
    let q := (3*m+2)/(3*j+1)
    have e : (3*j+1)*q = 3*m+2 := Nat.mul_div_cancel' hd
    have h := residues e
    have eq : q = 3*(q/3)+2 := by omega
    change _ = ((q/3:ℕ):ℤ)
    cases hz : q/3 with
    | zero =>
      rw [hz] at eq
      rw [eq] at e
      rw [Nat.cast_zero]
      apply miss
      intro k hk
      have : 0 ≤ (3*j+1)*k := Nat.zero_le _
      omega
    | succ k =>
      rw [hz] at eq
      have hm : m = 5*j+1+(3*j+1)*k := by
        rw [eq] at e
        nlinarith
      rw [hm, hit _ _ _ (by omega), Nat.cast_add, Nat.cast_one]
  · rw [ite_eq_right hd]
    apply miss
    intro k h
    exact hd ⟨3*k+5, by rw [h]; ring⟩

def piece (r j : ℕ) := ray (if r = 2 then j else 5*j+1) (3*j+r)
def tail (r L : ℕ) := ∑ j ∈ range L, piece r j

theorem tailCoeff (m L r : ℕ) (hL : m < L) (hr : r = 1 ∨ r = 2) :
    coeff m (tail r L) =
      ∑ d ∈ (3*m+2).divisors with d%3 = r, (W (3*m+2) d:ℤ) := by
  have step (j : ℕ) :
      coeff m (piece r j) = if 3*j+r ∣ 3*m+2 then (W (3*m+2) (3*j+r):ℤ) else 0 := by
    rcases hr with rfl|rfl
    · simpa [piece] using upperRay m j
    · simpa [piece] using lowerRay m j
  rw [tail, map_sum]
  simp_rw [step]
  rw [← sum_filter]
  refine sum_bij' (fun j _ => 3*j+r) (fun d _ => d/3) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨(mem_filter.mp hj).2, by omega⟩, by omega⟩
  · intro d hd
    obtain ⟨hv, hw⟩ := mem_filter.mp hd
    have he := (Nat.mem_divisors.mp hv).1
    have he' := Nat.le_of_dvd (by omega) he
    rw [mem_filter, mem_range, show 3*(d/3)+r = d by omega]
    exact ⟨by omega, he⟩
  · intro j _
    omega
  · intro d hd
    have := (mem_filter.mp hd).2
    omega
  · intro _ _
    rfl

/-- The expansion of X^a / (1-X^d)^2 at zero. The callers have d ≠ 0
and nonnegative numerator exponent after the denominator has been cleared. -/
def signed (a d : ℤ) :=
  if 0 < d then ray a.toNat d.toNat else ray (a-2*d).toNat (-d).toNat

def F (k : ℤ) := signed k (3*k+2)
def G' (k : ℤ) := signed (5*k+1) (3*k+1)

lemma pairF (j : ℕ) :
    F j = piece 2 j ∧ F (-(j:ℤ)-1) = piece 1 j := by
  unfold F signed piece
  rw [ite_eq_left (by omega : 0 < 3*(j:ℤ)+2),
    ite_eq_right (by omega : ¬ 0 < 3*(-(j:ℤ)-1)+2)]
  simp only [↓reduceIte, Int.toNat_natCast, ite_eq_right (by omega : ¬(1:ℕ) = 2)]
  constructor <;> congr 1 <;> omega

lemma pairG (j : ℕ) :
    G' j = piece 1 j ∧ G' (-(j:ℤ)-1) = piece 2 j := by
  unfold G' signed piece
  rw [ite_eq_left (by omega : 0 < 3*(j:ℤ)+1),
    ite_eq_right (by omega : ¬ 0 < 3*(-(j:ℤ)-1)+1)]
  simp only [↓reduceIte]
  constructor <;> congr 1 <;> omega

def bilateral (f : ℤ → PowerSeries ℤ) (L M : ℕ) :=
  (∑ j ∈ range L, f j) + ∑ j ∈ range M, f (-(j:ℤ)-1)

/-- The divisor-sum expression for A033686. -/
def a (m : ℕ) : ℕ := (∑ d ∈ (3*m+2).divisors, d)/3

theorem combined (m L M : ℕ) (hL : m < L) (hM : m < M) :
    coeff m (tail 2 L + tail 1 M) = (a m:ℤ) := by
  let N := 3*m+2
  have filt : N.divisors.filter (fun d => d%3 = 1) =
      N.divisors.filter (fun d => ¬d%3 = 2) := by
    apply filter_congr
    intro d hd
    have e := residues (m := m) (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1)
    omega
  rw [map_add, tailCoeff _ _ _ hL (Or.inr rfl), tailCoeff _ _ _ hM (Or.inl rfl),
    filt, sum_filter_add_sum_filter_not]
  rw [a, ← total, Nat.mul_div_cancel_left _ (by omega), Nat.cast_sum]

theorem A033686 (m L M : ℕ) (hL : m < L) (hM : m < M) :
    coeff m (bilateral F L M) = (a m:ℤ) ∧ coeff m (bilateral G' L M) = (a m:ℤ) := by
  constructor
  · simp only [bilateral, (pairF _).1, (pairF _).2]
    exact combined m L M hL hM
  · simp only [bilateral, (pairG _).1, (pairG _).2]
    rw [add_comm]
    exact combined m M L hM hL

#print axioms balance
#print axioms total
#print axioms clear
#print axioms tailCoeff
#print axioms pairF
#print axioms pairG
#print axioms A033686
end PairedDivisors
end
