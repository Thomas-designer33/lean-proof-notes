/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Sam Rocket Muirhead's residue observation in OEIS A394343.
  The two shortest nontrivial legs cover exactly the predicted complement.
  A separate divisor argument gives an exact test when 2k-3 is prime.
-/
module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace CornerLegs

def count (x y : ℕ) := (x*y + Nat.gcd (x-1) (y-1) + 1) / 2

def Miss (k : ℕ) := 2 ≤ k ∧ ¬ ∃ x y, 3 ≤ x ∧ 3 ≤ y ∧ count x y = k

def Short (k : ℕ) := ∃ x y, (x = 3 ∨ x = 4) ∧ 3 ≤ y ∧ count x y = k

variable {x y k p : ℕ}

/-- No rounding ambiguity in the lattice count. -/
theorem twice (hx : 3 ≤ x) (hy : 3 ≤ y) :
    2*count x y = x*y + Nat.gcd (x-1) (y-1) + 1 := by
  have h1 : 2 ∣ x*y ↔ 2 ∣ x ∨ 2 ∣ y := Nat.prime_two.dvd_mul
  have h2 : 2 ∣ Nat.gcd (x-1) (y-1) ↔ 2 ∣ x-1 ∧ 2 ∣ y-1 := Nat.dvd_gcd_iff
  unfold count
  omega

theorem gcd_prime (hp : p.Prime) (hn : ¬p ∣ y) : Nat.gcd p y = 1 :=
  (hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ _)).resolve_right
    (fun h => hn (h ▸ Nat.gcd_dvd_right p y))

theorem three (hk : 5 < k) (h : k % 3 ≠ 2) :
    ∃ y, 3 ≤ y ∧ count 3 y = k := by
  by_cases h0 : 3 ∣ k
  · let y := 2*(k/3)-1
    have hy : 3 ≤ y := by unfold y; omega
    have hg : Nat.gcd 2 (y-1) = 2 :=
      Nat.gcd_eq_left (by unfold y; omega)
    have ht := twice (x := 3) (by omega) hy
    change 2*count 3 y = 3*y + Nat.gcd 2 (y-1)+1 at ht
    rw [hg] at ht
    exact ⟨y,hy,by unfold y at *; omega⟩
  · let y := 2*(k/3)
    have hy : 3 ≤ y := by unfold y; omega
    have hg : Nat.gcd 2 (y-1) = 1 :=
      gcd_prime Nat.prime_two (by unfold y; omega)
    have ht := twice (x := 3) (by omega) hy
    change 2*count 3 y = 3*y + Nat.gcd 2 (y-1)+1 at ht
    rw [hg] at ht
    exact ⟨y,hy,by unfold y at *; omega⟩

theorem four (hk : 5 < k) (h : k % 6 = 5) :
    ∃ y, 3 ≤ y ∧ count 4 y = k := by
  let y := (k-1)/2
  have hy : 3 ≤ y := by unfold y; omega
  have hg : Nat.gcd 3 (y-1) = 1 :=
    gcd_prime Nat.prime_three (by unfold y; omega)
  have ht := twice (x := 4) (by omega) hy
  change 2*count 4 y = 4*y + Nat.gcd 3 (y-1)+1 at ht
  rw [hg] at ht
  exact ⟨y,hy,by unfold y at *; omega⟩

theorem short_iff (hk : 5 < k) : Short k ↔ k % 6 ≠ 2 := by
  constructor
  · rintro ⟨x,y,hx,hy,rfl⟩
    rcases hx with rfl|rfl
    · have h := twice (x := 3) (by omega) hy
      have he := Nat.prime_two.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left 2 (y-1))
      change 2*count 3 y = 3*y + Nat.gcd 2 (y-1)+1 at h
      omega
    · have h := twice (x := 4) (by omega) hy
      have he := Nat.prime_three.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left 3 (y-1))
      have hd := Nat.gcd_dvd_right 3 (y-1)
      change 2*count 4 y = 4*y + Nat.gcd 3 (y-1)+1 at h
      rcases he with he|he
      · omega
      · rw [he] at hd
        omega
  · intro h
    by_cases h3 : k%3 = 2
    · obtain ⟨y,hy,e⟩ := four hk (by omega)
      exact ⟨4,y,Or.inr rfl,hy,e⟩
    · obtain ⟨y,hy,e⟩ := three hk h3
      exact ⟨3,y,Or.inl rfl,hy,e⟩

/-- Every member of A394343 above 5 is 2 modulo 6. -/
theorem muirhead (hk : 5 < k) (h : Miss k) : k % 6 = 2 := by
  by_contra he
  obtain ⟨x,y,hx,hy,hw⟩ := (short_iff hk).mpr he
  exact h.2 ⟨x,y,by omega,hy,hw⟩



/-- Infinitely many numbers in the residue class are attained as well.
    Thus the restriction on the leg in short_iff matters. -/
theorem long_family (t : ℕ) : count 5 (12*t+10) = 30*t+26 := by
  have he : Nat.gcd 4 (12*t+10-1) = 1 := by
    rw [Nat.gcd_rec, show (12*t+10-1)%4 = 1 by omega]
    exact Nat.gcd_one_left _
  have ht := twice (x := 5) (y := 12*t+10) (by omega) (by omega)
  change 2*count 5 (12*t+10) = 5*(12*t+10)+Nat.gcd 4 (12*t+10-1)+1 at ht
  omega

/-- The gcd also divides the product diminished by one. -/
theorem common (hx : 3 ≤ x) (hy : 3 ≤ y) :
    Nat.gcd (x-1) (y-1) ∣ x*y-1 := by
  have hm := Nat.mul_le_mul_right y (show 1 ≤ x by omega)
  rw [one_mul] at hm
  rw [show x*y-1 = (x-1)*y+(y-1) by rw [Nat.sub_mul,one_mul]; omega]
  exact Nat.dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

theorem small_legs (hx : 3 ≤ x) (hy : 3 ≤ y) (h : count x y = p+1) :
    x < p ∧ y < p := by
  have ht := twice hx hy
  rw [h] at ht
  have h1 := Nat.mul_le_mul_left x hy
  have h2 := Nat.mul_le_mul_right y hx
  omega

/-- When k-1 is prime, any representation must have gcd exactly two. -/
theorem forced_gcd (hp : p.Prime) (hx : 3 ≤ x) (hy : 3 ≤ y) (he : count x y = p+1) :
    Nat.gcd (x-1) (y-1) = 2 ∧ x*y = 2*p-1 := by
  let d := Nat.gcd (x-1) (y-1)
  obtain ⟨hl,hr⟩ := small_legs hx hy he
  have h : 2*(p+1) = x*y+d+1 := by rw [← he]; exact twice hx hy
  have hxy : 0 < x*y := Nat.mul_pos (by omega) (by omega)
  have hd : d ∣ 2*p := by
    rw [show 2*p = x*y-1+d by omega]
    exact Nat.dvd_add (common hx hy) (dvd_refl _)
  have hd1 : d ≤ x-1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr fun hab =>
    (show d < p by omega).not_ge (Nat.le_of_dvd hd0 hab)
  have ht := hcop.symm.dvd_of_dvd_mul_right hd
  rcases (Nat.dvd_prime Nat.prime_two).mp ht with ha|ha
  · have hp' : p ∣ x*y := by rw [show x*y=2*p by omega]; exact dvd_mul_left _ _
    rcases hp.dvd_mul.mp hp' with hx'|hy'
    · exact absurd (Nat.le_of_dvd (by omega) hx') hl.not_ge
    · exact absurd (Nat.le_of_dvd (by omega) hy') hr.not_ge
  · exact ⟨ha,by omega⟩

theorem prime_first (hp : p.Prime) :
    Miss (p+1) ↔ ¬ ∃ x y, 3 ≤ x ∧ 3 ≤ y ∧ x*y = 2*p-1 ∧ Nat.gcd (x-1) (y-1) = 2 := by
  constructor
  · rintro h ⟨x,y,hx,hy,he,hd⟩
    have := twice hx hy
    have := hp.two_le
    exact h.2 ⟨x,y,hx,hy,by omega⟩
  · intro h
    refine ⟨by have := hp.two_le; omega, ?_⟩
    rintro ⟨x,y,hx,hy,he⟩
    obtain ⟨hd,hp'⟩ := forced_gcd hp hx hy he
    exact h ⟨x,y,hx,hy,hp',hd⟩

theorem large_factors (hl : 5 ≤ p) (hp : ¬ p.Prime) :
    ∃ x y, 3 ≤ x ∧ 3 ≤ y ∧ x*y = 2*p := by
  obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
  have ha' : 2 ≤ a := by
    by_contra! h
    have := Nat.mul_le_mul_right b (show a ≤ 1 by omega)
    omega
  have hb' : 2 ≤ b := by
    by_contra! h
    have := Nat.mul_le_mul_left a (show b ≤ 1 by omega)
    omega
  by_cases h : 3 ≤ a
  · exact ⟨a,2*b,h,by omega,by rw [← e]; ring⟩
  · rw [show a=2 by omega] at e
    exact ⟨b,4,by omega,by omega,by rw [← e]; ring⟩

/-- Conditional exact classification. It requires no search through pairs. -/
theorem prime_second (hl : 5 ≤ p) (hq : (2*p-1).Prime) : Miss (p+1) ↔ p.Prime := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨x,y,hx,hy,e⟩ := large_factors hl hp
    have hd := common hx hy
    rw [e] at hd
    have hd1 : Nat.gcd (x-1) (y-1) ≤ x-1 :=
      Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have he := Nat.mul_le_mul_left x hy
    have hg := (hq.eq_one_or_self_of_dvd _ hd).resolve_right (by omega)
    have := twice hx hy
    exact h.2 ⟨x,y,hx,hy,by omega⟩
  · intro hp
    rw [prime_first hp]
    rintro ⟨x,y,hx,hy,e,_⟩
    have hd : x ∣ 2*p-1 := ⟨y,e.symm⟩
    have hx' := hq.eq_one_or_self_of_dvd x hd
    have he := Nat.mul_le_mul_left x hy
    omega

theorem exact_test (hk : 5 < k) (h : (2*k-3).Prime) :
    Miss k ↔ (k-1).Prime := by
  have hq : (2*(k-1)-1).Prime := by rw [show 2*(k-1)-1 = 2*k-3 by omega]; exact h
  simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using prime_second (by omega) hq

#print axioms twice
#print axioms short_iff
#print axioms muirhead
#print axioms long_family
#print axioms forced_gcd
#print axioms prime_first
#print axioms exact_test

end CornerLegs
end
