/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A231174. The area of every Heronian triangle with integral incenter
  to circumcenter distance is divisible by 48, including scalene triangles.
-/
module
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace AreaFortyEight
open scoped NumberTheorySymbols

/-- Two local square conditions that contradict quadratic reciprocity. -/
theorem obstruction {T : ℤ} {D : ℕ} (hD : D % 4 = 1) (ht : T % 8 = 5)
    (left : ∀ p : ℕ, p.Prime → p ∣ D → (T : ZMod p) ≠ 0 ∧ IsSquare (T : ZMod p))
    (right : ∀ p : ℕ, p.Prime → p ∣ T.natAbs → IsSquare (↑(2*D : ℕ) : ZMod p)) :
    False := by
  have hodd : Odd T.natAbs := Nat.odd_iff.mpr (by omega)
  have hg : T.gcd D = 1 := by
    apply Nat.coprime_iff_gcd_eq_one.mp
    apply Nat.coprime_of_dvd
    intro p hp hpt hpd
    apply (left p hp hpd).1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natAbs_dvd_natAbs.mp (by simpa using hpt)
  have hj : J(T | D) = 1 := by
    refine (jacobiSym.eq_one_or_neg_one hg).resolve_right ?_
    intro h
    obtain ⟨p, hp, hpd, hm⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one h
    exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hm (left p hp hpd).2
  have hleft : J(T.natAbs | D) = 1 := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 T with h | h
    · rw [abs_of_nonneg h, hj]
    · rw [abs_of_nonpos h, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega : D%2=1)),
        ZMod.χ₄_nat_one_mod_four hD, hj, one_mul]
  have htwo : J(2 | T.natAbs) = -1 := by
    rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have hbad : J(↑(2*D:ℕ) | T.natAbs) = -1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, htwo,
      jacobiSym.quadratic_reciprocity_one_mod_four hD hodd, hleft, mul_one]
  obtain ⟨p, hp, ht', hm⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hbad
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hm
  simpa using right p hp ht'

#print axioms obstruction
private theorem firstField {L : Type*} [Field L] {a b c d M : L}
    (two : (2:L) ≠ 0) (ha : a = 0 → b ≠ 0) (hc : c = 0 → d ≠ 0)
    (hv : c^2+d^2=0) (hn : (a^2+b^2)*M=0)
    (hm : M+8*a*b*c*d=b^2*(c^2+d^2)+a^2*(d^2+9*c^2)) :
    b^2-3*a^2 ≠ 0 ∧ IsSquare (b^2-3*a^2) := by
  have hcn : c ≠ 0 := by
    intro h
    exact hc h (sq_eq_zero_iff.mp (by simpa [h] using hv))
  by_cases h : a = 0
  · rw [h, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero]
    exact ⟨pow_ne_zero _ (ha h), IsSquare.sq _⟩
  have h0 : a^2+b^2=0 := by
    rcases mul_eq_zero.mp hn with e | e
    · exact e
    have he : 2^3*a*c*(a*c-b*d)=0 := by
      linear_combination e - hm - (a^2+b^2)*hv
    have he' := (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two) h) hcn)
    apply mul_left_cancel₀ (pow_ne_zero 2 hcn)
    linear_combination (a*c+b*d)*he' + b^2*hv
  have hb : b ≠ 0 := by
    intro hb
    exact h (sq_eq_zero_iff.mp (by simpa [hb] using h0))
  rw [show b^2-3*a^2=(2*b)^2 by linear_combination -3*h0]
  exact ⟨pow_ne_zero _ (mul_ne_zero two hb), IsSquare.sq _⟩

private theorem secondField {L : Type*} [Field L] {a b c d M t Z E : L}
    (two : (2:L) ≠ 0) (ha : a = 0 → b ≠ 0) (hc : c = 0 → d ≠ 0)
    (ht : b^2-3*a^2=0) (hv : c^2+d^2=E*t^2)
    (hm : M+8*a*b*c*d=b^2*(c^2+d^2)+a^2*(d^2+9*c^2))
    (hn : E*(a^2+b^2)*M=Z^2) : IsSquare E := by
  have h : a ≠ 0 := by
    intro h
    exact ha h (sq_eq_zero_iff.mp (by simpa [h] using ht))
  have hf : M = (2*(a*d-b*c))^2 := by
    linear_combination hm + (d^2-3*c^2)*ht
  have he : a^2+b^2=(2*a)^2 := by linear_combination ht
  by_cases hd : a*d-b*c=0
  · have hcn : c ≠ 0 := by
      intro e
      exact mul_ne_zero h (hc e) (by simpa [e] using hd)
    have he' : E*t^2=(2*c)^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 h)
      linear_combination (a*d+b*c)*hd + c^2*ht - a^2*hv
    have htn : t ≠ 0 := by
      intro ht0
      exact (pow_ne_zero 2 (mul_ne_zero two hcn)) (by simpa [ht0] using he'.symm)
    rw [(eq_div_iff (pow_ne_zero 2 htn)).mpr he']
    exact (IsSquare.sq _).div (IsSquare.sq _)
  · rw [hf, he, mul_assoc] at hn
    have hne := mul_ne_zero (pow_ne_zero 2 (mul_ne_zero two h))
      (pow_ne_zero 2 (mul_ne_zero two hd))
    rw [(eq_div_iff hne).mpr hn]
    exact (IsSquare.sq _).div ((IsSquare.sq _).mul (IsSquare.sq _))

private theorem oddPrime {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (ho : n%2=1) :
    (2 : ZMod p) ≠ 0 := by
  have hc := Nat.Coprime.coprime_dvd_right hd
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))
  intro h
  have hdv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hp.ne_one (hc.symm.eq_one_of_dvd hdv)

private theorem nz {p a b : ℕ} (hp : p.Prime) (h : a.Coprime b)
    (ha : (a : ZMod p) = 0) : (b : ZMod p) ≠ 0 := by
  intro hb
  rw [ZMod.natCast_eq_zero_iff] at ha hb
  exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd ha hb)

private theorem primePart {p D Z N : ℕ} (hp : p.Prime) (hd : p ∣ D)
    (ho : D % 2 = 1) (hs : Squarefree D) (he : 2*D*N=Z^2) : p ∣ N := by
  have hz : p ∣ Z := hp.dvd_of_dvd_pow (he ▸ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right hd 2) N)
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨s, rfl⟩ := hz
  have hm : 2*k*N = p*s^2 := by
    apply mul_left_cancel₀ hp.ne_zero
    nlinarith only [he]
  have hk : ¬ p ∣ k := fun hh =>
    (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (mul_dvd_mul_left p hh)
  have h2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right p k)
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))
  exact (h2.symm.mul_right (hp.coprime_iff_not_dvd.mpr hk)).dvd_of_dvd_mul_left ⟨s^2, hm⟩

/-- Apply the two field calculations at primes of D and of |b²-3a²|. -/
theorem reciprocity {a b c d M D t Z : ℕ} (hab : a.Coprime b) (hcd : c.Coprime d)
    (ht : ((b:ℤ)^2-3*(a:ℤ)^2)%8=5) (ho : D%4=1) (hs : Squarefree D)
    (hv : c^2+d^2=2*D*t^2)
    (hm : M+8*a*b*c*d=b^2*(c^2+d^2)+a^2*(d^2+9*c^2))
    (hn : 2*D*(a^2+b^2)*M=Z^2) : False := by
  apply obstruction ho ht
  · intro p hp hd
    let _ : Fact p.Prime := ⟨hp⟩
    have h0 : p ∣ c^2+d^2 := hv.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 2) (t^2)
    have h1 := primePart hp hd (by omega) hs (N := (a^2+b^2)*M)
      (Z := Z) (by rw [← mul_assoc, hn])
    have h2 : (M:ZMod p) + 8*a*b*c*d = b^2*(c^2+d^2) + a^2*(d^2+9*c^2) := by
      simpa using congrArg (Nat.cast : ℕ → ZMod p) hm
    have h3 := (ZMod.natCast_eq_zero_iff _ p).mpr h0
    have h4 := (ZMod.natCast_eq_zero_iff _ p).mpr h1
    push_cast at h3 h4 ⊢
    exact firstField (oddPrime hp hd (by omega)) (nz hp hab) (nz hp hcd) h3 h4 h2
  · intro p hp hd
    let _ : Fact p.Prime := ⟨hp⟩
    have h0 : (((b:ℤ)^2-3*(a:ℤ)^2:ℤ):ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
        (Int.natAbs_dvd_natAbs.mp (by simpa using hd))
    have h1 := congrArg (Nat.cast : ℕ → ZMod p) hv
    have h2 := congrArg (Nat.cast : ℕ → ZMod p) hm
    have h3 := congrArg (Nat.cast : ℕ → ZMod p) hn
    push_cast at h0 h1 h2 h3 ⊢
    exact secondField (oddPrime hp hd (by omega)) (nz hp hab) (nz hp hcd) h0 h1 h2 h3

#print axioms reciprocity

private theorem oddSquare {n : ℕ} (hn : n%2=1) : n^2%8=1 := by
  have he := Nat.eight_dvd_sq_sub_one_of_odd (Nat.odd_iff.mpr hn)
  have hp : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
  omega

private theorem oddNorm {c d : ℕ} (hc : c%2=1) (hd : d%2=1) :
    ∃ k : ℕ, c^2+d^2=2*k ∧ k%4=1 := by
  have h := oddSquare hc
  have h' := oddSquare hd
  exact ⟨(c^2+d^2)/2, by omega, by omega⟩

private theorem removeSquare {N k : ℕ} (hk : k%4=1) (h : IsSquare (2*k*N)) :
    ∃ D t Z : ℕ, D%4=1 ∧ Squarefree D ∧ k=D*t^2 ∧ 2*D*N=Z^2 := by
  obtain ⟨t, D, ht, hs⟩ := exists_sq_mul_squarefree k
  rw [mul_comm] at ht
  obtain ⟨z, hz⟩ := h
  rw [← sq] at hz
  have hot : t%2=1 := by
    by_contra! hn
    have hd : 2 ∣ t := by omega
    have hdk : 2 ∣ k := ht ▸ dvd_mul_of_dvd_right (dvd_pow hd (by norm_num : 2 ≠ 0)) D
    omega
  have hD : D%4=1 := by
    have h := oddSquare hot
    rw [← ht, Nat.mul_mod, show t^2%4=1 by omega, mul_one, Nat.mod_mod] at hk
    exact hk
  have hd : t ∣ z := by
    apply (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp
    rw [← hz, ← ht]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) 2) _
  obtain ⟨Z, rfl⟩ := hd
  refine ⟨D, t, Z, hD, hs, ht.symm, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (show t ≠ 0 by omega))
  rw [← ht] at hz
  nlinarith only [hz]

/-- If a has exactly one factor of two, the Jacobi obstruction applies. -/
theorem evenNumerator {a b c d M : ℕ} (hab : a.Coprime b) (hcd : c.Coprime d)
    (ha : a%4=2) (hb : b%2=1) (hc : c%2=1) (hd : d%2=1)
    (hm : M+8*a*b*c*d=b^2*(c^2+d^2)+a^2*(d^2+9*c^2))
    (hn : IsSquare ((a^2+b^2)*(c^2+d^2)*M)) : False := by
  obtain ⟨k, hv, hk⟩ := oddNorm hc hd
  obtain ⟨D, t, Z, hD, hs, ht, hz⟩ :=
    removeSquare (N := (a^2+b^2)*M) hk (by rw [← hv, mul_left_comm, ← mul_assoc]; exact hn)
  have ha' : a^2%8=4 := by
    have ha' : a=4*(a/4)+2 := by omega
    have he : a^2 = 16*((a/4)^2+a/4)+4 := by
      calc
        _ = (4*(a/4)+2)^2 := congrArg (· ^ 2) ha'
        _ = _ := by ring
    omega
  have hb' := oddSquare hb
  have hT : ((b:ℤ)^2 - 3*(a:ℤ)^2)%8 = 5 := by
    rw [← Nat.cast_pow, ← Nat.cast_pow]
    omega
  rw [ht, ← mul_assoc] at hv
  exact reciprocity hab hcd hT hD hs hv hm (by rw [mul_assoc (2*D)]; exact hz)

#print axioms evenNumerator

private theorem mod8 {n : ℕ} (hn : n%2=1) : (n:ZMod 8)^2 = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod 8), ZMod.natCast_eq_natCast_iff]
  exact oddSquare hn

/-- The reversed parity is excluded already modulo eight. -/
theorem evenDenominator {a b c d M : ℕ}
    (ha : a%2=1) (hb : b%4=2) (hc : c%2=1) (hd : d%2=1)
    (hm : M+8*a*b*c*d=b^2*(c^2+d^2)+a^2*(d^2+9*c^2))
    (hn : IsSquare ((a^2+b^2)*(c^2+d^2)*M)) : False := by
  obtain ⟨k, hv, hk⟩ := oddNorm hc hd
  obtain ⟨j, rfl, hj⟩ : ∃ j : ℕ, b=2*j ∧ j%2=1 := ⟨b/2, by omega, by omega⟩
  have hm' : M + 16*(a*j*c*d) = 8*(j^2*k) + 2*(a^2*(k+4*c^2)) := by
    rw [show d^2+9*c^2=2*k+8*c^2 by omega, hv] at hm
    nlinarith only [hm]
  obtain ⟨w, rfl⟩ : 2 ∣ M := by omega
  have hw : w + 8*(a*j*c*d) = 4*j^2*k + a^2*(k+4*c^2) := by
    nlinarith only [hm']
  obtain ⟨Z, hZ⟩ := hn
  rw [← sq, hv] at hZ
  have he : Z^2 = 2^2*((a^2+4*j^2)*k*w) := by nlinarith only [hZ]
  obtain ⟨z, rfl⟩ := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp
    (show 2^2 ∣ Z^2 from ⟨_, he⟩)
  have hz : z^2=(a^2+4*j^2)*k*w := by nlinarith only [he]
  have hw' := congrArg (Nat.cast : ℕ → ZMod 8) hw
  have hz' := congrArg (Nat.cast : ℕ → ZMod 8) hz
  push_cast at hw' hz'
  have h8 : (8:ZMod 8) = 0 := by simpa using (ZMod.natCast_eq_zero_iff 8 8).mpr (dvd_refl 8)
  have hk' : (4:ZMod 8)*k + 4 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (4*k+4) 8).mpr (by omega)
  rw [h8, zero_mul, add_zero, mod8 hj, mod8 ha, mod8 hc] at hw'
  have hwk : (w:ZMod 8) = k := by linear_combination hw' + hk'
  rw [mod8 ha, mod8 hj, hwk, mul_assoc, ← sq, mod8 (show k%2=1 by omega)] at hz'
  have he' : (z:ZMod 8)^2 = 5 := by rw [hz']; norm_num
  rw [← Nat.cast_pow, ← Nat.cast_ofNat (n := 5), ZMod.natCast_eq_natCast_iff] at he'
  have h5 : z^2%8=5 := he'
  have ho : z%2 = 1 := by
    by_contra! ho
    have hv' : 2 ∣ z := by omega
    have hv'' : 2 ∣ z^2 := dvd_pow hv' (by norm_num)
    omega
  have := oddSquare ho
  omega

#print axioms evenDenominator

/-- The parity constraint for two half-angle tangents in lowest terms. -/
theorem pair {a b c d M : ℕ} (hab : a.Coprime b) (hcd : c.Coprime d)
    (hu : 2 ∣ a*b) (hv : ¬2 ∣ c*d)
    (hm : M+8*a*b*c*d=b^2*(c^2+d^2)+a^2*(d^2+9*c^2))
    (hn : IsSquare ((a^2+b^2)*(c^2+d^2)*M)) : 4 ∣ a*b := by
  have hc : c%2=1 := by
    by_contra! h
    exact hv (dvd_mul_of_dvd_left (show 2 ∣ c by omega) _)
  have hd : d%2=1 := by
    by_contra! h
    exact hv (dvd_mul_of_dvd_right (show 2 ∣ d by omega) _)
  by_contra h
  rcases Nat.prime_two.dvd_mul.mp hu with ha | hb
  · have ha' : a%4=2 := by
      have nh : ¬4 ∣ a := fun h' => h (dvd_mul_of_dvd_left h' b)
      omega
    have hb' := (Nat.coprime_two_left.mp (Nat.Coprime.coprime_dvd_left ha hab))
    exact evenNumerator hab hcd ha' (Nat.odd_iff.mp hb') hc hd hm hn
  · have hb' : b%4=2 := by
      have nh : ¬4 ∣ b := fun h' => h (dvd_mul_of_dvd_right h' a)
      omega
    have ha' := (Nat.coprime_two_left.mp (Nat.Coprime.coprime_dvd_left hb hab.symm))
    exact evenDenominator (Nat.odd_iff.mp ha') hb' hc hd hm hn

#print axioms pair

/-- A triangle in doubled tangent lengths x,y,z, with q = 2r.
A is the side opposite x and D is the distance between centers. -/
structure Frame (A B C K D x y z : ℕ) (q R : ℚ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hq : 0 < q
  a : y+z=2*A
  b : z+x=2*B
  c : x+y=2*C
  heron : q^2*(x+y+z)=(x:ℚ)*y*z
  radius : 8*R*q=(x:ℚ)*y+y*z+z*x-q^2
  outer : 4*K*R=(A:ℚ)*B*C
  euler : (D:ℚ)^2=R*(R-q)

variable {A B C K D x y z a b c d e f : ℕ} {q R : ℚ}

theorem Frame.cycle (h : Frame A B C K D x y z q R) :
    Frame B C A K D y z x q R :=
  ⟨h.hy, h.hz, h.hx, h.hq, h.b, h.c, h.a, by linear_combination h.heron,
    by linear_combination h.radius, by linear_combination h.outer, h.euler⟩

/-- The integer consequences of a half-angle tangent a/b. -/
structure Angle (A B C K D x a b : ℕ) (q : ℚ) : Prop where
  red : a.Coprime b
  num : 0 < a
  den : 0 < b
  tanEq : (a:ℚ)*x = q*b
  area : K*(a^2+b^2) = B*C*a*b
  dist : A^2*(a^2+b^2)^2=16*D^2*a^2*b^2+4*A*x*a^2*(a^2+b^2)

private theorem chooseRatio (hx : 0 < x) (hq : 0 < q) :
    ∃ a b : ℕ, a.Coprime b ∧ 0<a ∧ 0<b ∧ (a:ℚ)*x=q*b := by
  let t := q/x
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t.num.natAbs, t.den, t.reduced, ?_, t.den_pos, ?_⟩
  · have := Rat.num_pos.mpr ht
    omega
  · have he := (div_eq_iff (show (t.den:ℚ) ≠ 0 by exact_mod_cast t.den_ne_zero)).mp
      t.num_div_den
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ht.le), he, mul_right_comm]
    rw [show t*x=q by exact div_mul_cancel₀ _ (by positivity)]

theorem Frame.angle (h : Frame A B C K D x y z q R) :
    ∃ a b : ℕ, Angle A B C K D x a b q := by
  obtain ⟨a, b, hab, ha, hb, ht⟩ := chooseRatio h.hx h.hq
  have hA : (y+z:ℚ)=2*A := by exact_mod_cast h.a
  have hpos : 0 < A := by have := h.hy; have := h.a; omega
  have hx := h.hx
  have hs : (y+z:ℚ)*(x^2+q^2) = 8*R*q*x := by
    linear_combination h.heron - (x:ℚ)*h.radius
  rw [hA] at hs
  have he : (A:ℚ)*(a^2+b^2) = 4*R*a*b := by
    apply mul_right_cancel₀ (show (x:ℚ)^2 ≠ 0 by positivity)
    linear_combination (b:ℚ)^2/2 * hs + ((A:ℚ)*(a*x+q*b)-4*R*b*x)*ht
  refine ⟨a, b, hab, ha, hb, ht, ?_, ?_⟩
  · apply Nat.cast_injective (R := ℚ)
    push_cast
    apply mul_left_cancel₀ (show (A:ℚ) ≠ 0 by positivity)
    linear_combination (K:ℚ)*he + (a:ℚ)*b*h.outer
  · apply Nat.cast_injective (R := ℚ)
    push_cast
    linear_combination ((A:ℚ)*(a^2+b^2)+4*R*a*b-4*x*a^2)*he -
      16*(a:ℚ)^2*b^2*h.euler - 16*R*(a:ℚ)^2*b*ht

#print axioms Frame.angle

/-- The square condition comes from Euler's formula for two arbitrary
half-angle tangents, without any condition on equality of the sides. -/
theorem Frame.pair (h : Frame A B C K D x y z q R)
    (i : Angle A B C K D x a b q) (j : Angle B C A K D y c d q)
    (hi : 2 ∣ a*b) (hj : ¬2 ∣ c*d) : 4 ∣ a*b := by
  let M := ((b:ℤ)*d-3*a*c).natAbs^2 + ((a:ℤ)*d-b*c).natAbs^2
  have hm : M + 8*a*b*c*d = b^2*(c^2+d^2)+a^2*(d^2+9*c^2) := by
    apply Int.ofNat_inj.mp
    dsimp [M]
    push_cast
    rw [sq_abs, sq_abs]
    ring
  apply AreaFortyEight.pair i.red j.red hi hj hm
  have hx := h.hx
  have hy := h.hy
  have hq := h.hq
  have hr : 8*R*q*((x:ℚ)*y-q^2) = ((x:ℚ)^2+q^2)*(y^2+q^2) := by
    linear_combination ((x:ℚ)*y-q^2)*h.radius - (x+y:ℚ)*h.heron
  let W := 8*(a:ℚ)*c*(b*d-(a:ℚ)*c)
  let U := ((a:ℚ)^2+b^2)*(c^2+d^2)
  have hR : W*R=q*U := by
    have h' : 8*R*((a:ℚ)*x)*(c*y:ℚ)*(b*d*x*y-((a:ℚ)*x)*(c*y:ℚ)) =
        q*(((a:ℚ)*x)^2+(b*x:ℚ)^2)*((c*y:ℚ)^2+(d*y:ℚ)^2) := by
      rw [i.tanEq, j.tanEq]
      linear_combination q*(b:ℚ)^2*d^2*hr
    apply mul_right_cancel₀ (show (x:ℚ)^2*y^2 ≠ 0 by positivity)
    unfold W U
    linear_combination h'
  have hM : (M:ℚ) = U-W := by
    have hh := congrArg (Nat.cast : ℕ → ℚ) hm
    push_cast at hh
    unfold U W
    linear_combination hh
  apply Rat.isSquare_natCast_iff.mp
  push_cast
  change IsSquare (U*(M:ℚ))
  rw [hM]
  refine ⟨W*D/q, ?_⟩
  rw [← sq, div_pow, eq_div_iff (by positivity)]
  linear_combination -(W^2)*h.euler - (W*R+q*U-q*W)*hR

#print axioms Frame.pair

private theorem parity (n : ℕ) : n^2%2=n%2 := by
  by_cases h : 2 ∣ n
  · have h' : 2 ∣ n^2 := dvd_pow h (by norm_num)
    omega
  · have he := oddSquare (show n%2=1 by omega)
    omega

private theorem normParity (h : a.Coprime b) (he : 2 ∣ a^2+b^2) :
    a%2=1 ∧ b%2=1 := by
  have ha := parity a
  have hb := parity b
  have hn : ¬(2 ∣ a ∧ 2 ∣ b) :=
    fun ⟨h₁,h₂⟩ => Nat.prime_two.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd h₁ h₂)
  omega

/-- Evenness of all three sides is a consequence of the distance. -/
theorem Angle.sideEven (i : Angle A B C K D x a b q) : 2 ∣ A := by
  have hd := i.dist
  by_cases he : 2 ∣ a^2+b^2
  · obtain ⟨ha,hb⟩ := normParity i.red he
    obtain ⟨k, hk, ho⟩ := oddNorm ha hb
    rw [hk] at hd
    have hm : (A*k)^2=4*(D^2*a^2*b^2)+2*(A*x*a^2*k) := by nlinarith only [hd]
    have ht := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ (A*k)^2 by omega)
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : k%2=1))).dvd_of_dvd_mul_right ht
  · have hm : (A*(a^2+b^2))^2=16*(D^2*a^2*b^2)+4*(A*x*a^2*(a^2+b^2)) := by
      nlinarith only [hd]
    have ht := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ (A*(a^2+b^2))^2 by omega)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr he).dvd_of_dvd_mul_right ht

private theorem Angle.transfer (i : Angle A B C K D x a b q) (hi : 2 ∣ a*b)
    {n : ℕ} (hd : 2^n ∣ B*C*(a*b)) : 2^n ∣ K := by
  have ho : ¬2 ∣ a^2+b^2 := by
    intro he
    obtain ⟨ha,hb⟩ := normParity i.red he
    rcases Nat.prime_two.dvd_mul.mp hi with h | h <;> omega
  apply ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left n).dvd_of_dvd_mul_right
  rw [i.area, mul_assoc (B*C)]
  exact hd

private theorem Angle.mid (i : Angle A B C K D x a b q) (hi : 2 ∣ a*b)
    (hC : 2 ∣ C) (hn : ¬16 ∣ K) : ¬4 ∣ B := by
  intro hB
  exact hn (i.transfer hi (n := 4) (mul_dvd_mul (mul_dvd_mul hB hC) hi))

private theorem Frame.next (h : Frame A B C K D x y z q R)
    (i : Angle A B C K D x a b q) (j : Angle B C A K D y c d q)
    (hC : 2 ∣ C) (hn : ¬16 ∣ K) (hi : 2 ∣ a*b) : 2 ∣ c*d := by
  by_contra hj
  have hdiv := mul_dvd_mul (mul_dvd_mul j.sideEven hC) (h.pair i j hi hj)
  exact hn (i.transfer hi (n := 4) hdiv)

#print axioms Angle.sideEven

private theorem oneOdd {m n : ℕ} (h : ¬2 ∣ m*n) : m%2=1 ∧ n%2=1 := by
  have hm : ¬2 ∣ m := fun hd => h (dvd_mul_of_dvd_left hd _)
  have hn : ¬2 ∣ n := fun hd => h (dvd_mul_of_dvd_right hd _)
  omega

private theorem productOdd {l m n : ℕ} (hl : l%2=1) (hm : m%2=1) (hn : n%2=1) :
    (l*m*n)%2=1 := by
  rw [Nat.mul_mod, Nat.mul_mod l m, hl, hm, hn]

private theorem oddImpossible {U V W L : ℕ} (hu : U%2=1) (hv : V%2=1)
    (hw : W%2=1) (hl : L%2=1) (he : U*V+V*W+W*U=L^2) : False := by
  have h := oddSquare (show (U+V+W)%2=1 by omega)
  have h1 := oddSquare hu
  have h2 := oddSquare hv
  have h3 := oddSquare hw
  have h4 := oddSquare hl
  have hsum : (U+V+W)^2=U^2+V^2+W^2+2*L^2 := by nlinarith only [he]
  omega

private theorem Frame.someEven (h : Frame A B C K D x y z q R)
    (i : Angle A B C K D x a b q) (j : Angle B C A K D y c d q)
    (l : Angle C A B K D z e f q) : 2 ∣ a*b ∨ 2 ∣ c*d ∨ 2 ∣ e*f := by
  by_contra! hn
  obtain ⟨ha,hb⟩ := oneOdd hn.1
  obtain ⟨hc,hd⟩ := oneOdd hn.2.1
  obtain ⟨he,hf⟩ := oneOdd hn.2.2
  apply oddImpossible (productOdd ha hd hf) (productOdd hb hc hf)
    (productOdd hb hd he) (productOdd hb hd hf)
  have hx := h.hx
  have hy := h.hy
  have hz := h.hz
  have hr : (a:ℚ)*x*(c*y:ℚ)*f*z+(c*y:ℚ)*(e*z:ℚ)*b*x+(e*z:ℚ)*(a*x:ℚ)*d*y =
      (b:ℚ)*d*f*x*y*z := by
    rw [i.tanEq, j.tanEq, l.tanEq]
    linear_combination (b:ℚ)*d*f*h.heron
  apply Nat.cast_injective (R := ℚ)
  push_cast
  apply mul_right_cancel₀ (show (x:ℚ)*y*z ≠ 0 by positivity)
  linear_combination (b:ℚ)*d*f*hr

theorem Frame.sixteen (h : Frame A B C K D x y z q R)
    (hh : 16*K^2=(x+y+z)*x*y*z) : 16 ∣ K := by
  obtain ⟨a, b, i⟩ := h.angle
  obtain ⟨c, d, j⟩ := h.cycle.angle
  obtain ⟨e, f, l⟩ := h.cycle.cycle.angle
  have hA := i.sideEven
  have hB := j.sideEven
  have hC := l.sideEven
  by_contra hn
  have hij := h.next i j hC hn
  have hjl := h.cycle.next j l hA hn
  have hli := h.cycle.cycle.next l i hB hn
  have hi : 2 ∣ a*b :=
    (h.someEven i j l).elim id (fun h' => h'.elim (hli ∘ hjl) hli)
  have ha := l.mid (hjl (hij hi)) hB hn
  have hb := i.mid hi hC hn
  have hc := j.mid (hij hi) hA hn
  have h₁ := h.a
  have h₂ := h.b
  have h₃ := h.c
  have hx : x%4=2 := by omega
  have hy : y%4=2 := by omega
  have hz : z%4=2 := by omega
  have hk := i.transfer hi (n := 1) (dvd_mul_of_dvd_right hi _)
  have he : K^2 = ((x+y+z)/2)*(x/2)*(y/2)*(z/2) := by
    have hx' : x = 2*(x/2) := by omega
    have hy' : y = 2*(y/2) := by omega
    have hz' : z = 2*(z/2) := by omega
    have hs : (x+y+z)/2=x/2+y/2+z/2 := by omega
    rw [hx', hy', hz'] at hh
    rw [hs]
    nlinarith only [hh]
  have ho := productOdd (show (x+y+z)/2%2=1 by omega) (show x/2%2=1 by omega)
    (show y/2%2=1 by omega)
  have hodd : K^2%2=1 := by
    rw [he, Nat.mul_mod, ho, show z/2%2=1 by omega]
  have heven : 2 ∣ K^2 := dvd_pow hk (by norm_num)
  omega

/-- Every Heronian area is a multiple of three. -/
theorem three (hh : 16*K^2=(x+y+z)*x*y*z) : 3 ∣ K := by
  by_contra hn
  have sq1 (a : ZMod 3) (ha : a ≠ 0) : a^2=1 := ZMod.pow_card_sub_one_eq_one ha
  have hm := congrArg (Nat.cast : ℕ → ZMod 3) hh
  push_cast at hm
  rw [sq1 K (by rwa [Ne, ZMod.natCast_eq_zero_iff])] at hm
  have h16 : (16:ZMod 3)=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff 16 1 3).mpr (by rfl)
  rw [h16, mul_one] at hm
  have hnz := one_ne_zero (α := ZMod 3)
  rw [hm] at hnz
  simp only [ne_eq, mul_eq_zero, not_or] at hnz
  have hp := sq1 _ hnz.1.1.1
  have ha := sq1 _ hnz.1.1.2
  have hb := sq1 _ hnz.1.2
  have hc := sq1 _ hnz.2
  have h3 : (3:ZMod 3)=0 := by simpa using (ZMod.natCast_eq_zero_iff 3 3).mpr (dvd_refl 3)
  have hu : (1:ZMod 3)=x*y+y*z+z*x := by
    linear_combination hm + (y*z:ZMod 3)*ha + (x*z:ZMod 3)*hb + (x*y:ZMod 3)*hc
  have he : (4:ZMod 3)=0 := by linear_combination hp - ha - hb - hc + 2*hu
  exact one_ne_zero (α := ZMod 3) (by linear_combination he - h3)

#print axioms Frame.sixteen
#print axioms three

/-- The divisibility assertion of A231174. The assumptions are the strict
triangle inequalities, positive integral area, Heron, and Euler's identity
with an integral distance D. Neither symmetry nor primitivity is assumed. -/
theorem area {A B C K D : ℕ} (ha : A < B+C) (hb : B < C+A) (hc : C < A+B)
    (hK : 0 < K)
    (heron : 16*(K:ℚ)^2=(A+B+C:ℚ)*(B+C-A)*(C+A-B)*(A+B-C))
    (euler : (D:ℚ)^2=(A*B*C/(4*(K:ℚ)))*((A*B*C/(4*(K:ℚ)))-4*K/(A+B+C))) :
    2 ∣ A ∧ 2 ∣ B ∧ 2 ∣ C ∧ 48 ∣ K := by
  let x := B+C-A
  let y := C+A-B
  let z := A+B-C
  let P : ℚ := A+B+C
  let q : ℚ := 4*K/P
  let R : ℚ := A*B*C/(4*(K:ℚ))
  have hx : (x:ℚ)=(B+C:ℚ)-A := by unfold x; rw [Nat.cast_sub ha.le, Nat.cast_add]
  have hy : (y:ℚ)=(C+A:ℚ)-B := by unfold y; rw [Nat.cast_sub hb.le, Nat.cast_add]
  have hz : (z:ℚ)=(A+B:ℚ)-C := by unfold z; rw [Nat.cast_sub hc.le, Nat.cast_add]
  have hS : (x+y+z:ℚ)=P := by rw [hx, hy, hz]; unfold P; ring
  have hh : 16*(K:ℚ)^2=(x+y+z:ℚ)*x*y*z := by rw [hS, hx, hy, hz]; exact heron
  have hh' : 16*K^2=(x+y+z)*x*y*z := by exact_mod_cast hh
  have ha' : 0 < A := by omega
  have hP : 0 < P := by unfold P; positivity
  have hq : q*P = 4*K := div_mul_cancel₀ _ hP.ne'
  have hR : 4*K*R=(A:ℚ)*B*C := mul_div_cancel₀ _ (by positivity)
  have ht : q^2*(x+y+z)=(x:ℚ)*y*z := by
    rw [hS] at hh ⊢
    apply mul_left_cancel₀ hP.ne'
    linear_combination (q*P+4*K)*hq + hh
  have hf : Frame A B C K D x y z q R := by
    refine ⟨Nat.sub_pos_of_lt ha, Nat.sub_pos_of_lt hb, Nat.sub_pos_of_lt hc,
      by unfold q; positivity, by omega, by omega, by omega, ht, ?_, hR, euler⟩
    apply mul_right_cancel₀ hP.ne'
    rw [hx, hy, hz]
    rw [hS, hx, hy, hz] at ht
    unfold P at hq ht ⊢
    linear_combination 8*R*hq + 8*hR + ht
  obtain ⟨_, _, i⟩ := hf.angle
  obtain ⟨_, _, j⟩ := hf.cycle.angle
  obtain ⟨_, _, l⟩ := hf.cycle.cycle.angle
  exact ⟨i.sideEven, j.sideEven, l.sideEven,
    (show Nat.Coprime 3 16 by norm_num [Nat.Coprime]).mul_dvd_of_dvd_of_dvd
      (three hh') (hf.sixteen hh')⟩

#print axioms area

end AreaFortyEight
end
