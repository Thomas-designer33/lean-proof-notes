/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A350378, A350379. A prime distance between the incenter and the
  circumcenter forces a Heronian triangle to be isosceles.
-/
module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PrimeCenters

/-- A divisor of a prime square has only two nontrivial possibilities. -/
private theorem divisor {p n : ℕ} (hp : p.Prime) (hd : n ∣ p^2) :
    n = 1 ∨ n = p ∨ n = p^2 := by
  by_cases h : p ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [sq] at hd
    have hm := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    rcases hp.eq_one_or_self_of_dvd m hm with h1 | h2
    · exact Or.inr (Or.inl (by rw [h1, mul_one]))
    · exact Or.inr (Or.inr (by rw [h2, sq]))
  · exact Or.inl (((hp.coprime_iff_not_dvd.mpr h).symm.pow_right 2).eq_one_of_dvd hd)

private theorem fraction {x : ℚ} (h : 0 < x) :
    ∃ u H : ℕ, 0 < u ∧ 0 < H ∧ u.Coprime H ∧ x*H = u := by
  refine ⟨x.num.natAbs, x.den, ?_, x.den_pos, x.reduced, ?_⟩
  · have hn := Rat.num_pos.mpr h
    omega
  · have he := (div_eq_iff (show (x.den:ℚ) ≠ 0 by exact_mod_cast x.den_ne_zero)).mp
      x.num_div_den
    rw [← he]
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h.le)]

/-- The legs are the numerator of a sine and the absolute numerator of
the corresponding cosine. -/
structure Arc (u v H : ℕ) : Prop where
  pos : 0 < u
  den : 0 < H
  reduced : u.Coprime H
  circle : u^2+v^2=H^2

variable {p u v H j k : ℕ}

private theorem squareMod (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  have h : (a%2)^2 = a%2 := by
    have ha : a%2 ≤ 1 := by omega
    exact le_antisymm (by simpa only [sq, mul_one] using Nat.mul_le_mul_left (a%2) ha)
      (Nat.le_self_pow (by norm_num) _)
  have he : a^2 = 4 * (a/2 * (a/2 + a%2)) + a%2 := by
    calc
      a^2 = (2*(a/2) + a%2)^2 := congrArg (· ^ 2) (Nat.div_add_mod a 2).symm
      _ = _ := by nlinarith only [h]
  omega

theorem Arc.odd (a : Arc u v H) : Nat.Coprime 2 H := by
  apply Nat.coprime_two_left.mpr
  rw [Nat.odd_iff]
  by_contra he
  have h := a.circle
  have hs := squareMod u
  have ht := squareMod v
  have hw := squareMod H
  have hu : 2 ∣ u := by omega
  have hd : 2 ∣ H := by omega
  exact Nat.prime_two.not_dvd_one (a.reduced.gcd_eq_one ▸ Nat.dvd_gcd hu hd)

theorem Arc.coprime (a : Arc u v H) : v.Coprime H := by
  apply Nat.coprime_of_dvd
  intro q hq hv hh
  have hu : q ∣ u^2 := by
    apply (Nat.dvd_add_left (dvd_pow hv (by norm_num : 2 ≠ 0))).mp
    rw [a.circle]
    exact dvd_pow hh (by norm_num)
  exact hq.not_dvd_one (a.reduced.gcd_eq_one ▸ Nat.dvd_gcd (hq.dvd_of_dvd_pow hu) hh)

#print axioms Arc.odd

private theorem wholePower {a b : ℕ} (hp : p.Prime) (hh : H ∣ p^2)
    (h : H^2 ∣ a*b) (hne : ¬ H^2 ∣ a) (hH : H ≠ 1)
    (hs : H.Coprime (a+b)) : H^2 ∣ b := by
  have hc {z : ℕ} (hz : ¬p ∣ z) : (H^2).Coprime z :=
    (Nat.Coprime.coprime_dvd_left hh ((hp.coprime_iff_not_dvd.mpr hz).pow_left 2)).pow_left 2
  have hph : p ∣ H := by
    rcases divisor hp hh with he | he | he
    · contradiction
    · rw [he]
    · rw [he]; exact dvd_pow_self _ (by norm_num)
  by_cases ha : p ∣ a
  · have hb : ¬p ∣ b := by
      intro hb
      exact hp.not_dvd_one (hs.gcd_eq_one ▸ Nat.dvd_gcd hph (Nat.dvd_add ha hb))
    exact False.elim (hne ((hc hb).dvd_of_dvd_mul_right h))
  · exact (hc ha).dvd_of_dvd_mul_left h

/-- A primitive right triangle with hypotenuse p or p² is unique
up to swapping its legs. The two factors are a difference and a sum. -/
private theorem swap (a : Arc u v H) (b : Arc j k H) (hp : p.Prime)
    (hh : H ∣ p^2) (huj : j < u) : u = k ∧ v = j := by
  have ha := a.circle
  have hb := b.circle
  have hvk : v < k := by nlinarith
  have hpos : v*j < u*k := by nlinarith [mul_lt_mul_of_pos_right hvk b.pos]
  have hsum : u*k + v*j ≤ H^2 := by
    nlinarith [sq_nonneg ((u:ℤ)-k), sq_nonneg ((v:ℤ)-j)]
  have hle : u ≤ H := by nlinarith
  have hk : k < H := by nlinarith [b.pos]
  have hlt : u*k < H^2 := by
    rw [sq]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hle hk (Nat.zero_le _) a.den
  have hdiff : ¬H^2 ∣ u*k-v*j :=
    fun h => (Nat.le_of_dvd (by omega) h).not_gt (by omega)
  have hprod : H^2 ∣ (u*k-v*j)*(u*k+v*j) := by
    refine ⟨u^2-j^2, ?_⟩
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub hpos.le, Nat.cast_sub (Nat.pow_le_pow_left huj.le 2)]
    have h₁ : (u:ℤ)^2 + (v:ℤ)^2 = (H:ℤ)^2 := by exact_mod_cast ha
    have h₂ : (j:ℤ)^2 + (k:ℤ)^2 = (H:ℤ)^2 := by exact_mod_cast hb
    linear_combination (u:ℤ)^2 * h₂ - (j:ℤ)^2 * h₁
  have hH : H ≠ 1 := by have := b.pos; omega
  have hs : H.Coprime (u*k-v*j+(u*k+v*j)) := by
    rw [show u*k-v*j+(u*k+v*j) = 2*(u*k) by omega]
    exact (a.odd.mul_left (a.reduced.mul_left b.coprime)).symm
  have hd := wholePower hp hh hprod hdiff hH hs
  have he := le_antisymm hsum (Nat.le_of_dvd (by omega) hd)
  have h₁ : (u:ℤ)^2 + (v:ℤ)^2 = (H:ℤ)^2 := by exact_mod_cast ha
  have h₂ : (j:ℤ)^2 + (k:ℤ)^2 = (H:ℤ)^2 := by exact_mod_cast hb
  have h₃ : (u:ℤ)*k + (v:ℤ)*j = (H:ℤ)^2 := by exact_mod_cast he
  have hz : ((u:ℤ)-k)^2 + ((v:ℤ)-j)^2 = 0 := by
    linear_combination h₁ + h₂ - 2*h₃
  have hh₁ := sq_nonneg ((u:ℤ)-k)
  have hh₂ := sq_nonneg ((v:ℤ)-j)
  have hz₁ : ((u:ℤ)-k)^2 = 0 := by linarith only [hz, hh₁, hh₂]
  have hz₂ : ((v:ℤ)-j)^2 = 0 := by linarith only [hz, hh₁, hh₂]
  rw [sq_eq_zero_iff, sub_eq_zero] at hz₁ hz₂
  exact ⟨by exact_mod_cast hz₁, by exact_mod_cast hz₂⟩

theorem Arc.unique (a : Arc u v H) (b : Arc j k H) (hp : p.Prime)
    (hh : H ∣ p^2) : u = j ∨ u = k ∧ v = j := by
  rcases lt_trichotomy j u with h | h | h
  · exact Or.inr (swap a b hp hh h)
  · exact Or.inl h.symm
  · obtain ⟨h₁,h₂⟩ := swap b a hp hh h
    exact Or.inr ⟨h₂.symm, h₁.symm⟩

#print axioms Arc.unique

/-- In a reduced half-angle formula the denominator of twice the
inradius divides the numerator of the sine. -/
private theorem rationalArc {x F G : ℕ} {q : ℚ}
    (hx : 0 < x) (hq : 0 < q) (hf : q*G = F)
    (hfg : F.Coprime G) :
    ∃ u v H : ℕ, Arc u v H ∧ G ∣ u ∧
      2*q*x*H = u*((x:ℚ)^2+q^2) := by
  let B := (x:ℚ)^2+q^2
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨u, H, hu, hH, hc, h⟩ := fraction (show 0 < 2*q*x/B by positivity)
  rw [div_mul_eq_mul_div, div_eq_iff hB.ne'] at h
  have hs : (u:ℚ)^2 + (((x:ℚ)^2-q^2)*H/B)^2 = H^2 := by
    rw [div_pow, add_comm, ← eq_sub_iff_add_eq]
    apply (div_eq_iff (by positivity)).mpr
    dsimp [B] at *
    linear_combination -(2*q*x*H + (u:ℚ)*(x^2+q^2)) * h
  have hs' : u^2 ≤ H^2 := by
    have hh : (u:ℚ)^2 ≤ H^2 := by linarith [sq_nonneg (((x:ℚ)^2-q^2)*H/B)]
    exact_mod_cast hh
  have hi : IsSquare ((↑(H^2-u^2 : ℕ)):ℚ) := by
    rw [Nat.cast_sub hs', Nat.cast_pow, Nat.cast_pow]
    refine ⟨((x:ℚ)^2-q^2)*H/B, ?_⟩
    rw [← sq]
    linarith only [hs]
  obtain ⟨v, hv⟩ := Rat.isSquare_natCast_iff.mp hi
  rw [← sq] at hv
  refine ⟨u, v, H, ⟨hu, hH, hc, by omega⟩, ?_, h⟩
  have hp : u*F^2 + u*x^2*G^2 = 2*F*x*H*G := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [← hf]
    dsimp [B] at h
    linear_combination -(G:ℚ)^2 * h
  apply (hfg.symm.pow_right 2).dvd_of_dvd_mul_right
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self G (by norm_num : 2 ≠ 0))
    (u*x^2))).mp
  rw [hp]
  exact dvd_mul_left _ _

variable {q R : ℚ} {x y z F G : ℕ}

/-- Twice the tangent lengths x,y,z, twice the inradius q, and the
circumradius R. These data are invariant under cycling the vertices. -/
structure Frame (p : ℕ) (q R : ℚ) (x y z : ℕ) : Prop where
  prime : p.Prime
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hq : 0 < q
  hR : 0 < R
  heron : q^2*(x+y+z) = (x:ℚ)*y*z
  radius : 8*R*q*(x+y+z) = (y+z:ℚ)*(z+x)*(x+y)
  euler : (p:ℚ)^2 = R*(R-q)

theorem Frame.cycle (f : Frame p q R x y z) : Frame p q R y z x := by
  exact ⟨f.prime, f.hy, f.hz, f.hx, f.hq, f.hR,
    by linear_combination f.heron, by linear_combination f.radius, f.euler⟩

structure Sine (p G : ℕ) (q R : ℚ) (x y z H : ℕ) : Prop where
  data : ∃ u v : ℕ, Arc u v H ∧ G ∣ u ∧ 2*q*x*H = u*((x:ℚ)^2+q^2) ∧
    (y+z:ℚ)*H = 4*R*u
  dvd : H ∣ p^2

/-- Clear Euler's identity after inserting the sine. Oddness and
coprimality remove every factor except the square of the prime. -/
theorem Frame.sine (f : Frame p q R x y z) (hf : q*G = F) (hfg : F.Coprime G) :
    ∃ H, Sine p G q R x y z H := by
  obtain ⟨u, v, H, a, hGu, hs⟩ := rationalArc f.hx f.hq hf hfg
  have hx := f.hx
  have hy := f.hy
  have hz := f.hz
  have hq := f.hq
  have he : 8*R*q*x = (y+z:ℚ)*(x^2+q^2) := by
    apply mul_left_cancel₀ (show (x+y+z:ℚ) ≠ 0 by positivity)
    linear_combination (x:ℚ)*f.radius - (y+z:ℚ)*f.heron
  have hR : (y+z:ℚ)*H = 4*R*u := by
    apply mul_right_cancel₀ (show (x:ℚ)^2+q^2 ≠ 0 by positivity)
    linear_combination 4*R*hs - (H:ℚ)*he
  refine ⟨H, ⟨u, v, a, hGu, hs, hR⟩, ?_⟩
  have hE : (16*G*u^2)*p^2 + 4*((y+z)*H)*F*u = G*((y+z)*H)^2 := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [hR, ← hf, f.euler]
    ring
  have hcop : H.Coprime (16*G*u^2) := by
    have hc : H.Coprime 16 := by simpa using a.odd.symm.pow_right 4
    exact (hc.mul_right (Nat.Coprime.coprime_dvd_right hGu a.reduced.symm)).mul_right
      (a.reduced.symm.pow_right 2)
  apply hcop.dvd_of_dvd_mul_left
  have hm : H ∣ (y+z)*H := dvd_mul_left _ _
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm 4) F) u)).mp
  rw [hE]
  exact dvd_mul_of_dvd_right (dvd_pow hm (by norm_num)) _

#print axioms Frame.sine

theorem Sine.unit (a : Sine p G q R x y z H) (h : H = 1) :
    G = 1 ∧ (x:ℚ) = q := by
  obtain ⟨u, v, hu, hG, hs, _⟩ := a.data
  have he := hu.circle
  have hu' : u = 1 := by rw [h] at he; nlinarith [hu.pos]
  rw [hu'] at hG
  rw [hu', h, Nat.cast_one] at hs
  exact ⟨Nat.eq_one_of_dvd_one hG, sub_eq_zero.mp
    (sq_eq_zero_iff.mp (show ((x:ℚ)-q)^2 = 0 by linarith only [hs]))⟩

private theorem Sine.two (a : Sine p G q R x y z H) (hp : p = 2) : H = 1 := by
  obtain ⟨u, v, hu, _⟩ := a.data
  exact (hu.odd.symm.pow_right 2).eq_one_of_dvd (hp ▸ a.dvd)

theorem Frame.large (f : Frame p q R x y z) (a : Sine p G q R x y z H)
    (b : Sine p G q R y z x j) : 3 ≤ p := by
  by_contra h
  have hp := f.prime.two_le
  have hp2 : p = 2 := by omega
  have he := f.heron
  rw [(a.unit (a.two hp2)).2, (b.unit (b.two hp2)).2] at he
  have hq := f.hq
  linarith only [he, show 0 < q^3 by positivity]

/-- If twice the inradius is integral, Euler's equation first makes R
integral and then forces it to be the larger divisor p². -/
theorem Frame.integral (f : Frame p q R x y z) (hi : q = F) :
    R = (p:ℚ)^2 ∧ q = (p:ℚ)^2 - 1 := by
  obtain ⟨M, N, hM, hN, hMN, hR⟩ := fraction f.hR
  have h : M^2 = N*(p^2*N+M*F) := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [← hR, ← hi, f.euler]
    ring
  have hN1 := (hMN.symm.pow_right 2).eq_one_of_dvd (show N ∣ M^2 from ⟨_, h⟩)
  rw [hN1, Nat.cast_one, mul_one] at hR
  rw [hN1, mul_one, one_mul] at h
  have hd : M ∣ p^2 :=
    (Nat.dvd_add_left (dvd_mul_right M F)).mp (h ▸ dvd_pow_self M (by norm_num : 2 ≠ 0))
  have hF : 0 < F := by exact_mod_cast (show (0:ℚ) < F from hi ▸ f.hq)
  have hgt : p < M := by nlinarith
  have he : M = p^2 := by
    have hp := f.prime.two_le
    rcases divisor f.prime hd with he | he | he <;> omega
  rw [he, Nat.cast_pow] at hR
  have hq : R-q = 1 := by
    apply mul_left_cancel₀ f.hR.ne'
    rw [← f.euler, hR, mul_one]
  exact ⟨hR, by linarith only [hR, hq]⟩

#print axioms Frame.integral

/-- When q is integral the triangle is acute. Indeed, x ≤ q would
give (y+z)² ≥ 4q²+4q(y+z), but y+z ≤ 4R ≤ 9q/2. -/
theorem Frame.acute (f : Frame p q R x y z) (a : Sine p G q R x y z H)
    (hp : 3 ≤ p) (hi : q = F) : q < x := by
  obtain ⟨u, v, hu, _, _, hs⟩ := a.data
  have huH : (u:ℚ) ≤ H := by exact_mod_cast (show u ≤ H by nlinarith [hu.circle])
  have hq := f.hq
  have hx : (0:ℚ) < x := by exact_mod_cast f.hx
  have hR := f.hR
  have hH := hu.den
  have hsize : (y+z:ℚ) ≤ 4*R := by
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < H by positivity)
    rw [hs]
    exact mul_le_mul_of_nonneg_left huH (by positivity)
  have hmax : 2*(y+z:ℚ) ≤ 9*q := by
    obtain ⟨h₁,h₂⟩ := f.integral hi
    have hp' : (3:ℚ) ≤ p := by exact_mod_cast hp
    nlinarith only [hsize, h₁, h₂, hp']
  by_contra! h
  have hyz : (0:ℚ) ≤ y+z := by positivity
  have hprod : q^2 + q*(y+z) ≤ (y:ℚ)*z := by
    apply le_of_mul_le_mul_left _ hx
    linear_combination f.heron + (q*(y+z)) * h
  linarith only [sq_nonneg ((y:ℚ)-z), hprod, mul_le_mul_of_nonneg_right hmax hyz,
    mul_le_mul_of_nonneg_right hmax hq.le, sq_pos_of_pos hq]

theorem Sine.nontrivial (a : Sine p G q R x y z H) (f : Frame p q R x y z)
    (hp : 3 ≤ p) (hf : q*G = F) : H ≠ 1 := by
  intro h
  obtain ⟨hG, hx⟩ := a.unit h
  rw [hG, Nat.cast_one, mul_one] at hf
  exact (f.acute a hp hf).ne hx.symm

#print axioms Frame.acute

/-- For acute triangles the absolute cosine is positive, and it
cannot be the sine at another vertex: the third angle would be right. -/
private theorem noSwap (f : Frame p q R x y z) (hx : q < x)
    (hy : q < y) (hz : q < z) (a : Arc u j H)
    (hs : 2*q*x*H = u*((x:ℚ)^2+q^2)) (ht : 2*q*y*H = j*((y:ℚ)^2+q^2)) :
    False := by
  have hq := f.hq
  have hH := a.den
  have hcircle : (u:ℚ)^2+(j:ℚ)^2=(H:ℚ)^2 := by exact_mod_cast a.circle
  have hc : ((x:ℚ)^2-q^2)*H = j*((x:ℚ)^2+q^2) := by
    have hpos : 0 < (x:ℚ)^2-q^2 := by nlinarith
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    linear_combination -((x:ℚ)^2+q^2)^2 * hcircle -
      (2*q*x*H+u*((x:ℚ)^2+q^2)) * hs
  have hfac : ((x:ℚ)*y-q*x-q^2-q*y) * (x*y-q*x+q^2+q*y) = 0 := by
    apply mul_right_cancel₀ (show (H:ℚ) ≠ 0 by positivity)
    linear_combination ((y:ℚ)^2+q^2)*hc - ((x:ℚ)^2+q^2)*ht
  have hpos : 0 < (x:ℚ)*y-q*x+q^2+q*y := by
    nlinarith [mul_pos (hq.trans hx) (sub_pos.mpr hy)]
  have hr := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
  have he : q*((x:ℚ)+y)*(z-q)=0 := by
    linear_combination -f.heron - (z:ℚ)*hr
  exact (show 0 < q*((x:ℚ)+y)*(z-q) by
    exact mul_pos (mul_pos hq (add_pos (hq.trans hx) (hq.trans hy))) (sub_pos.mpr hz)).ne' he

/-- Two equal denominators force equal sides. -/
theorem Frame.matching (f : Frame p q R x y z) (hf : q*G = F)
    (a : Sine p G q R x y z H) (b : Sine p G q R y z x H)
    (c : Sine p G q R z x y k) : x = y := by
  have hp := f.large a b
  obtain ⟨u, v, hu, hGu, hs, h₁⟩ := a.data
  obtain ⟨w, t, hw, hGw, ht, h₂⟩ := b.data
  rcases hu.unique hw f.prime a.dvd with he | ⟨_, hv⟩
  · rw [he] at h₁
    have hH := hu.den
    have he' : (y+z:ℚ) = z+x :=
      mul_right_cancel₀ (show (H:ℚ) ≠ 0 by positivity) (h₁.trans h₂.symm)
    exact_mod_cast (show (x:ℚ) = y by linarith only [he'])
  · subst w
    have hG := Nat.eq_one_of_dvd_one (show G ∣ 1 by
      have hd : G ∣ H^2 := hu.circle ▸ Nat.dvd_add (dvd_pow hGu (by norm_num : 2 ≠ 0))
        (dvd_pow hGw (by norm_num : 2 ≠ 0))
      exact (hu.reduced.pow_right 2).gcd_eq_one ▸ Nat.dvd_gcd hGu hd)
    rw [hG, Nat.cast_one, mul_one] at hf
    exact (noSwap f (f.acute a hp hf) (f.cycle.acute b hp hf)
      (f.cycle.cycle.acute c hp hf) hu hs ht).elim

#print axioms Frame.matching

/-- Three denominators have only two possible values. Subtracting
their common quadratic equation gives the pigeonhole step. -/
theorem Frame.isosceles (f : Frame p q R x y z) : x = y ∨ y = z ∨ z = x := by
  obtain ⟨F, G, _, _, hc, hf⟩ := fraction f.hq
  obtain ⟨A, a⟩ := f.sine hf hc
  obtain ⟨B, b⟩ := f.cycle.sine hf hc
  obtain ⟨C, c⟩ := f.cycle.cycle.sine hf hc
  have hp := f.large a b
  have poly (H : ℕ) (he : H ≠ 1) (hd : H ∣ p^2) :
      ((H:ℤ)-p)*(H-(p:ℤ)^2) = 0 := by
    rcases (divisor f.prime hd).resolve_left he with h | h <;> simp [h]
  have ha := poly _ (a.nontrivial f hp hf) a.dvd
  have hb := poly _ (b.nontrivial f.cycle hp hf) b.dvd
  have hcc := poly _ (c.nontrivial f.cycle.cycle hp hf) c.dvd
  have he : ((A:ℤ)-B)*(B-(C:ℤ))*(C-(A:ℤ)) = 0 := by
    linear_combination ((C:ℤ)-B)*ha + ((A:ℤ)-C)*hb + ((B:ℤ)-A)*hcc
  simp only [mul_eq_zero, sub_eq_zero, Int.ofNat_inj] at he
  rcases he with (e | e) | e
  · subst B; exact Or.inl (f.matching hf a b c)
  · subst C; exact Or.inr (Or.inl (f.cycle.matching hf b c a))
  · subst A; exact Or.inr (Or.inr (f.cycle.cycle.matching hf c a b))

/-- The observation of A350378 and A350379. In fact, it suffices
to assume a positive rational area, with no integrality hypothesis. -/
theorem isosceles {a b c p : ℕ} {K : ℚ} (hp : p.Prime)
    (ha : a < b+c) (hb : b < c+a) (hc : c < a+b) (hK : 0 < K)
    (heron : 16*K^2 = (a+b+c:ℚ)*(b+c-a)*(c+a-b)*(a+b-c))
    (euler : (p:ℚ)^2 = (a*b*c/(4*K))*((a*b*c/(4*K))-4*K/(a+b+c))) :
    a = b ∨ b = c ∨ c = a := by
  let x := b+c-a
  let y := c+a-b
  let z := a+b-c
  let S : ℚ := a+b+c
  let q := 4*K/S
  let R : ℚ := a*b*c/(4*K)
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hc' : 0 < c := by omega
  have hS : 0 < S := by unfold S; positivity
  have hq : q*S = 4*K := div_mul_cancel₀ _ hS.ne'
  have hR : 4*K*R = (a:ℚ)*b*c := mul_div_cancel₀ _ (by positivity)
  have hx : (x:ℚ) = (b+c:ℚ)-a := by unfold x; rw [Nat.cast_sub ha.le, Nat.cast_add]
  have hy : (y:ℚ) = (c+a:ℚ)-b := by unfold y; rw [Nat.cast_sub hb.le, Nat.cast_add]
  have hz : (z:ℚ) = (a+b:ℚ)-c := by unfold z; rw [Nat.cast_sub hc.le, Nat.cast_add]
  have he : (x+y+z:ℚ) = S := by rw [hx, hy, hz]; unfold S; ring
  have hf : Frame p q R x y z := by
    refine ⟨hp, Nat.sub_pos_of_lt ha, Nat.sub_pos_of_lt hb, Nat.sub_pos_of_lt hc,
      by unfold q; positivity, by unfold R; positivity, ?_, ?_, euler⟩
    · rw [he, hx, hy, hz]
      apply mul_left_cancel₀ hS.ne'
      change 16*K^2 = S*(b+c-a)*(c+a-b)*(a+b-c) at heron
      linear_combination (q*S+4*K)*hq + heron
    · rw [he, hx, hy, hz]
      linear_combination 8*R*hq + 8*hR
  have := hf.isosceles
  unfold x y z at this
  omega

#print axioms Frame.isosceles
#print axioms isosceles

end PrimeCenters
end
