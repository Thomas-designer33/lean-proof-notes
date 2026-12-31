/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A352314, A352315. The isosceles case via a normalized right triangle.
-/
module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TwinRadii

/-- The area K, radii r,R and positive distance d for sides m,m,c.
The equations are Heron's formula, the two radii and Euler's formula. -/
structure Triangle (m c d : ℕ) (K r R : ℝ) : Prop where
  base : 0 < c
  strict : c < 2*m
  gap : 0 < d
  area : 0 < K
  heron : (4*K)^2 = (c:ℝ)^2 * (4*(m:ℝ)^2 - (c:ℝ)^2)
  incircle : r * (2*m+c) = 2*K
  circumcircle : 4*K*R = (m:ℝ)^2*c
  euler : (d:ℝ)^2 = R*(R-2*r)

variable {m c d : ℕ} {K r R : ℝ}

/-- Elimination of the real-valued data. All variables in the conclusion
are integers, and no integrality of the area has been assumed. -/
theorem Triangle.equation (h : Triangle m c d K r R) :
    (d:ℤ)^2 * (4*(m:ℤ)^2 - (c:ℤ)^2) = (m:ℤ)^2 * ((m:ℤ)-c)^2 := by
  have hc : (0:ℝ) < c := by exact_mod_cast h.base
  have hR : R^2 * (4*(m:ℝ)^2 - (c:ℝ)^2) = (m:ℝ)^4 := by
    apply mul_left_cancel₀ (show (c:ℝ)^2 ≠ 0 by positivity)
    linear_combination -R^2 * h.heron + (4*K*R + (m:ℝ)^2*c) * h.circumcircle
  have hRr : 2*R*r*(2*m+c) = (m:ℝ)^2*c := by
    linear_combination 2*R * h.incircle + h.circumcircle
  have he : (d:ℝ)^2 * (4*(m:ℝ)^2 - (c:ℝ)^2) = (m:ℝ)^2 * ((m:ℝ)-c)^2 := by
    linear_combination (4*(m:ℝ)^2 - (c:ℝ)^2) * h.euler + hR - (2*(m:ℝ)-c) * hRr
  exact_mod_cast he

#print axioms Triangle.equation

private theorem reducePair {m c : ℕ} (hc : 0 < c) :
    ∃ g x y : ℕ, 0 < g ∧ m = g*x ∧ c = g*y ∧ Nat.Coprime x y ∧ g = m.gcd c := by
  have hg : 0 < m.gcd c := Nat.gcd_pos_of_pos_right m hc
  exact ⟨_, _, _, hg, (Nat.mul_div_cancel' (Nat.gcd_dvd_left m c)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right m c)).symm,
    Nat.coprime_div_gcd_div_gcd hg, rfl⟩

/-- Squares modulo four via the quotient and remainder by two. -/
private theorem squareMod (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  have h : (a%2)^2 = a%2 := by
    have ha : a%2 ≤ 1 := by omega
    exact le_antisymm (by simpa only [sq, mul_one] using Nat.mul_le_mul_left (a%2) ha) (Nat.le_self_pow (by norm_num) _)
  have he : a^2 = 4 * (a/2 * (a/2 + a%2)) + a%2 := by
    calc
      a^2 = (2*(a/2) + a%2)^2 := congrArg (· ^ 2) (Nat.div_add_mod a 2).symm
      _ = _ := by nlinarith only [h]
  omega

private theorem halves {x y z : ℕ} (hz : z^2 + y^2 = 4*x^2) :
    ∃ b h : ℕ, y = 2*b ∧ z = 2*h ∧ b^2+h^2=x^2 := by
  have hy := squareMod y
  have hx := squareMod z
  refine ⟨y/2, z/2, by omega, by omega, ?_⟩
  have h₁ : y = 2*(y/2) := by omega
  have h₂ : z = 2*(z/2) := by omega
  rw [h₁, h₂] at hz
  nlinarith only [hz]

private theorem coprimeLeg {x y g e : ℕ}
    (hxy : Nat.Coprime x y) (hz : (g*e)^2 + y^2 = 4*x^2) : Nat.Coprime e x := by
  apply Nat.coprime_of_dvd
  intro p hp he hx
  have hym : p ∣ y^2 := by
    apply (Nat.dvd_add_right (dvd_pow (dvd_mul_of_dvd_right he g) (by norm_num : 2 ≠ 0))).mp
    rw [hz]
    exact dvd_mul_of_dvd_right (dvd_pow hx (by norm_num)) _
  have hy := hp.dvd_of_dvd_pow hym
  exact hp.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd hx hy)

/-- In the two reduced ratios m : c = x : y and gcd(m,c) : d = g : n,
n divides x times the absolute difference of x and y. -/
private theorem normalize {k g n x y : ℕ}
    (h : Triangle (k*g*x) (k*g*y) (k*n) K r R)
    (hk : 0 < k) (hg : 0 < g) (hc : Nat.Coprime g n) :
    ∃ e : ℕ, x * ((x:ℤ)-y).natAbs = n*e ∧ (g*e)^2 + y^2 = 4*x^2 := by
  let w := ((x:ℤ)-y).natAbs
  have hn : 0 < n := Nat.pos_of_mul_pos_left h.gap
  have he : (g*(x*w))^2 + (n*y)^2 = (2*n*x)^2 := by
    apply Int.ofNat_inj.mp
    push_cast
    have hw : (w:ℤ)^2 = ((x:ℤ)-y)^2 := by rw [Int.natCast_natAbs, sq_abs]
    have heq := h.equation
    push_cast at heq
    apply mul_left_cancel₀ (show (k:ℤ)^4 * g^2 ≠ 0 by positivity)
    linear_combination -heq + (k:ℤ)^4 * g^4 * x^2 * hw
  have hd : n ∣ x*w := by
    apply hc.symm.dvd_of_dvd_mul_left
    apply (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp
    apply (Nat.dvd_add_left (pow_dvd_pow_of_dvd (dvd_mul_right n y) 2)).mp
    rw [he]
    exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (dvd_mul_left n 2) x) 2
  obtain ⟨e, hne⟩ := hd
  refine ⟨e, hne, ?_⟩
  rw [hne] at he
  apply mul_left_cancel₀ (show n^2 ≠ 0 by positivity)
  nlinarith only [he]

/-- A common divisor of the height and x-y can only come from 4-1. -/
private theorem onlyThree {e g x y : ℕ} (hx : e.Coprime x)
    (hz : (g*e)^2 + y^2 = 4*x^2) (hd : e ∣ ((x:ℤ)-y).natAbs) : e ∣ 3 := by
  have he : (e:ℤ) ∣ (x:ℤ) - y := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  obtain ⟨t, ht⟩ := he
  have hz' : ((g:ℤ)*e)^2 + (y:ℤ)^2 = 4*(x:ℤ)^2 := by exact_mod_cast hz
  have h3 : (e:ℤ) ∣ (x:ℤ)^2 * 3 := by
    refine ⟨(g:ℤ)^2*e - t*(x+y), ?_⟩
    linear_combination -hz' - ((x:ℤ)+y)*ht
  exact (hx.pow_right 2).dvd_of_dvd_mul_left (by exact_mod_cast h3)

private theorem formulas {k g x b h e : ℕ}
    (ht : Triangle (k*g*x) (k*g*(2*b)) d K r R)
    (hk : 0 < k) (hg : 0 < g) (hb : 0 < b) (hxb : b < x)
    (hh : g*e = 2*h) (hp : b^2+h^2=x^2) :
    K = ((k:ℝ)*g)^2*b*h ∧ e*R = (k:ℝ)*x^2 ∧ e*r = (k:ℝ)*(2*b*(x-b : ℕ)) := by
  have hP : (b:ℝ)^2+(h:ℝ)^2=(x:ℝ)^2 := by exact_mod_cast hp
  have hE : (g:ℝ)*e = 2*h := by exact_mod_cast hh
  have ha := ht.heron
  have hi := ht.incircle
  have ho := ht.circumcircle
  push_cast at ha hi ho
  have hK : K = ((k:ℝ)*g)^2*b*h := by
    apply (sq_eq_sq₀ ht.area.le (by positivity)).mp
    linear_combination ha / 16 - ((k:ℝ)*g)^4 * b^2 * hP
  rw [hK] at ho hi
  refine ⟨hK, ?_, ?_⟩
  · apply mul_left_cancel₀ (show (2:ℝ)*k^2*g^3*b ≠ 0 by positivity)
    linear_combination ho + 2*(k:ℝ)^2*g^2*b*R*hE
  · rw [Nat.cast_sub hxb.le]
    apply mul_left_cancel₀ (show (2:ℝ)*k*g*(x+b) ≠ 0 by positivity)
    linear_combination (e:ℝ)*hi + 2*(k:ℝ)^2*g*b*h*hE + 4*(k:ℝ)^2*g*b*hP

private theorem coprimeSmall {x b e : ℕ} (hb : b < x) (hx : e.Coprime x)
    (hd : e ∣ ((x:ℤ)-↑(2*b:ℕ)).natAbs) :
    e.Coprime (2*b*(x-b)) := by
  have hid : ((x:ℤ)-↑(2*b:ℕ)).natAbs^2 + 2 * (2*b*(x-b)) = x^2 := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    push_cast [Nat.cast_sub hb.le]
    ring
  apply Nat.coprime_of_dvd
  intro p hp he hn
  have hdv : p ∣ x^2 := hid ▸ Nat.dvd_add (dvd_pow (he.trans hd) (by norm_num : 2 ≠ 0))
    (dvd_mul_of_dvd_right hn 2)
  exact hp.not_dvd_one (hx.gcd_eq_one ▸ Nat.dvd_gcd he (hp.dvd_of_dvd_pow hdv))

/-- k is the common factor of all sides and the distance. The reduced
right triangle has legs b,h and hypotenuse x. The ratio e divides three. -/
structure Form (m c d : ℕ) (K r R : ℝ) (k g x b h e t : ℕ) : Prop where
  common : k = Nat.gcd (Nat.gcd m c) d
  side : m = k*g*x
  base : c = k*g*(2*b)
  gap : d = k*(x*t)
  leg : 0 < b
  hyp : b < x
  factor : 0 < t
  scale : 0 < g
  height : g*e = 2*h
  right : b^2+h^2 = x^2
  difference : ((x:ℤ)-↑(2*b:ℕ)).natAbs = e*t
  divisor : e = 1 ∨ e = 3
  reducedR : e.Coprime (x^2)
  reducedr : e.Coprime (2*b*(x-b))
  area : K = ((k:ℝ)*g)^2*b*h
  outer : e*R = (k:ℝ)*x^2
  inner : e*r = (k:ℝ)*(2*b*(x-b : ℕ))

theorem Triangle.classify (ht : Triangle m c d K r R) :
    ∃ k g x b h e t : ℕ, Form m c d K r R k g x b h e t := by
  obtain ⟨a, x, y, ha, hm, hc, hxy, hpa⟩ := reducePair (m := m) ht.base
  obtain ⟨k, g, n, hk, hag, hd, hgn, hpk⟩ := reducePair (m := a) ht.gap
  have hcommon : k = Nat.gcd (Nat.gcd m c) d := by rw [← hpa]; exact hpk
  subst m c d a
  have hg : 0 < g := Nat.pos_of_mul_pos_left ha
  obtain ⟨e, hne, hz⟩ := normalize ht hk hg hgn
  have hex := coprimeLeg hxy hz
  have hew := hex.dvd_of_dvd_mul_left (hne.symm ▸ dvd_mul_left e n)
  have he := onlyThree hex hz hew
  obtain ⟨b, h, rfl, heh, hp⟩ := halves hz
  have hb : 0 < b := by
    have hpos := ht.base
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hpos
  have hxb : b < x := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ k*g*2 by omega)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using ht.strict
  obtain ⟨hK, hR, hr⟩ := formulas ht hk hg hb hxb heh hp
  have her := coprimeSmall hxb hex hew
  obtain ⟨t, ht'⟩ := hew
  have hepos := Nat.pos_of_dvd_of_pos he (by norm_num)
  have hn : n = x*t := by
    rw [ht'] at hne
    apply mul_right_cancel₀ hepos.ne'
    exact hne.symm.trans (by ring)
  have htd : 0 < t := by
    have hn' := Nat.pos_of_mul_pos_left ht.gap
    rw [hn] at hn'
    exact Nat.pos_of_mul_pos_left hn'
  refine ⟨k, g, x, b, h, e, t, hcommon, rfl, rfl, by rw [hn], hb, hxb, htd, hg, heh,
    hp, ht', Nat.prime_three.eq_one_or_self_of_dvd e he, hex.pow_right 2, her, hK, hR, hr⟩

#print axioms Triangle.classify

/-- The reduced denominators agree for a primitive triangle. -/
theorem Triangle.denominators (ht : Triangle m c d K r R)
    (hprim : Nat.Coprime (Nat.gcd m c) d) :
    ∃ e u v : ℕ, (e = 1 ∨ e = 3) ∧ Nat.Coprime e u ∧ Nat.Coprime e v ∧
      (e:ℝ)*R = u ∧ (e:ℝ)*r = v := by
  obtain ⟨k, g, x, b, h, e, t, f⟩ := ht.classify
  have hk := f.common.trans hprim.gcd_eq_one
  refine ⟨e, x^2, 2*b*(x-b), f.divisor, f.reducedR, f.reducedr, ?_, ?_⟩
  · simpa [hk] using f.outer
  · simpa [hk] using f.inner

/-- Primality alone forces the common factor to equal one. -/
theorem Triangle.primeGap (ht : Triangle m c d K r R) (hd : d.Prime) :
    Nat.Coprime (Nat.gcd m c) d ∧ d ∣ m ∧
    (((d:ℝ)^2 = R ∧ r = (R-1)/2) ∨ ((d:ℝ)^2 = 3*R ∧ r = (R-3)/2)) := by
  obtain ⟨k, g, x, b, h, e, t, f⟩ := ht.classify
  have hx : 1 < x := lt_of_le_of_lt f.leg f.hyp
  have hxd : x ∣ d := ⟨k*t, f.gap.trans (by ring)⟩
  have hdx : x = d := (hd.eq_one_or_self_of_dvd _ hxd).resolve_left (ne_of_gt hx)
  have hkt : k*t = 1 := by
    apply mul_left_cancel₀ (show x ≠ 0 by omega)
    calc
      x*(k*t) = d := by rw [f.gap]; ring
      _ = x*1 := by rw [hdx, mul_one]
  have hk : k = 1 := Nat.eq_one_of_dvd_one ⟨t, hkt.symm⟩
  have hR : (d:ℝ)^2 = e * R := by simpa [hk, hdx] using f.outer.symm
  have hpos : R ≠ 0 := by
    have hd' : (0:ℝ) < d := by exact_mod_cast ht.gap
    intro hzero
    rw [hzero, mul_zero] at hR
    exact (show (d:ℝ)^2 ≠ 0 by positivity) hR
  have hr : r = (R-e)/2 := by
    have he : R-2*r = (e:ℝ) := mul_left_cancel₀ hpos
      (ht.euler.symm.trans (hR.trans (mul_comm _ _)))
    linarith
  refine ⟨Nat.coprime_iff_gcd_eq_one.mpr (f.common.symm.trans hk),
    ⟨k*g, f.side.trans (by rw [hdx, mul_comm])⟩, ?_⟩
  rcases f.divisor with he | he
  · left
    simpa [he] using And.intro hR hr
  · right
    simpa [he] using And.intro hR hr

#print axioms Triangle.denominators
#print axioms Triangle.primeGap

private theorem cube (n : ℕ) : ∃ q : ℕ, n^3 = n + 3*q := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨q+n*(n+1), by nlinarith only [hq]⟩

/-- For the factor four compare the squares of x and b+h.
For the factor three square the Pythagorean identity modulo three. -/
theorem twelve {b h x : ℕ} (hp : b^2+h^2=x^2) : 12 ∣ b*h := by
  have h4 : 4 ∣ b*h := by
    by_cases hx : Odd x
    · have hsum : (b+h)^2 = x^2 + 2*(b*h) := by nlinarith only [hp]
      have hx' := Nat.odd_iff.mp hx
      have hm := squareMod (b+h)
      have hm' := squareMod x
      have hodd : Odd (b+h) := Nat.odd_iff.mpr (by omega)
      have h₁ := Nat.eight_dvd_sq_sub_one_of_odd hodd
      have h₂ := Nat.eight_dvd_sq_sub_one_of_odd hx
      omega
    · obtain ⟨z, rfl⟩ : ∃ z : ℕ, x = 2*z := ⟨x/2, by rw [Nat.odd_iff] at hx; omega⟩
      obtain ⟨u, v, rfl, rfl, _⟩ := halves (x := z) (y := b) (z := h)
        (by nlinarith only [hp])
      exact ⟨u*v, by ring⟩
  have h3 : 3 ∣ b*h := by
    obtain ⟨u, hu⟩ := cube b
    obtain ⟨v, hv⟩ := cube h
    obtain ⟨w, hw⟩ := cube x
    have he : 2*(b*h)^2 + 3*(b*u+h*v) = 3*(x*w) := by
      nlinarith only [congrArg (· ^ 2) hp, hp, congrArg (b * ·) hu,
        congrArg (h * ·) hv, congrArg (x * ·) hw]
    have hd : 3 ∣ 2*(b*h)^2 :=
      (Nat.dvd_add_left (dvd_mul_right 3 _)).mp (he.symm ▸ dvd_mul_right 3 (x*w))
    exact Nat.prime_three.dvd_of_dvd_pow
      ((show Nat.Coprime 3 2 by norm_num [Nat.Coprime]).dvd_of_dvd_mul_left hd)
  exact (show Nat.Coprime 4 3 by norm_num [Nat.Coprime]).mul_dvd_of_dvd_of_dvd h4 h3

#print axioms twelve

/-- The area is integral, divisible by 48, and except at 48 itself
the quotient contains a nontrivial square. No primitivity is needed. -/
theorem Triangle.areaFactor (ht : Triangle m c d K r R) :
    K = 48 ∨ ∃ u v : ℕ, 1 < u ∧ 0 < v ∧ K = 48*(u:ℝ)^2*v := by
  obtain ⟨k, g, x, b, h, e, t, f⟩ := ht.classify
  have hg : 2 ∣ g := by
    have heh := f.height
    rcases f.divisor with he | he <;> rw [he] at heh <;> omega
  obtain ⟨u, hu⟩ := dvd_mul_of_dvd_right hg k
  obtain ⟨v, hv⟩ := twelve f.right
  have hK : K = 48*(u:ℝ)^2*v := by
    have he : ((k:ℝ)*g)^2*b*h = 48*(u:ℝ)^2*v := by
      have hu' : (k:ℝ)*g=2*u := by exact_mod_cast hu
      have hv' : (b:ℝ)*h=12*v := by exact_mod_cast hv
      rw [hu']
      linear_combination 4*(u:ℝ)^2 * hv'
    exact f.area.trans he
  have hpos := ht.area
  rw [hK] at hpos
  have hu' : 0 < u := Nat.pos_of_ne_zero (by intro hu0; simp [hu0] at hpos)
  have hv' : 0 < v := Nat.pos_of_ne_zero (by intro hv0; simp [hv0] at hpos)
  by_cases hu1 : u = 1
  · have hg2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) ⟨k, by rw [mul_comm, hu, hu1, mul_one]⟩
    have hh : h ≤ 3 := by
      have heh := f.height
      rcases f.divisor with he | he <;> rw [he] at heh <;> omega
    have hb : b ≤ 4 := by
      have hx : b+1 ≤ x := f.hyp
      nlinarith only [Nat.pow_le_pow_left hx 2, Nat.pow_le_pow_left hh 2, f.right]
    have hbh := Nat.mul_le_mul hb hh
    have hv1 : v = 1 := by omega
    left
    simpa [hu1, hv1] using hK
  · exact Or.inr ⟨u, v, by omega, hv', hK⟩

#print axioms Triangle.areaFactor

end TwinRadii
end
