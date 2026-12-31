/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A230402. Coordinates of altitude feet, a missing area and a family of
  scalene triangles with integral orthic area and nonintegral orthic sides.
-/
module
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Orthic
abbrev Point := ℚ × ℚ

/-- Positive Euclidean length, tested without a square root. -/
def Side (P Q : Point) (d : ℚ) : Prop :=
  0 < d ∧ (P.1-Q.1)^2 + (P.2-Q.2)^2 = d^2

/-- A perpendicular foot in the interior of the opposite side. -/
def Foot (P U V F : Point) : Prop :=
  ∃ t : ℚ, 0 < t ∧ t < 1 ∧
    F = (U.1+t*(V.1-U.1), U.2+t*(V.2-U.2)) ∧
    (P.1-F.1)*(V.1-U.1) + (P.2-F.2)*(V.2-U.2) = 0

def area (D E F : Point) : ℚ :=
  |(F.1-D.1)*(E.2-D.2) - (E.1-D.1)*(F.2-D.2)| / 2

def Realizes (a b c u v w S : ℚ) : Prop :=
  ∃ A B C D E F : Point, 0 < area A B C ∧
    Side A C a ∧ Side B C b ∧ Side A B c ∧
    Foot C A B D ∧ Foot B A C E ∧ Foot A B C F ∧
    Side D E u ∧ Side D F v ∧ Side E F w ∧ area D E F = S

/-- Place the base at height zero and its altitude foot at (x,0).
The inequalities ensure that all three feet lie strictly on their sides. -/
theorem construct {x y h a b : ℚ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (ea : x^2+h^2 = a^2) (eb : y^2+h^2 = b^2)
    (ac : x*y < h^2) :
    Realizes a b (x+y) (x*b/a) (y*a/b) ((x+y)*(h^2-x*y)/(a*b))
      ((x+y)*h*x*y*(h^2-x*y)/(a^2*b^2)) := by
  let A : Point := (0,0)
  let B : Point := (x+y,0)
  let C : Point := (x,h)
  let D : Point := (x,0)
  let E : Point := ((x+y)*x^2/(x^2+h^2),(x+y)*x*h/(x^2+h^2))
  let F : Point := ((x+y)*h^2/(y^2+h^2),(x+y)*y*h/(y^2+h^2))
  have fp : 0 < h^2-x*y := sub_pos.mpr ac
  refine ⟨A,B,C,D,E,F,?_,⟨ha,?_⟩,⟨hb,?_⟩,⟨by positivity,?_⟩,
    ⟨x/(x+y),by positivity,?_,?_,?_⟩,
    ⟨(x+y)*x/(x^2+h^2),by positivity,?_,?_,?_⟩,
    ⟨(x+y)*y/(y^2+h^2),by positivity,?_,?_,?_⟩,
    ⟨by positivity,?_⟩,⟨by positivity,?_⟩,⟨by positivity,?_⟩,?_⟩
  · simp [area,A,B,C]
    positivity
  · simp [A,C,ea]
  · simp [B,C,eb]
  · simp [A,B]
    ring
  · exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  · simp [A,B,D, div_mul_cancel₀ _ (by positivity : x+y ≠ 0)]
  · simp [A,B,C,D]
  · exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  · simp [A,C,E]
    constructor <;> ring
  · dsimp [A,B,C,E]
    field_simp
    ring
  · exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  · apply Prod.ext <;> dsimp [B,C,F] <;> field_simp <;> ring
  · dsimp [A,B,C,F]
    field_simp
    ring
  · dsimp [D,E]
    rw [div_pow (_*_), mul_pow, ← ea, ← eb]
    field_simp
    ring
  · dsimp [D,F]
    rw [div_pow (_*_), mul_pow, ← ea, ← eb]
    field_simp
    ring
  · dsimp [E,F]
    rw [div_pow ((x+y)*_), mul_pow, mul_pow a b, ← ea, ← eb]
    field_simp
    ring
  · unfold area
    rw [← ea, ← eb]
    have n : (F.1-D.1)*(E.2-D.2) - (E.1-D.1)*(F.2-D.2) =
        2*((x+y)*h*x*y*(h^2-x*y)/((x^2+h^2)*(y^2+h^2))) := by
      dsimp [D,E,F]
      field_simp
      ring
    rw [n, abs_of_pos (by positivity)]
    ring

#print axioms construct

/-- Scale the 5-12-13 and 9-12-15 right triangles together. -/
theorem missingFamily (t : ℚ) (ht : 0 < t) :
    Realizes (845*t) (975*t) (910*t) (375*t) (507*t) (462*t) (83160*t^2) := by
  have h := construct (x := 325*t) (y := 585*t) (h := 780*t) (a := 845*t) (b := 975*t)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by ring) (by ring) (by nlinarith [sq_pos_of_pos ht])
  convert h using 1 <;> first | ring1 | (field_simp; ring)

theorem missing : Realizes 845 975 910 375 507 462 83160 ∧
    (74088:ℕ) < 83160 ∧ (83160:ℕ) < 96768 := by
  exact ⟨by simpa using missingFamily 1 one_pos, by norm_num, by norm_num⟩

private theorem rationalFamily {d r e : ℚ} (hd : 0 < d) (hr : 0 < r)
    (he : 0 < e) (h : d^2+r^2=e^2) (gap : 12*r < d) :
    Realizes (5*d*e) (4*e^2) ((3*d+4*r)*e)
      (12*e^2/5) (5*d*r) ((3*d+4*r)*(4*d-3*r)/5)
      (12*r*d*(3*d+4*r)*(4*d-3*r)/25) := by
  have a := construct (x := 3*d*e) (y := 4*r*e) (h := 4*d*e) (a := 5*d*e) (b := 4*e^2)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by ring) (by linear_combination 16*e^2*h)
    (by nlinarith only [mul_pos hd (sq_pos_of_pos he),
      mul_pos (show 0 < 4*d-3*r by linarith) (mul_pos hd (sq_pos_of_pos he))])
  convert a using 1 <;> first | ring1 | field_simp
  all_goals ring

#print axioms missingFamily
#print axioms missing

private theorem notIntegral {u : ℕ} (h : u%5 = 2) :
    ∀ z : ℤ, (u:ℚ)/5 ≠ z := by
  intro z e
  have a : (u:ℤ) = z*5 := by
    have := (div_eq_iff (by norm_num : (5:ℚ) ≠ 0)).mp e
    exact_mod_cast this
  omega

/-- The original and the orthic triangle are both scalene. Exactly two
orthic sides fail to be integral, for arbitrarily large integral areas. -/
theorem unbounded (k : ℕ) (hk : 0 < k) :
    ∃ a b c v S : ℕ, ∃ u w : ℚ, k < S ∧ c < b ∧ b < a ∧ (v:ℚ) < u ∧ u < w ∧
      (∀ z : ℤ, u ≠ z) ∧ (∀ z : ℤ, w ≠ z) ∧ Realizes a b c u v w S := by
  let d := 625*k^2-1
  let r := 50*k
  let e := d+2
  let f := 3*d+4*r
  let g := 4*d-3*r
  have eq : d+1 = 625*k^2 := by
    have z : 1 ≤ 625*k^2 := by nlinarith
    exact Nat.sub_add_cancel z
  have hr : 0 < r := by unfold r; omega
  have gap : 12*r < d := by unfold r; nlinarith
  have hd : 0 < d := by omega
  have he : 0 < e := by unfold e; omega
  have eg : g+3*r = 4*d := by unfold g; omega
  have hg : 0 < g := by omega
  have hf : 0 < f := by unfold f; omega
  have hy : d^2+r^2=e^2 := by unfold r e; nlinarith
  have dr : d%5=4 := by omega
  have rr : r%5=0 := by unfold r; omega
  have ar : e%5=1 := by unfold e; omega
  have fu : (12*e^2)%5=2 := by rw [Nat.mul_mod, Nat.pow_mod, ar]
  have fw : (f*g)%5=2 := by
    rw [Nat.mul_mod, show f%5=2 by unfold f; omega, show g%5=1 by omega]
  refine ⟨5*d*e,4*e^2,f*e,5*d*r,24*k*d*f*g,((12*e^2:ℕ):ℚ)/5,((f*g:ℕ):ℚ)/5,
    ?_,?_,?_,?_,?_,notIntegral fu,notIntegral fw,?_⟩
  · have m : 1 ≤ d*f*g := Nat.succ_le_of_lt (by positivity)
    nlinarith [Nat.mul_le_mul_left (24*k) m]
  · have b : f < 4*e := by unfold f e; omega
    nlinarith [Nat.mul_lt_mul_of_pos_right b he]
  · have b : 4*e < 5*d := by unfold e; omega
    nlinarith [Nat.mul_lt_mul_of_pos_right b he]
  · rw [lt_div_iff₀ (by norm_num)]
    have h : 5*d*r*5 < 12*e^2 := by nlinarith
    exact_mod_cast h
  · apply (div_lt_div_iff_of_pos_right (by norm_num : (0:ℚ) < 5)).mpr
    have h : 12*e^2 < f*g := by
      unfold f
      nlinarith only [hy, Nat.mul_lt_mul_of_pos_right gap hr,
        congrArg ((3*d+4*r) * ·) eg, sq_pos_of_pos hr]
    exact_mod_cast h
  · have a := rationalFamily (d := d) (r := r) (e := e)
      (by exact_mod_cast hd) (by exact_mod_cast hr) (by exact_mod_cast he)
      (by exact_mod_cast hy) (by exact_mod_cast gap)
    have e' : (g:ℚ) = 4*(d:ℚ)-3*(r:ℚ) := by
      have b : (g:ℚ)+3*r = 4*d := by exact_mod_cast eg
      linarith
    unfold f
    push_cast
    rw [e']
    convert a using 1
    unfold r
    push_cast
    ring

#print axioms unbounded

/- The proposed generating function encodes only 168 times squares. -/
noncomputable section
open PowerSeries
local notation "P" => PowerSeries ℤ

private def lane (p r : ℕ) (f : ℕ → ℤ) : P :=
  PowerSeries.mk (fun n => if n%p = r then f n else 0)

private theorem difference {p r : ℕ} (hr : r < p) (f : ℕ → ℤ) :
    lane p r f * (1-X^p) =
      C (f r) * X^r + lane p r (fun n => f (n+p) - f n) * X^p := by
  ext n
  rw [mul_sub, mul_one, map_sub, map_add, coeff_C_mul, coeff_X_pow, coeff_mul_X_pow',
    coeff_mul_X_pow']
  simp only [lane, coeff_mk]
  by_cases h : p ≤ n
  · have e : (n-p)%p = n%p := by
      conv_rhs => rw [← Nat.sub_add_cancel h, Nat.add_mod_right]
    rw [ite_eq_left h, ite_eq_left h, ite_eq_right (show n ≠ r by omega),
      e, Nat.sub_add_cancel h, mul_zero, zero_add]
    split <;> simp
  · rw [ite_eq_right h, ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
    by_cases e : n = r <;> simp [e]

private theorem constantLane {p r : ℕ} (hr : r < p) (a : ℤ) :
    lane p r (fun _ => a) * (1-X^p) = C a * X^r := by
  rw [difference hr]
  have z : lane p r (fun _ => a-a) = 0 := by ext n; simp [lane]
  rw [z, zero_mul, add_zero]

private theorem linearLane {p r : ℕ} (hr : r < p) (a b : ℤ) :
    lane p r (fun n => a*n+b) * (1-X^p)^2 =
      C (a*r+b) * X^r * (1-X^p) + C (a*p) * X^r * X^p := by
  rw [sq, ← mul_assoc, difference hr]
  have e : (fun n : ℕ => (a*((n+p:ℕ):ℤ)+b)-(a*n+b)) = (fun _ => a*p) := by
    funext n
    push_cast
    ring
  rw [e, add_mul, mul_right_comm _ (X^p), constantLane hr]

private theorem squares :
    lane 1 0 (fun n => (n:ℤ)^2) * (1-X)^3 = X+X^2 := by
  have a := difference (by norm_num : 0 < 1) (fun n => (n:ℤ)^2)
  have e : (fun n : ℕ => ((n+1:ℕ):ℤ)^2 - (n:ℤ)^2) = (fun n : ℕ => 2*(n:ℤ)+1) := by
    funext n
    push_cast
    ring
  rw [e] at a
  norm_num at a
  have b := linearLane (by norm_num : 0 < 1) 2 1
  norm_num at b
  rw [show (1-X : P)^3 = (1-X)*(1-X)^2 by ring, ← mul_assoc, a,
    mul_right_comm _ X, b]
  ring

private def model : P :=
  C (168:ℤ) * (C (4:ℤ) * lane 1 0 (fun n => (n:ℤ)^2) +
    lane 6 1 (fun n => 4*(n:ℤ)+1) + lane 6 5 (fun n => -4*(n:ℤ)+1))

def denominator : P :=
  (X-1)^3*(X+1)*(X^2-X+1)^2*(X^2+X+1)^2

def numerator : P :=
  -168*X*(9*X^10-2*X^9+22*X^8+6*X^7+11*X^6+52*X^5+
    11*X^4+6*X^3+22*X^2-2*X+9)

private theorem model_eq (F : P) (eq : F * denominator = numerator) : F = model := by
  have a := linearLane (by norm_num : 1 < 6) 4 1
  have b := linearLane (by norm_num : 5 < 6) (-4) 1
  norm_num at a b
  have nz : (1-X : P)^3*(1-X^6)^2 ≠ 0 := by
    intro e
    have t := congrArg constantCoeff e
    simp at t
  apply mul_right_cancel₀ nz
  unfold denominator numerator at eq
  unfold model
  rw [show C (168:ℤ) = (168:P) by norm_num, show C (4:ℤ) = (4:P) by norm_num]
  simp only [neg_mul] at b ⊢
  linear_combination -(1-X)^2*(1+X)*eq -
    672*(1-X^6)^2*squares - 168*(1-X)^3*a - 168*(1-X)^3*b

/-- The coefficient at each index is 168 times a perfect square. -/
theorem forcedSquare (F : P) (eq : F * denominator = numerator) (n : ℕ) :
    ∃ z : ℤ, coeff n F = 168*z^2 := by
  rw [model_eq F eq, model, coeff_C_mul, map_add, map_add, coeff_C_mul]
  simp only [lane, coeff_mk, Nat.mod_one, ite_true]
  have h : n%6=1 → n%6≠5 := by omega
  by_cases pos : n%6 = 1
  · refine ⟨2*n+1, ?_⟩
    rw [ite_eq_left pos, ite_eq_right (h pos)]
    ring
  rw [ite_eq_right pos]
  by_cases neg : n%6 = 5
  · refine ⟨2*n-1, ?_⟩
    rw [ite_eq_left neg]
    ring
  · refine ⟨2*n, ?_⟩
    rw [ite_eq_right neg]
    ring

private theorem descent (t : ℕ) (ht : 0 < t) (z : ℕ) : z^2 ≠ 495*t^2 := by
  induction t using Nat.strong_induction_on generalizing z with
  | ind t ih =>
    intro e
    have hz : 5 ∣ z^2 := by rw [e]; exact dvd_mul_of_dvd_left (by norm_num) _
    obtain ⟨q,rfl⟩ := Nat.prime_five.dvd_of_dvd_pow hz
    have f : 5*q^2 = 99*t^2 := by nlinarith
    have ht' : 5 ∣ 99*t^2 := by rw [← f]; exact dvd_mul_right _ _
    have d := (Nat.prime_five.dvd_mul.mp ht').resolve_left (by norm_num)
    obtain ⟨r,rfl⟩ := Nat.prime_five.dvd_of_dvd_pow d
    exact ih r (by omega) (by omega) q (by nlinarith)

/-- No member of the scaled family can occur at any index of the proposed series. -/
theorem excluded (F : P) (eq : F * denominator = numerator) (n t : ℕ) (ht : 0 < t) :
    coeff n F ≠ 83160*(t:ℤ)^2 := by
  obtain ⟨z,hz⟩ := forcedSquare F eq n
  intro e
  apply descent t ht z.natAbs
  have a : (z.natAbs:ℤ)^2 = 495*(t:ℤ)^2 := by
    rw [Int.natCast_natAbs, sq_abs]
    linarith
  exact_mod_cast a

theorem barker (F : P) (h : ∃ n, coeff n F = 83160) :
    F * denominator ≠ numerator := by
  rintro e
  obtain ⟨n,hn⟩ := h
  exact excluded F e n 1 (by omega) (by simpa using hn)

/-- Even a list with repetitions or a different ordering must include
every positive integral orthic area of an integer-sided acute triangle. -/
def Covers (F : P) : Prop :=
  ∀ (a b c S : ℕ) (u v w : ℚ), 0 < S → Realizes a b c u v w S →
    ∃ n, coeff n F = (S:ℤ)

theorem incomplete (F : P) (eq : F * denominator = numerator) : ¬ Covers F := by
  intro h
  have h₁ := h 845 975 910 83160 375 507 462 (by norm_num) (by
    norm_num
    exact missing.1)
  exact barker F (by simpa using h₁) eq

#print axioms incomplete
#print axioms forcedSquare
#print axioms excluded
#print axioms barker

end

end Orthic
end
