/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A227879. Incentral triangles of isosceles triangles.
  Integer area forces the parallel side into thirds, not necessarily integers.
-/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace IncentralThirds
noncomputable section

/-- The original triangle has vertices (-b/2,0), (b/2,0), (0,h),
with the two sloping sides of length a. The base angle bisectors
divide the opposite sides in the ratio b : a, giving feet at
(±span/2, rise). The third foot is the origin. -/
def span (a b : ℕ) : ℝ := (a:ℝ)*b / (a+b)

def rise (a b : ℕ) (h : ℝ) : ℝ := (b:ℝ)*h / (a+b)

structure Valid (a b T : ℕ) (h : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hh : 0 < h
  slope : h^2 + ((b:ℝ)/2)^2 = (a:ℝ)^2
  area : span a b * rise a b h = 2*T

/-- Either the horizontal side or either one of the two equal sides. -/
def HasIntegerSide (a b : ℕ) (h : ℝ) : Prop :=
  ∃ t : ℕ, span a b = (t:ℝ) ∨ (span a b / 2)^2 + rise a b h ^ 2 = (t:ℝ)^2

variable {a b T : ℕ} {h : ℝ}

/-- At the right vertex the two unit directions are (-1,0) and
(-b/(2a),h/a). The opposite foot lies strictly on the left segment,
and the vector from the right vertex to it is span times their sum.
Reflection gives the other base bisector; the apex bisector is vertical. -/
theorem bisector_coordinates (v : Valid a b T h) :
    0 < span a b ∧ ((b:ℝ)/(2*a))^2 + (h/a)^2 = 1 ∧
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ span a b = (1-r)*b ∧ rise a b h = r*h) ∧
    -(span a b)/2 - (b:ℝ)/2 = span a b * (-1 - b/(2*(a:ℝ))) ∧
    rise a b h = span a b * (h/a) := by
  have ha := v.ha
  have hb := v.hb
  unfold span rise
  refine ⟨by positivity, ?_, ⟨b/((a:ℝ)+b), by positivity, ?_, ?_, ?_⟩, ?_, ?_⟩
  · field_simp
    linear_combination 4 * v.slope
  · exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ (by positivity))
  all_goals field_simp
  all_goals ring

/-- Eliminate the altitude of the original triangle. -/
theorem height_law (v : Valid a b T h) :
    4 * rise a b h ^ 2 + (b:ℝ)^2 = 3 * span a b ^ 2 + 2*b*span a b := by
  have ha := v.ha
  unfold rise span
  field_simp
  linear_combination 4 * (b:ℝ)^2 * v.slope

/-- An integral area forces a rational root of a quartic of leading coefficient 3. -/
theorem quartic (v : Valid a b T h) :
    16 * (T:ℝ)^2 + (b:ℝ)^2 * span a b ^ 2 =
      3 * span a b ^ 4 + 2*b*span a b ^ 3 := by
  linear_combination span a b ^ 2 * height_law v -
    4 * (span a b * rise a b h + 2*T) * v.area

private theorem reduce (v : Valid a b T h) :
    ∃ u d : ℕ, 0 < d ∧ d.Coprime u ∧ span a b = (u:ℝ)/d := by
  have hp : 0 < a+b := by have := v.ha; omega
  obtain ⟨g, u, d, hg, hc, hu, hd⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_right (a*b) hp)
  have hdp : 0 < d := Nat.pos_of_ne_zero fun he => by simp [he] at hd; omega
  refine ⟨u, d, hdp, hc.symm, ?_⟩
  unfold span
  rw [← Nat.cast_mul, ← Nat.cast_add, hu, hd, Nat.cast_mul, Nat.cast_mul]
  field_simp

private theorem denom_area (v : Valid a b T h) {u d : ℕ} (hd : 0 < d)
    (hc : d.Coprime u) (hr : span a b = (u:ℝ)/d) : d ∣ 3 := by
  have hf := quartic v
  rw [hr] at hf
  have he : 16*T^2*d^4 + b^2*u^2*d^2 = 3*u^4 + 2*b*u^3*d := by
    have he' : 16*(T:ℝ)^2*d^4 + (b:ℝ)^2*u^2*d^2 = 3*(u:ℝ)^4 + 2*b*u^3*d := by
      field_simp at hf
      linarith only [hf]
    exact_mod_cast he'
  apply (hc.pow_right 4).dvd_of_dvd_mul_right
  rw [← Nat.dvd_add_left (Nat.dvd_mul_left d (2*b*u^3)), ← he]
  exact Nat.dvd_add (dvd_mul_of_dvd_right (dvd_pow_self d (by norm_num)) _)
    (dvd_mul_of_dvd_right (dvd_pow_self d (by norm_num)) _)

private theorem denom_leg (v : Valid a b T h) {u d t : ℕ} (hd : 0 < d)
    (hc : d.Coprime u) (hr : span a b = (u:ℝ)/d)
    (ht : (span a b / 2)^2 + rise a b h ^ 2 = (t:ℝ)^2) : d ∣ 4 := by
  have hf : (4*(t:ℝ)^2 + (b:ℝ)^2) = 4*span a b^2 + 2*b*span a b := by
    linear_combination height_law v - 4 * ht
  rw [hr] at hf
  have he : (4*t^2 + b^2)*d^2 = 4*u^2 + 2*b*u*d := by
    have he' : (4*(t:ℝ)^2 + (b:ℝ)^2)*d^2 = 4*(u:ℝ)^2 + 2*b*u*d := by
      field_simp at hf
      linarith only [hf]
    exact_mod_cast he'
  apply (hc.pow_right 2).dvd_of_dvd_mul_right
  rw [← Nat.dvd_add_left (Nat.dvd_mul_left d (2*b*u)), ← he]
  exact dvd_mul_of_dvd_right (dvd_pow_self d (by norm_num)) _

/-- In every such triangle the parallel side is an integer multiple of 1/3. -/
theorem thirds (v : Valid a b T h) : ∃ m : ℕ, 3 * span a b = (m:ℝ) := by
  obtain ⟨u, d, hd, hc, hr⟩ := reduce v
  obtain ⟨r, h₁⟩ := denom_area v hd hc hr
  have h₂ : (3:ℝ) = d*(r:ℝ) := by exact_mod_cast h₁
  refine ⟨r*u, ?_⟩
  rw [hr, h₂, Nat.cast_mul]
  field_simp

theorem integral_iff (v : Valid a b T h) : HasIntegerSide a b h ↔ a+b ∣ a*b := by
  have ha := v.ha
  constructor
  · rintro ⟨t, ht⟩
    have hw : ∃ x : ℕ, span a b = x := by
      rcases ht with ht|ht
      · exact ⟨t, ht⟩
      obtain ⟨u, d, hd, hc, hr⟩ := reduce v
      have h₁ : d ∣ 1 := Nat.dvd_gcd (denom_area v hd hc hr) (denom_leg v hd hc hr ht)
      exact ⟨u, by simpa [Nat.dvd_one.mp h₁] using hr⟩
    obtain ⟨x, hx⟩ := hw
    unfold span at hx
    rw [div_eq_iff (by positivity), mul_comm (x:ℝ)] at hx
    exact ⟨x, by exact_mod_cast hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, Or.inl ?_⟩
    unfold span
    rw [div_eq_iff (by positivity), mul_comm (x:ℝ)]
    exact_mod_cast hx

#print axioms height_law
#print axioms quartic
#print axioms thirds
#print axioms integral_iff

/-- The Pythagorean shape (m²+1, 2m, m²−1) with m ≡ 1 mod 9.
The scale is one third of the unscaled sum of leg and base. -/
def m (k : ℕ) := 9*k+1
def x (k : ℕ) := (m k)^2 + 1
def y (k : ℕ) := 4*m k
def z (k : ℕ) := 9*k*(9*k+2)
def scale (k : ℕ) := 27*k^2+18*k+2

def leg (k : ℕ) := scale k * x k
def base (k : ℕ) := scale k * y k
def altitude (k : ℕ) := scale k * z k
def area (k : ℕ) := 8 * x k * (m k)^2 * k * (9*k+2)

theorem shape_sum (k : ℕ) : x k + y k = 3 * scale k := by
  unfold scale x y m
  ring

theorem valid_family (k : ℕ) (hk : 0 < k) :
    Valid (leg k) (base k) (area k) (altitude k) := by
  constructor
  · unfold leg scale x m; positivity
  · unfold base scale y m; positivity
  · unfold altitude scale z; positivity
  · unfold altitude base leg scale z x y m
    push_cast
    ring
  · have he : ((x k : ℝ) + y k) = 3*scale k := by exact_mod_cast shape_sum k
    have hd : 0 < scale k := by unfold scale; positivity
    unfold span rise leg base altitude
    push_cast
    rw [← mul_add, he]
    field_simp
    unfold area y z
    push_cast
    ring

theorem no_integer_side (k : ℕ) (hk : 0 < k) :
    ¬HasIntegerSide (leg k) (base k) (altitude k) := by
  rw [integral_iff (valid_family k hk)]
  unfold leg base
  rw [← mul_add, shape_sum]
  have hd : 0 < scale k := by unfold scale; positivity
  rw [show scale k * (3*scale k) = scale k ^ 2 * 3 by ring,
    show scale k*x k*(scale k*y k) = scale k ^ 2*(x k*y k) by ring,
    Nat.mul_dvd_mul_iff_left (by positivity)]
  unfold x y m
  ring_nf
  omega

theorem sample : Valid 4747 1880 888800 4653 ∧ ¬HasIntegerSide 4747 1880 4653 := by
  have h : 0 < 1 := Nat.one_pos
  simpa only [leg, base, altitude, area, x, y, z, m, scale, Nat.cast_ofNat,
    Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using And.intro (valid_family 1 h) (no_integer_side 1 h)

/-- The base-to-leg ratio strictly decreases, so the shapes are distinct. -/
theorem shapes {i j : ℕ} (hi : 0 < i) (hij : i < j) :
    base j * leg i < base i * leg j := by
  have h₁ : m i < m j := by unfold m; omega
  have h₂ : 1 < m i*m j := by
    have : 1 < m i := by unfold m; omega
    exact this.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have h₃ : y j * x i < y i * x j := by
    unfold y x
    have h₄ := Nat.mul_lt_mul_of_pos_left h₂ (Nat.sub_pos_of_lt h₁)
    rw [mul_one, Nat.sub_mul] at h₄
    have h₅ : m j + m i * (m i * m j) < m j * (m i * m j) + m i := by omega
    linarith only [h₅]
  have hd : 0 < scale j * scale i := by unfold scale; positivity
  unfold base leg
  calc
    _ = scale j * scale i * (y j * x i) := by ring
    _ < scale j * scale i * (y i * x j) := Nat.mul_lt_mul_of_pos_left h₃ hd
    _ = _ := by ring

theorem infinitely_many_areas :
    {T : ℕ | ∃ (a b : ℕ) (h : ℝ), Valid a b T h ∧ ¬HasIntegerSide a b h}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  have hk : 0 < N+1 := Nat.succ_pos _
  have h₁ : area (N+1) ≤ N := hN ⟨_, _, _, valid_family (N+1) hk, no_integer_side (N+1) hk⟩
  have h₂ : N+1 ≤ area (N+1) := by
    unfold area
    exact (Nat.le_mul_of_pos_left _ (by unfold x m; positivity)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  omega

#print axioms bisector_coordinates
#print axioms valid_family
#print axioms no_integer_side
#print axioms sample
#print axioms shapes
#print axioms infinitely_many_areas

end
end IncentralThirds
end
