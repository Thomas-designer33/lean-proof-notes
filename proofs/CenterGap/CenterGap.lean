/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A231174 and A352314. Infinitely many scalene shapes with integer sides,
  area, both radii, and distance between the incenter and circumcenter.
-/
module
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace CenterGap
open Filter Set
open scoped Topology

/-- The Heron, inradius, circumradius and Euler equations from A231174,
with sides sorted as b < a < c. The scale invariant is u = r / (s - a). -/
def Triangle (u a b c K r R d : ℚ) : Prop :=
  0 < b ∧ b < a ∧ a < c ∧ c < a + b ∧ 0 < K ∧ 0 < r ∧ 0 < R ∧ 0 < d ∧
  u * (b + c - a) = 2 * r ∧
  ∃ s : ℚ, 2 * s = a + b + c ∧ K ^ 2 = s * (s - a) * (s - b) * (s - c) ∧
    s * r = K ∧ 4 * K * R = a * b * c ∧ d ^ 2 = R * (R - 2 * r)

/-- Each member records a different value of a similarity invariant. -/
def shapes : Set ℚ := {u | ∃ a b c K r R d : ℕ, Triangle u a b c K r R d}

/-- The longest side alone is coprime to d, which implies primitivity
with the four-number convention of A352314. -/
theorem primitiveExample :
    Triangle (3/5) 184212510 53521950 203243040 4799101687380000
      21765744 104387089 79702817 ∧ Nat.Coprime 203243040 79702817 := by
  constructor
  · norm_num [Triangle]
    refine ⟨220488750, ?_⟩
    norm_num
  · norm_num [Nat.Coprime]

def P (u : ℚ) := u * (u ^ 6 - 5 * u ^ 4 - u ^ 2 + 1)
def Q (u : ℚ) := 5 * u ^ 2 - 5 * u ^ 6 - 3 * u ^ 4 - 1
def G (u v : ℚ) :=
  u ^ 2 * (1 + u ^ 2 - 4 * u * v) + (u ^ 2 + 2) * (3 * u ^ 2 - 1) * v ^ 2

/-- The quadratic G/u² is tangent at v = 0 and meets the opposite
branch at v = u. The remaining intersection requires only division. -/
theorem fourthPoint (u v : ℚ) :
    G u v ^ 2 - u ^ 4 * (1 + u ^ 2) * (1 + v ^ 2) *
      ((1 - 3 * u * v) ^ 2 + (u - v) ^ 2) =
    -4 * v ^ 2 * (u - v) * (P u - Q u * v) := by
  unfold G P Q
  ring

#print axioms primitiveExample
#print axioms fourthPoint

theorem Triangle.scale {u a b c K r R d L : ℚ} (h : Triangle u a b c K r R d)
    (hL : 0 < L) :
    Triangle u (L*a) (L*b) (L*c) (L^2*K) (L*r) (L*R) (L*d) := by
  obtain ⟨hb, hab, hac, ht, hK, hr, hR, hd, hu, s, hs, hk, hi, ho, he⟩ := h
  refine ⟨mul_pos hL hb, mul_lt_mul_of_pos_left hab hL, mul_lt_mul_of_pos_left hac hL,
    by rw [← mul_add]; exact mul_lt_mul_of_pos_left ht hL,
    by positivity, by positivity, by positivity, by positivity,
    by linear_combination L * hu, L*s, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination L * hs
  · linear_combination L^4 * hk
  · linear_combination L^2 * hi
  · linear_combination L^3 * ho
  · linear_combination L^2 * he

private theorem clearPositive {x : ℚ} {D : ℕ} (hx : 0 < x) (h : x.den ∣ D) :
    ∃ n : ℕ, (n : ℚ) = D * x := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨x.num.toNat * m, ?_⟩
  have hnum : (x.num.toNat : ℚ) = x.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx.le)
  have heq := (div_eq_iff (show (x.den : ℚ) ≠ 0 by exact_mod_cast x.den_ne_zero)).mp
    x.num_div_den
  rw [Nat.cast_mul, hnum, heq, Nat.cast_mul]
  ring

/-- One common denominator clears the lengths. Its square clears the area. -/
theorem Triangle.integral {u a b c K r R d : ℚ} (h : Triangle u a b c K r R d) :
    u ∈ shapes := by
  let T : Finset ℚ := {a,b,c,K,r,R,d}
  let D := ∏ x ∈ T, x.den
  have hD : 0 < D := Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun x _ => x.den_ne_zero)
  have hm (x : ℚ) (hx : x ∈ T) : x.den ∣ D := Finset.dvd_prod_of_mem Rat.den hx
  have hscaled := h.scale (show (0:ℚ) < D by exact_mod_cast hD)
  obtain ⟨hb, hba, hac, _, hK, hr, hR, hd, _⟩ := h
  obtain ⟨a', ha'⟩ := clearPositive (hb.trans hba) (hm a (by simp [T]))
  obtain ⟨b', hb'⟩ := clearPositive hb (hm b (by simp [T]))
  obtain ⟨c', hc'⟩ := clearPositive (hb.trans (hba.trans hac)) (hm c (by simp [T]))
  obtain ⟨K', hK'⟩ := clearPositive hK ((hm K (by simp [T])).trans (dvd_mul_right D D))
  obtain ⟨r', hr'⟩ := clearPositive hr (hm r (by simp [T]))
  obtain ⟨R', hR'⟩ := clearPositive hR (hm R (by simp [T]))
  obtain ⟨d', hd'⟩ := clearPositive hd (hm d (by simp [T]))
  refine ⟨a', b', c', K', r', R', d', ?_⟩
  rw [ha', hb', hc', hK', hr', hR', hd', Nat.cast_mul, ← sq]
  exact hscaled

#print axioms Triangle.integral

/-- A square on the quartic gives a distance satisfying Euler's equation. -/
theorem distance {u v w : ℚ} (hu : 0 < u) (hv : 0 < v)
    (hw : (u+v)*w = 1 - u*v) (hp : P u = Q u * v) :
    let R := (u+v)*(u+w)*(v+w)/4
    (G u v / (4*u^2*(u+v))) ^ 2 = R * (R - 2*(u*v*w)) := by
  intro R
  have ha : (u+v)*(u+w) = 1+u^2 := by linear_combination hw
  have hb : (u+v)*(v+w) = 1+v^2 := by linear_combination hw
  have hR : 4*(u+v)*R = (1+u^2)*(1+v^2) := by
    rw [← ha, ← hb]
    dsimp [R]
    ring
  have hgap : 4*(u+v)*(R - 2*(u*v*w)) = (1-3*u*v)^2 + (u-v)^2 := by
    linear_combination hR - 8*u*v*hw
  have h := fourthPoint u v
  rw [hp, sub_self, mul_zero, sub_eq_zero, mul_assoc (u^4), ← hR, ← hgap] at h
  rw [div_pow, div_eq_iff (by positivity), h]
  ring

/-- Tangent half-angles u,v,w, with semiperimeter one. -/
theorem fromParameters {u v w : ℚ} (hv : 0 < v) (hvu : v < u) (huw : u < w)
    (hw : (u+v)*w = 1 - u*v) (hp : P u = Q u * v) (hg : 0 < G u v) :
    u ∈ shapes := by
  have hu := hv.trans hvu
  have hw' := hu.trans huw
  have hsum : u*v + v*w + w*u = 1 := by linear_combination hw
  have ha : 1 - u*(v+w) = v*w := by linear_combination -hsum
  have hb : 1 - v*(u+w) = u*w := by linear_combination -hsum
  have hc : 1 - w*(u+v) = u*v := by linear_combination -hsum
  apply Triangle.integral (a := u*(v+w)) (b := v*(u+w)) (c := w*(u+v))
    (K := u*v*w) (r := u*v*w) (R := (u+v)*(u+w)*(v+w)/4)
    (d := G u v / (4*u^2*(u+v)))
  refine ⟨by positivity, ?_, ?_, ?_, by positivity, by positivity,
    by positivity, by positivity, by ring, 1, ?_, ?_, by ring, by ring, distance hu hv hw hp⟩
  · linear_combination w * hvu
  · linear_combination v * huw
  · have : 0 < u*v := by positivity
    linear_combination 2 * this
  · linear_combination -2 * hsum
  · rw [ha, hb, hc]
    ring

#print axioms distance
#print axioms fromParameters

/-- The inequalities are strict, so the construction works throughout
a rational neighborhood. There is no finite search for specializations. -/
theorem neighborhood : shapes ∈ 𝓝 (3/5 : ℚ) := by
  let x : ℚ := 3/5
  let v : ℚ → ℚ := fun u => P u / Q u
  let w : ℚ → ℚ := fun u => (1-u*v u) / (u+v u)
  have cv : ContinuousAt v x := by
    unfold v P Q
    fun_prop (disch := norm_num [x])
  have cw : ContinuousAt w x := by
    unfold w
    fun_prop (disch := norm_num [x, v, P, Q])
  have pos (f : ℚ → ℚ) (hf : ContinuousAt f x) (h : 0 < f x) :
      ∀ᶠ u in 𝓝 x, 0 < f u := hf.eventually (eventually_gt_nhds h)
  change ∀ᶠ u in 𝓝 x, u ∈ shapes
  filter_upwards [pos Q (by unfold Q; fun_prop) (by norm_num [x, Q]),
    pos v cv (by norm_num [x, v, P, Q]),
    pos (fun u => u-v u) (by fun_prop) (by norm_num [x, v, P, Q]),
    pos (fun u => w u-u) (by fun_prop) (by norm_num [x, w, v, P, Q]),
    pos (fun u => G u (v u)) (by unfold G; fun_prop) (by norm_num [x, G, v, P, Q])]
    with u hQ hv hvu huw hg
  have hu : 0 < u := hv.trans (sub_pos.mp hvu)
  apply fromParameters hv (sub_pos.mp hvu) (sub_pos.mp huw) _ _ hg
  · exact mul_div_cancel₀ _ (by positivity)
  · exact (mul_div_cancel₀ _ hQ.ne').symm

theorem infinitelyManyShapes : shapes.Infinite :=
  infinite_of_mem_nhds (3/5 : ℚ) neighborhood

#print axioms neighborhood
#print axioms infinitelyManyShapes

/-- Equal ordered side lengths determine the same shape parameter.
The only square root needed here is the positive one for the area. -/
private theorem Triangle.unique {u v a b c K K' r r' R R' d d' : ℚ}
    (h : Triangle u a b c K r R d) (h' : Triangle v a b c K' r' R' d') : u = v := by
  obtain ⟨hb, hba, hac, _, hK, _, _, _, hu, s, hs, he, hi, _⟩ := h
  obtain ⟨_, _, _, _, hK', _, _, _, hv, t, ht, he', hi', _⟩ := h'
  have : t = s := by linarith
  subst t
  have harea : K = K' := (sq_eq_sq₀ hK.le hK'.le).mp (he.trans he'.symm)
  have hr : r = r' := mul_left_cancel₀ (show s ≠ 0 by linarith)
    (hi.trans (harea.trans hi'.symm))
  exact mul_right_cancel₀ (show b + c - a ≠ 0 by linarith)
    (hu.trans ((congrArg (2 * ·) hr).trans hv.symm))

theorem similarityInvariant {u v a b c K K' r r' R R' d d' L : ℚ} (hL : 0 < L)
    (h : Triangle u a b c K r R d)
    (h' : Triangle v (L*a) (L*b) (L*c) K' r' R' d') : u = v :=
  (h.scale hL).unique h'

#print axioms similarityInvariant

end CenterGap
end
