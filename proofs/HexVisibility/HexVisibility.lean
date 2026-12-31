/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Earlier lattice points visible from a moving point on a hexagonal spiral.
  Karan Sharma, OEIS A401675. Coordinates x + y ω, ω = exp(2πi/3).
-/
module
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace HexVisibility
open Finset Filter ArithmeticFunction
open scoped Topology Real
noncomputable section

abbrev Point := ℤ × ℤ

/-- Hexagonal graph distance from the origin. -/
def height (p : Point) : ℤ := max |p.1| (max |p.2| |p.1 - p.2|)

/-- Three consecutive sides of a ring, excluding its initial corner. -/
def arc (r j : ℤ) : Point :=
  (min j (min r (3*r-j)), min (j-r) r)

def half (p : Point) : Prop := 0 < p.1 ∨ p.1 = 0 ∧ 0 < p.2

def lane (r : ℤ) (p : Point) : ℤ := if p.2 < r then r+p.2 else 3*r-p.1

def ringPoint (r j : ℤ) : Point :=
  if j ≤ 3*r then arc r j else -(arc r (j-3*r))

theorem height_neg (p : Point) : height (-p) = height p := by
  simp only [height, Prod.fst_neg, Prod.snd_neg, abs_eq_max_neg]
  omega

theorem arc_spec {r j : ℤ} (hj : 0 < j) (hu : j ≤ 3*r) :
    height (arc r j) = r ∧ half (arc r j) ∧ lane r (arc r j) = j := by
  simp only [arc, height, half, lane, abs_eq_max_neg]
  split_ifs <;> omega

theorem arc_back {r : ℤ} {p : Point} (hr : height p = r) (hp : half p) :
    0 < lane r p ∧ lane r p ≤ 3*r ∧ arc r (lane r p) = p := by
  obtain ⟨x,y⟩ := p
  simp only [height, half, lane, arc, Prod.mk.injEq, abs_eq_max_neg] at *
  split_ifs <;> omega



theorem height_nonneg (p : Point) : 0 ≤ height p :=
  le_trans (abs_nonneg _) (le_max_left _ _)

theorem height_zero (p : Point) : height p = 0 ↔ p = 0 := by
  obtain ⟨x,y⟩ := p
  change _ ↔ (x,y) = ((0:ℤ),(0:ℤ))
  simp only [height, abs_eq_max_neg, Prod.mk.injEq]
  omega

theorem opposite {p : Point} (h : half p) : ¬ half (-p) := by
  simp only [half, Prod.fst_neg, Prod.snd_neg] at *
  omega

open Classical in
def offset (r : ℤ) (p : Point) : ℤ :=
  if half p then lane r p else 3*r + lane r (-p)

theorem ring_spec {r j : ℤ} (hj : 0 < j) (hu : j ≤ 6*r) :
    height (ringPoint r j) = r ∧ offset r (ringPoint r j) = j := by
  rw [ringPoint]
  split
  · rename_i h
    obtain ⟨ha,hb,hc⟩ := arc_spec hj h
    rw [offset, ite_eq_left hb]
    exact ⟨ha,hc⟩
  · obtain ⟨ha,hb,hc⟩ := arc_spec (show 0 < j-3*r by omega) (by omega : j-3*r ≤ 3*r)
    rw [height_neg, ha, offset, ite_eq_right (opposite hb), neg_neg, hc]
    omega

theorem ring_back {r : ℤ} {p : Point} (hr : height p = r) (hp : 0 < r) :
    0 < offset r p ∧ offset r p ≤ 6*r ∧ ringPoint r (offset r p) = p := by
  by_cases h : half p
  · obtain ⟨he,hf,hg⟩ := arc_back hr h
    rw [offset, ite_eq_left h, ringPoint, ite_eq_left hf, hg]
    exact ⟨he, by omega, rfl⟩
  · have hh : half (-p) := by
      have hne : p ≠ 0 := fun hx => by have := (height_zero p).mpr hx; omega
      obtain ⟨x,y⟩ := p
      change (x,y) ≠ ((0:ℤ),(0:ℤ)) at hne
      simp only [half, Prod.fst_neg, Prod.snd_neg, Prod.mk.injEq, ne_eq] at h hne ⊢
      omega
    obtain ⟨he,hf,hg⟩ := arc_back ((height_neg p).trans hr) hh
    rw [offset, ite_eq_right h, ringPoint, ite_eq_right (by omega : ¬3*r + lane r (-p) ≤ 3*r),
      add_sub_cancel_left, hg, neg_neg]
    exact ⟨by omega, by omega, rfl⟩


/-- Number of indices through ring r, including the origin. -/
def total (r : ℕ) := 3*r*(r+1)+1

theorem total_mono : StrictMono total := by
  apply strictMono_nat_of_lt_succ
  intro r
  unfold total
  nlinarith

theorem reaches (n : ℕ) : ∃ r, n < total r := by
  refine ⟨n, ?_⟩
  unfold total
  nlinarith

def radius (n : ℕ) := Nat.find (reaches n)

variable {r n d : ℕ}

theorem radius_le : radius n ≤ r ↔ n < total r :=
  ⟨fun h => lt_of_lt_of_le (Nat.find_spec (reaches n)) (total_mono.monotone h),
    Nat.find_min' (reaches n)⟩

theorem below (n : ℕ) : n < total (radius n) := radius_le.mp le_rfl

theorem positive_radius (hn : n ≠ 0) : 0 < radius n := by
  have : ¬ radius n ≤ 0 := by rw [radius_le, total]; omega
  omega

theorem total_step (hr : 0 < r) : total r = total (r-1) + 6*r := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  unfold total
  ring

theorem preceding (hn : n ≠ 0) : total (radius n-1) ≤ n := by
  have h := positive_radius hn
  have : ¬ radius n ≤ radius n-1 := by omega
  rw [radius_le] at this
  omega

def index (n : ℕ) : ℤ := n + 1 - (total (radius n-1) : ℤ)

def spiral (n : ℕ) : Point :=
  if n = 0 then 0 else ringPoint (radius n) (index n)

theorem spiral_spec (hn : n ≠ 0) :
    height (spiral n) = radius n ∧ offset (radius n) (spiral n) = index n := by
  have ht := below n
  rw [total_step (positive_radius hn)] at ht
  have hl := preceding hn
  rw [spiral, ite_eq_right hn]
  exact ring_spec (by unfold index; omega) (by unfold index; omega)

@[simp] theorem height_spiral (n : ℕ) : height (spiral n) = radius n := by
  by_cases h : n = 0
  · subst n
    have h0 := radius_le.mpr (by norm_num [total] : 0 < total 0)
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, height_zero]
    simp [spiral]
  exact (spiral_spec h).1

theorem spiral_injective : Function.Injective spiral := by
  intro i j he
  have hr := congrArg height he
  rw [height_spiral, height_spiral, Nat.cast_inj] at hr
  by_cases hi : i = 0
  · have : radius i ≤ 0 := radius_le.mpr (by simp [hi,total])
    rw [hr, radius_le, total] at this
    omega
  by_cases hj : j = 0
  · have : radius j ≤ 0 := radius_le.mpr (by simp [hj,total])
    rw [← hr, radius_le, total] at this
    omega
  have h := (spiral_spec hi).2
  rw [he, hr, (spiral_spec hj).2, index, index, hr] at h
  omega

theorem spiral_surjective : Function.Surjective spiral := by
  intro p
  by_cases h : p = 0
  · exact ⟨0,by simp [spiral,h]⟩
  have hs := height_nonneg p
  have hn := mt (height_zero p).mp h
  let r := (height p).toNat
  have hr : 0 < r := by unfold r; omega
  have he : height p = (r : ℤ) := by unfold r; omega
  obtain ⟨lo,hi,back⟩ := ring_back he (by omega)
  let j := (offset r p).toNat
  let i := total (r-1) + j - 1
  have hlow : total (r-1) ≤ i := by unfold i j; omega
  have hu : radius i ≤ r := radius_le.mpr (by rw [total_step hr]; unfold i j; omega)
  have hl : ¬radius i ≤ r-1 := by rw [radius_le]; omega
  have hri : radius i = r := by omega
  have h0 : i ≠ 0 := by unfold total at hlow; omega
  have hj : index i = offset r p := by rw [index, hri]; unfold i j; omega
  exact ⟨i, by rw [spiral,ite_eq_right h0,hri,hj,back]⟩

#print axioms spiral_injective
#print axioms spiral_surjective


/-- Prefix as a set of lattice points. -/
def cloud (n : ℕ) := (range n).image spiral

@[simp] theorem card_cloud (n : ℕ) : (cloud n).card = n := by
  rw [cloud, Finset.card_image_of_injective _ spiral_injective, card_range]

@[simp] theorem in_cloud {i : ℕ} : spiral i ∈ cloud n ↔ i < n := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    rw [← spiral_injective he]
    exact mem_range.mp hj
  exact fun h => mem_image_of_mem _ (mem_range.mpr h)

theorem hexagon (q : Point) : q ∈ cloud (total r) ↔ height q ≤ r := by
  obtain ⟨i,rfl⟩ := spiral_surjective q
  rw [height_spiral, Nat.cast_le, radius_le, in_cloud]

/-- A prefix may visit the current ring in any order. -/
structure View (n : ℕ) where
  eye : Point
  old : Finset Point
  count : old.card = n
  outside : eye ∉ old
  at_ring : height eye = radius n
  outer : ∀ q ∈ old, height q ≤ radius n
  inner : ∀ q, height q < radius n → q ∈ old

def stage (n : ℕ) : View n where
  eye := spiral n
  old := cloud n
  count := card_cloud n
  outside := by
    rw [in_cloud]
    exact lt_irrefl _
  at_ring := height_spiral n
  outer := by
    intro q h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [height_spiral, Nat.cast_le, radius_le]
    exact (mem_range.mp hj).trans (below n)
  inner := by
    intro q h
    obtain ⟨j,rfl⟩ := spiral_surjective q
    rw [height_spiral, Nat.cast_lt] at h
    exact mem_image_of_mem _ (mem_range.mpr (lt_of_not_ge fun hnj =>
      h.not_ge (radius_le.mpr (hnj.trans_lt (below j)))))

def spacing (p q : Point) := Int.gcd (p.1 - q.1) (p.2 - q.2)

theorem spacing_pos {p q : Point} (h : q ≠ p) : 0 < spacing p q := by
  by_contra! he
  have hz := Nat.eq_zero_of_le_zero he
  have h1 := Int.gcd_dvd_left (p.1 - q.1) (p.2 - q.2)
  have h2 := Int.gcd_dvd_right (p.1 - q.1) (p.2 - q.2)
  rw [spacing] at hz
  rw [hz, Nat.cast_zero, zero_dvd_iff] at h1 h2
  exact h (Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm)

theorem divides_iff {p q : Point} :
    d ∣ spacing p q ↔ (q.1 ≡ p.1 [ZMOD d] ∧ q.2 ≡ p.2 [ZMOD d]) := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, spacing]
  exact ⟨fun h => ⟨dvd_trans (Int.natCast_dvd_natCast.mpr h) (Int.gcd_dvd_left _ _),
    dvd_trans (Int.natCast_dvd_natCast.mpr h) (Int.gcd_dvd_right _ _)⟩,
    fun h => Int.dvd_gcd h.1 h.2⟩

def View.visible (v : View n) := (v.old.filter (fun q => spacing v.eye q = 1)).card
def View.grid (v : View n) (d : ℕ) := v.old.filter (fun q => d ∣ spacing v.eye q)

#print axioms hexagon


def box (d : ℕ) : Finset Point := Ico (0 : ℤ) d ×ˢ Ico (0 : ℤ) d

theorem in_box {u : Point} :
    u ∈ box d ↔ (0 ≤ u.1 ∧ u.1 < d) ∧ (0 ≤ u.2 ∧ u.2 < d) := by
  simp only [box, mem_product, mem_Ico]

@[simp] theorem card_box (d : ℕ) : (box d).card = d^2 := by
  simp [box, Int.card_Ico, pow_two]

theorem box_small {u : Point} (hu : u ∈ box d) : height u < d := by
  rw [in_box] at hu
  simp only [height, abs_eq_max_neg]
  omega

theorem components (p : Point) :
    |p.1| ≤ height p ∧ |p.2| ≤ height p ∧ |p.1 - p.2| ≤ height p := by
  rw [← max_le_iff, ← max_le_iff]
  exact le_rfl

theorem triangle (p q : Point) : height (p+q) ≤ height p + height q := by
  obtain ⟨ha,hb,hc⟩ := components p
  obtain ⟨he,hf,hg⟩ := components q
  rw [height, Prod.fst_add, Prod.snd_add, max_le_iff, max_le_iff, add_sub_add_comm]
  exact ⟨(abs_add_le _ _).trans (add_le_add ha he), (abs_add_le _ _).trans (add_le_add hb hf),
    (abs_add_le _ _).trans (add_le_add hc hg)⟩

theorem unique_offset {a b i j : ℤ} (hi : 0 ≤ i ∧ i < d) (hj : 0 ≤ j ∧ j < d)
    (he : a + i = b + j) (hab : a ≡ b [ZMOD d]) : i = j := by
  have h : i ≡ j [ZMOD d] := hab.add_left_cancel (by rw [he])
  change i % (d:ℤ) = j % (d:ℤ) at h
  rwa [Int.emod_eq_of_lt hi.1 hi.2, Int.emod_eq_of_lt hj.1 hj.2] at h

def View.tiles (v : View n) (d : ℕ) :=
  ((v.grid d) ×ˢ box d).image (fun z => z.1 + z.2)

theorem tile_count (v : View n) (d : ℕ) :
    (v.tiles d).card = (v.grid d).card * d^2 := by
  unfold View.tiles
  rw [card_image_of_injOn, card_product, card_box]
  rintro ⟨p,u⟩ hp ⟨q,t⟩ hq he
  change p + u = q + t at he
  obtain ⟨hp,hu⟩ := mem_product.mp hp
  obtain ⟨hq,ht⟩ := mem_product.mp hq
  obtain ⟨ha,hb⟩ := divides_iff.mp (mem_filter.mp hp).2
  obtain ⟨hc,hd⟩ := divides_iff.mp (mem_filter.mp hq).2
  rw [in_box] at hu ht
  have e : u = t := Prod.ext
    (unique_offset hu.1 ht.1 (congrArg Prod.fst he) (ha.trans hc.symm))
    (unique_offset hu.2 ht.2 (congrArg Prod.snd he) (hb.trans hd.symm))
  subst t
  exact Prod.ext (add_right_cancel he) rfl

theorem upper (v : View n) (d : ℕ) : (v.grid d).card * d^2 ≤ total (radius n+d) := by
  rw [← tile_count, ← card_cloud (total _)]
  apply card_le_card
  intro a ha
  obtain ⟨⟨q,u⟩,hz,rfl⟩ := mem_image.mp ha
  obtain ⟨hq,hu⟩ := mem_product.mp hz
  have hl := v.outer q (mem_filter.mp hq).1
  have ht : height u < d := box_small hu
  apply (hexagon _).mpr
  change height (q + u) ≤ _
  exact (triangle q u).trans (by push_cast; omega)


def residue (p q : Point) (d : ℕ) : Point :=
  ((q.1-p.1) % d, (q.2-p.2) % d)

theorem residue_mem (p q : Point) (hd : 0 < d) : residue p q d ∈ box d := by
  have h : (0 : ℤ) < d := by exact_mod_cast hd
  rw [in_box]
  exact ⟨⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩,
    ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩⟩

theorem congruent (p q : Point) (d : ℕ) : d ∣ spacing p (q - residue p q d) := by
  have H (u v : ℤ) : (d:ℤ) ∣ u - (v - (v-u) % d) := by
    refine ⟨-((v-u) / d), ?_⟩
    rw [mul_neg]
    have := Int.emod_add_mul_ediv (v-u) d
    omega
  exact Int.dvd_gcd (H _ _) (H _ _)

theorem lower (v : View n) (hd : 0 < d) (hr : d < radius n) :
    total (radius n-d-1) ≤ (v.grid d).card * d^2 := by
  rw [← tile_count, ← card_cloud (total _)]
  apply card_le_card
  intro q hq
  let u := residue v.eye q d
  have hu : u ∈ box d := residue_mem _ _ hd
  have ht := box_small hu
  have hh := (hexagon q).mp hq
  have hm : q - u ∈ v.old := by
    apply v.inner
    rw [sub_eq_add_neg]
    exact lt_of_le_of_lt (triangle _ _) (by rw [height_neg]; omega)
  exact mem_image.mpr ⟨(q-u,u), mem_product.mpr
    ⟨mem_filter.mpr ⟨hm,congruent _ _ d⟩,hu⟩, sub_add_cancel q u⟩

theorem spacing_bound (v : View n) {q : Point} (hq : q ∈ v.old) :
    spacing v.eye q ≤ 2 * radius n := by
  have he : q ≠ v.eye := fun e => v.outside (e ▸ hq)
  have hx := (components v.eye)
  have hy := (components q)
  have hm := v.outer q hq
  have hi := v.at_ring
  have H (a b : ℤ) (h : a ≠ b) (hd : (spacing v.eye q : ℤ) ∣ a-b)
      (ha : |a| ≤ radius n) (hb : |b| ≤ radius n) : spacing v.eye q ≤ 2 * radius n := by
    have hu := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr h))
      (Int.natAbs_dvd_natAbs.mpr hd)
    rw [Int.natAbs_natCast] at hu
    have ht : |a-b| ≤ |a| + |b| := by
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le a (-b)
    have ha' : (spacing v.eye q : ℤ) ≤ |a-b| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hu
    omega
  by_cases h : v.eye.1 = q.1
  · have h' : v.eye.2 ≠ q.2 := fun e => he (Prod.ext h e).symm
    exact H _ _ h' (Int.gcd_dvd_right _ _) (hx.2.1.trans hi.le) (hy.2.1.trans hm)
  exact H _ _ h (Int.gcd_dvd_left _ _) (hx.1.trans hi.le) (hy.1.trans hm)

theorem far_grid (v : View n) (hd : 2 * radius n < d) : v.grid d = ∅ := by
  apply eq_empty_of_forall_notMem
  intro q h
  obtain ⟨hm,hg⟩ := mem_filter.mp h
  have hp := spacing_pos (p := v.eye) (q := q) (fun e => v.outside (e ▸ hm))
  exact hd.not_ge ((Nat.le_of_dvd hp hg).trans (spacing_bound v hm))

#print axioms tile_count
#print axioms lower
#print axioms upper
#print axioms far_grid


theorem radius_bounds (hn : n ≠ 0) :
    (radius n)^2 ≤ n ∧ 3*(radius n)^2 + 1 ≤ n + 3*radius n ∧
    n ≤ 3*(radius n)^2 + 3*radius n := by
  have hi := below n
  have hb := preceding hn
  have hr := positive_radius hn
  have he := total_step hr
  unfold total at hi he hb
  have hs : (1 : ℕ) ≤ radius n := hr
  have hsq := Nat.mul_le_mul_right (radius n) hs
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- A single bound for the error of a whole residue class. -/
theorem discrepancy (v : View n) (hn : n ≠ 0) (hd : 0 < d) :
    |((v.grid d).card : ℝ) * (d:ℝ)^2 - n| ≤ 21 * (radius n : ℝ) * d := by
  obtain ⟨_,hlo,hhi⟩ := radius_bounds hn
  have h₁ : radius n ≤ radius n*d := Nat.le_mul_of_pos_right _ hd
  have h₂ : d ≤ radius n*d := Nat.le_mul_of_pos_left _ (positive_radius hn)
  have hup : (v.grid d).card * d^2 ≤ n + 21 * radius n * d := by
    by_cases h : 2 * radius n < d
    · simp [far_grid v h]
    have ht := upper v d
    unfold total at ht
    nlinarith [Nat.mul_le_mul_right d (le_of_not_gt h)]
  have hdn : n ≤ (v.grid d).card * d^2 + 21 * radius n * d := by
    by_cases h : d < radius n
    · have ht := lower v hd h
      unfold total at ht
      have he : radius n = radius n-d-1 + d + 1 := by omega
      have hc := congrArg (fun x : ℕ => x^2) he
      have hh := congrArg (fun x : ℕ => x*d) he
      nlinarith
    nlinarith [Nat.mul_le_mul_left (radius n) (le_of_not_gt h)]
  have up : ((v.grid d).card:ℝ) * (d:ℝ)^2 ≤ n + 21 * (radius n:ℝ)*d := by exact_mod_cast hup
  have dn : (n:ℝ) ≤ ((v.grid d).card:ℝ) * (d:ℝ)^2 + 21 * (radius n:ℝ)*d := by exact_mod_cast hdn
  rw [abs_le]
  constructor <;> linarith only [up,dn]

theorem grid_bound (v : View n) (hn : n ≠ 0) (d : ℕ) :
    (v.grid d).card * d^2 ≤ 40*n := by
  by_cases h : 2 * radius n < d
  · simp [far_grid v h]
  have ht := (upper v d).trans (total_mono.monotone
    (show radius n + d ≤ 3 * radius n by omega))
  have hr : 1 ≤ radius n := positive_radius hn
  unfold total at ht
  nlinarith [(radius_bounds hn).1,Nat.mul_le_mul_right (radius n) hr]

#print axioms discrepancy
#print axioms grid_bound


def mu (d : ℕ) : ℝ := (moebius d : ℤ)

theorem mu_bound (d : ℕ) : |mu d| ≤ 1 := by
  rw [mu, ← Int.cast_abs]
  exact_mod_cast (abs_moebius_le_one (n := d))

theorem sieve (g : ℕ) :
    ∑ d ∈ g.divisors, mu d = if g = 1 then (1 : ℝ) else 0 := by
  have e : ∑ d ∈ g.divisors, moebius d = if g = 1 then (1 : ℤ) else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  simpa [mu, apply_ite] using congrArg (Int.cast : ℤ → ℝ) e

private theorem L_at_two (f : ℕ → ℝ) :
    ((∑' d : ℕ, f d / (d:ℝ)^2 : ℝ) : ℂ) = LSeries (fun d => (f d : ℂ)) 2 := by
  rw [Complex.ofReal_tsum, LSeries]
  apply tsum_congr
  intro i
  by_cases h : i = 0
  · simp [h]
  rw [LSeries.term_of_ne_zero h]
  simp

theorem reciprocal : ∑' d : ℕ, mu d / (d:ℝ)^2 = 6 / π^2 := by
  have h := LSeries_one_mul_Lseries_moebius (s := 2) (by norm_num)
  have hm := L_at_two mu
  have ho := L_at_two (fun _ => 1)
  rw [hasSum_zeta_two.tsum_eq] at ho
  simp only [mu, Complex.ofReal_intCast] at hm
  simp only [Complex.ofReal_one] at ho
  have hz : (π^2/6) * (∑' d : ℕ, mu d / (d:ℝ)^2) = (1:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ho, Complex.ofReal_one]
    unfold mu
    rw [hm]
    exact h
  apply (eq_div_iff (pow_ne_zero _ Real.pi_ne_zero)).mpr
  linarith

#print axioms sieve
#print axioms reciprocal


/-- Sum the divisor identity at each old point. No old difference is zero. -/
theorem count_sieve (v : View n) :
    (v.visible : ℝ) =
      ∑ d ∈ range (2 * radius n + 1), mu d * (v.grid d).card := by
  unfold View.visible View.grid
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm (s := range _)]
  apply sum_congr rfl
  intro q hq
  have hpos := spacing_pos (p := v.eye) (q := q) (fun e => v.outside (e ▸ hq))
  have he : (range (2*radius n+1)).filter (fun d => d ∣ spacing v.eye q) =
      (spacing v.eye q).divisors := by
    ext d
    rw [mem_filter, mem_range, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hpos.ne'⟩, fun h =>
      ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hpos h.1).trans (spacing_bound v hq)),h.1⟩⟩
  rw [← sum_filter, he, sieve]

def partialMass (M : ℕ) := ∑ d ∈ range (M+1), mu d / (d:ℝ)^2

theorem mass_term (d : ℕ) : |mu d / (d:ℝ)^2| ≤ 1 / (d:ℝ)^2 := by
  rw [abs_div, abs_of_nonneg (sq_nonneg (d:ℝ))]
  exact div_le_div_of_nonneg_right (mu_bound d) (sq_nonneg _)

theorem mass_limit : Tendsto partialMass atTop (𝓝 (6/π^2)) := by
  have hs : Summable (fun d : ℕ => mu d / (d:ℝ)^2) :=
    .of_norm_bounded hasSum_zeta_two.summable (fun d => by rw [Real.norm_eq_abs]; exact mass_term _)
  rw [← reciprocal]
  exact hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem mass_tail (hd : 0 < d) : |6/π^2 - partialMass d| ≤ 1 / (d:ℝ) := by
  have aux (M : ℕ) (hM : d ≤ M) :
      |partialMass M - partialMass d| ≤ 1/(d:ℝ) - 1/(M:ℝ) := by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have h : 0 < (i:ℝ) := by exact_mod_cast (hd.trans_le hi)
      have ht : 1 / ((i+1:ℕ):ℝ)^2 ≤ 1/(i:ℝ) - 1/((i+1:ℕ):ℝ) := by
        push_cast
        field_simp
        linarith
      have he : partialMass (i+1) - partialMass d =
          partialMass i - partialMass d + mu (i+1) / ((i+1:ℕ):ℝ)^2 := by
        unfold partialMass
        rw [sum_range_succ (n := i+1)]
        ring
      rw [he]
      exact (abs_add_le _ _).trans ((add_le_add ih ((mass_term _).trans ht)).trans (by linarith))
  refine le_of_tendsto ((mass_limit.sub_const (partialMass d)).abs) ?_
  filter_upwards [eventually_ge_atTop d] with M hM
  exact (aux M hM).trans (sub_le_self _ (by positivity))

theorem harmonic_bound (M : ℕ) (hM : 0 < M) :
    ∑ d ∈ range (M+1), 1 / (d:ℝ) ≤ 1 + Real.log M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num [sum_range_succ]
  | succ i hi ih =>
    have h : (0:ℝ) < i := by exact_mod_cast hi
    have hl := Real.log_le_sub_one_of_pos (show 0 < (i:ℝ)/(i+1) by positivity)
    rw [Real.log_div h.ne' (by positivity)] at hl
    have he : (i:ℝ)/(i+1) - 1 = -(1 / (i+1:ℝ)) := by field_simp; ring
    rw [he] at hl
    rw [sum_range_succ (n := i+1)]
    push_cast
    linarith

#print axioms count_sieve
#print axioms mass_tail
#print axioms harmonic_bound


theorem weighted_error (v : View n) (hn : n ≠ 0) (d : ℕ) :
    |mu d * (v.grid d).card - (n:ℝ) * (mu d / (d:ℝ)^2)| ≤
      21 * (radius n : ℝ) * (1 / d) := by
  by_cases h : d = 0
  · simp [h, mu]
  have hd : (0:ℝ) < d := by positivity
  have e : mu d * (v.grid d).card - (n:ℝ) * (mu d / (d:ℝ)^2) =
      mu d * (((v.grid d).card:ℝ) * (d:ℝ)^2 - n) / (d:ℝ)^2 := by
    field_simp
  rw [e, abs_div, abs_mul, abs_of_pos (pow_pos hd 2), div_le_iff₀ (pow_pos hd 2)]
  apply (mul_le_mul (mu_bound _) (discrepancy v hn (Nat.pos_of_ne_zero h))
    (abs_nonneg _) zero_le_one).trans
  field_simp
  exact le_rfl

theorem finite_error (v : View n) (hn : n ≠ 0) :
    |(v.visible:ℝ) - n * partialMass (2*radius n)| ≤
      21 * (radius n:ℝ) * (1 + Real.log (2*radius n)) := by
  have hr := positive_radius hn
  have hu := harmonic_bound (2 * radius n) (by omega)
  push_cast at hu
  rw [count_sieve, partialMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 21 * (radius n:ℝ)))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => weighted_error v hn i

/-- A fully explicit estimate, uniform in the order within each ring. -/
theorem visible_error (v : View n) (hn : n ≠ 0) :
    |(v.visible:ℝ) / n - 6 / π^2| ≤
      (43 + 42 * Real.log (2 * radius n)) / (2 * radius n) := by
  have h : 0 < (n:ℝ) := by positivity
  have hr := positive_radius hn
  have h₁ : (1:ℝ) ≤ radius n := by exact_mod_cast hr
  have h₂ : (0:ℝ) < radius n := by linarith
  have hs : (radius n:ℝ)^2 ≤ n := by exact_mod_cast (radius_bounds hn).1
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ 2*radius n by linarith)
  let M := 2 * radius n
  have hm := mass_tail (d := 2*radius n) (by omega)
  rw [abs_sub_comm] at hm
  push_cast at hm
  apply (abs_sub_le _ (partialMass M) _).trans
  have main : |(v.visible:ℝ) / n - partialMass M| ≤
      21 * (1 + Real.log (2 * radius n)) / (radius n:ℝ) := by
    rw [div_sub' h.ne', abs_div, abs_of_pos h, div_le_iff₀ h]
    apply (finite_error v hn).trans
    rw [div_mul_eq_mul_div, le_div_iff₀ h₂]
    nlinarith only [mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 1 + Real.log (2 * radius n) by linarith)]
  apply (add_le_add main hm).trans
  apply le_of_eq
  field_simp
  ring

#print axioms visible_error


theorem growing : Tendsto radius atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (total b)] with n hn
  have h : ¬radius n ≤ b := by rw [radius_le]; omega
  omega

theorem rate_limit : Tendsto (fun n => (43 + 42 * Real.log (2 * radius n)) /
    (2 * radius n : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (2:ℝ) * radius n) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp growing).const_mul_atTop (by norm_num)
  have h₁ : Tendsto (fun x : ℝ => 43 / x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero).const_mul 43)
  have h₂ : Tendsto (fun x : ℝ => 42 * (Real.log x / x)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul 42)
  simpa only [Function.comp_def, zero_add, add_div, mul_div_assoc] using (h₁.add h₂).comp ht

theorem uniform_limit (v : ∀ n, View n) :
    Tendsto (fun n => ((v n).visible:ℝ)/n) atTop (𝓝 (6/π^2)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ rate_limit
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact visible_error (v n) hn.ne'

/-- The term in the original ordering, including a(0) = 0. -/
def a (n : ℕ) :=
  ((range n).filter (fun j => spacing (spiral n) (spiral j) = 1)).card

theorem agrees (n : ℕ) : (stage n).visible = a n := by
  change ((cloud n).filter (fun q => spacing (spiral n) q = 1)).card = _
  rw [cloud, Finset.filter_image, Finset.card_image_of_injective _ spiral_injective]
  rfl

theorem A401675 : Tendsto (fun n => (a n:ℝ)/n) atTop (𝓝 (6/π^2)) := by
  simpa only [agrees] using uniform_limit stage

#print axioms rate_limit
#print axioms uniform_limit
#print axioms A401675

end
end HexVisibility
end
