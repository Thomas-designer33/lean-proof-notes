/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A227012. Eventual linear recurrence of the floors of generalized
  harmonic means on polynomial blocks of arbitrary degree.

  The proof uses exact finite differences of falling products.
  At a prime truncation order a single coefficient decides the
  side of a possible integer boundary.
-/
module
public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.CancelLeads
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PolynomialBlocks
open Polynomial Finset Filter
open scoped Topology
noncomputable section

/-! ## A finite falling-product identity -/

def fall (d x : ℝ) : ℕ → ℝ
  | 0 => 1
  | r+1 => fall d x r * (x-d*r)

theorem fall_next (d x : ℝ) (r : ℕ) :
    fall d (x+d) (r+1) = (x+d) * fall d x r := by
  induction r with
  | zero => simp [fall]
  | succ r ih =>
    rw [fall, ih, fall, Nat.cast_succ]
    ring

theorem fall_diff (d x : ℝ) (r : ℕ) :
    fall d (x+d) (r+1) - fall d x (r+1) = d*(r+1)*fall d x r := by
  rw [fall_next, fall]
  ring

private theorem fall_zero (d : ℝ) (r : ℕ) : fall d 0 (r+1) = 0 := by
  simpa using fall_next d (-d) r

theorem fall_order {d : ℝ} (hd : 0 < d) (r : ℕ) :
    (∀ i : ℕ, 0 ≤ fall d (d*i) r) ∧ Monotone (fun i : ℕ => fall d (d*i) r) := by
  induction r with
  | zero => simp [fall, monotone_const]
  | succ r ih =>
    have h : Monotone (fun i : ℕ => fall d (d*i) (r+1)) := by
      apply monotone_nat_of_le_succ
      intro i
      rw [Nat.cast_succ, mul_add, mul_one, ← sub_nonneg, fall_diff]
      exact mul_nonneg (by positivity) (ih.1 i)
    refine ⟨?_, h⟩
    intro i
    simpa only [Nat.cast_zero, mul_zero, fall_zero] using h (Nat.zero_le i)

theorem sum_fall {d : ℝ} (hd : 0 < d) (l r : ℕ) :
    (r+1 : ℝ) * ∑ j ∈ range l, fall d (d*j) r = l * fall d (d*l-d) r := by
  have h : d*(r+1)*∑ j ∈ range l, fall d (d*j) r = fall d (d*l) (r+1) := by
    induction l with
    | zero => simp [fall_zero]
    | succ l ih =>
      rw [sum_range_succ, mul_add, ih, ← fall_diff, Nat.cast_succ, mul_add d _ 1, mul_one]
      ring
  have he := fall_next d (d*l-d) r
  rw [sub_add_cancel] at he
  apply mul_left_cancel₀ hd.ne'
  rw [← mul_assoc, h, he, mul_assoc]

private theorem fall_vanish (d : ℝ) {j r : ℕ} (hr : j < r) :
    fall d (d*j) r = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [fall]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hr) with he|hlt
    · simp [he]
    · rw [ih hlt, zero_mul]

/-- Numerator, denominator and a bound for the residual after r steps. -/
def F (Y : ℤ[X]) (D : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | r+1 => C (r+1 : ℤ) * (Y - C (D*r)) * F Y D r

def W (L : ℤ[X]) (D : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | r+1 => W L D r * (L - C (D*(r+1)))

def G (Y L : ℤ[X]) (D U : ℤ) : ℕ → ℤ[X]
  | 0 => 0
  | r+1 => C (r+1 : ℤ) * (Y - C (D*r)) * G Y L D U r + C (U*r.factorial) * W L D r

def ev (P : ℤ[X]) (n : ℕ) : ℝ := ((P.eval (n:ℤ) : ℤ) : ℝ)

@[simp] theorem ev_C (a : ℤ) (n : ℕ) : ev (C a) n = a := by simp [ev]
@[simp] theorem ev_add (P Q : ℤ[X]) (n : ℕ) : ev (P+Q) n = ev P n + ev Q n := by simp [ev]
@[simp] theorem ev_sub (P Q : ℤ[X]) (n : ℕ) : ev (P-Q) n = ev P n - ev Q n := by simp [ev]
@[simp] theorem ev_mul (P Q : ℤ[X]) (n : ℕ) : ev (P*Q) n = ev P n * ev Q n := by simp [ev]
@[simp] theorem ev_one (n : ℕ) : ev 1 n = 1 := by simp [ev]
@[simp] theorem ev_zero (n : ℕ) : ev 0 n = 0 := by simp [ev]

theorem ev_W {L : ℤ[X]} {D : ℤ} {l n : ℕ} (hl : ev L n = D*(l:ℝ)) (r : ℕ) :
    ev (W L D r) n = fall D (D*(l:ℝ)-D) r := by
  induction r with
  | zero => simp [W, fall]
  | succ r ih =>
    rw [W, ev_mul, ev_sub, ev_C, ih, hl, fall]
    push_cast
    ring

def weight (y d : ℝ) (j : ℕ) : ℝ := 1/(y - d*j)

def mean (y d u : ℝ) (l : ℕ) : ℝ :=
  (l : ℝ)/(u * ∑ j ∈ range l, weight y d j)

/-- The residual is a weighted average of falling products. -/
def moment (y d : ℝ) (l r : ℕ) : ℝ :=
  ∑ j ∈ range l, fall d (d*j) r * weight y d j

private theorem step_moment {y d : ℝ} {l : ℕ} (hd : 0 < d)
    (hy : ∀ j < l, 0 < y - d*j) (r : ℕ) :
    (r+1:ℝ) * moment y d l (r+1) =
    (r+1:ℝ) * (y-d*r) * moment y d l r - l * fall d (d*l-d) r := by
  rw [← sum_fall hd l r]
  unfold moment
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [fall, weight]
  have hj' := hy j (mem_range.mp hj)
  field_simp
  ring

private theorem weights_positive {y d : ℝ} {l : ℕ} (hl : 0 < l)
    (hy : ∀ j < l, 0 < y - d*j) : 0 < ∑ j ∈ range l, weight y d j :=
  sum_pos (fun j hj => one_div_pos.mpr (hy j (mem_range.mp hj))) (nonempty_range_iff.mpr hl.ne')

variable {Y L : ℤ[X]} {D U : ℤ} {n l : ℕ}

theorem residual_identity (hD : 0 < D) (hU : 0 < U)
    (hl : 0 < l) (hs : ev L n = D*(l:ℝ)) (hy : ∀ j < l, 0 < ev Y n - D*(j:ℝ))
    (r : ℕ) :
    (ev (F Y D r) n - mean (ev Y n) D U l * ev (G Y L D U r) n) *
        (∑ j ∈ range l, weight (ev Y n) D j) =
        r.factorial * moment (ev Y n) D l r := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hp := weights_positive hl hy
  have he : mean (ev Y n) D U l * U * (∑ j ∈ range l, weight (ev Y n) D j) = (l:ℝ) := by
    unfold mean
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
  induction r with
  | zero => simp [F, G, moment, fall]
  | succ r ih =>
    rw [F, G, Nat.factorial_succ]
    simp only [ev_mul, ev_C, ev_sub, ev_add, ev_W hs]
    push_cast
    linear_combination
      ((r:ℝ)+1)*(ev Y n-D*r) * ih -
      (r.factorial : ℝ) * step_moment hd hy r -
      (r.factorial : ℝ)*fall D (D*(l:ℝ)-D) r * he

#print axioms residual_identity

def E (L : ℤ[X]) (D : ℤ) (r : ℕ) := C (r.factorial : ℤ) * W L D r

/-- No limit is taken here. For any order r the transformed error
lies between zero and the largest of the weighted entries. -/
theorem residual_bound (hD : 0 < D) (hU : 0 < U) (hl : 0 < l)
    (hs : ev L n = D*(l:ℝ)) (hy : ∀ j < l, 0 < ev Y n - D*(j:ℝ)) (r : ℕ) :
    let R := ev (F Y D r) n - mean (ev Y n) D U l * ev (G Y L D U r) n
    0 ≤ R ∧ R ≤ ev (E L D r) n := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hp := weights_positive hl hy
  have hl' : (D:ℝ)*l-D = D*(↑(l-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hl, Nat.cast_one]; ring
  dsimp only
  constructor
  · rw [← mul_le_mul_iff_left₀ hp, zero_mul, residual_identity hD hU hl hs hy]
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun j hj => mul_nonneg ((fall_order hd r).1 j)
      (one_div_nonneg.mpr (hy _ (mem_range.mp hj)).le)
  · rw [← mul_le_mul_iff_left₀ hp, residual_identity hD hU hl hs hy,
      E, ev_mul, ev_C, ev_W hs, hl', Int.cast_natCast, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have h := mem_range.mp hj
    exact mul_le_mul_of_nonneg_right ((fall_order hd r).2 (show j ≤ l-1 by omega))
      (one_div_nonneg.mpr (hy _ h).le)

#print axioms residual_bound

/-! ## Leading terms and division over the integers -/

private theorem positive_tail {P : ℤ[X]} (hp : 0 < P.leadingCoeff) :
    ∀ᶠ n : ℕ in atTop, 0 < ev P n := by
  let f := Int.castRingHom ℝ
  have hf : Function.Injective f := Int.cast_injective
  have ht := (P.map f).tendsTo_atTop_div_nhds_leadingCoeff.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₀ : 0 < (P.map f).leadingCoeff := by
    rw [leadingCoeff_map_of_injective hf]
    change 0 < (P.leadingCoeff : ℝ)
    exact_mod_cast hp
  filter_upwards [ht.eventually (lt_mem_nhds h₀), eventually_gt_atTop (0:ℕ)] with n hn hn'
  change 0 < (P.map f).eval (n:ℝ) / (n:ℝ)^(P.map f).natDegree at hn
  have he : (P.map f).eval (n:ℝ) = ev P n := by
    rw [eval_map, show (n:ℝ) = f (n:ℤ) by simp [f], eval₂_at_apply]
    rfl
  rw [he] at hn
  exact (div_pos_iff_of_pos_right (by positivity)).mp hn

private theorem negative_tail {P : ℤ[X]} (hp : P.leadingCoeff < 0) :
    ∀ᶠ n : ℕ in atTop, ev P n < 0 := by
  have ht := positive_tail (P := -P) (by simpa using hp)
  simpa [ev] using ht

private theorem positive_head {P : ℤ[X]} (hp : ∀ᶠ n : ℕ in atTop, 0 < ev P n) :
    0 < P.leadingCoeff := by
  rcases lt_trichotomy 0 P.leadingCoeff with h|h|h
  · exact h
  · have := leadingCoeff_eq_zero.mp h.symm
    obtain ⟨n, hn⟩ := hp.exists
    simp [this] at hn
  · obtain ⟨n, hn, hn'⟩ := (hp.and (negative_tail h)).exists
    exact (hn.not_ge hn'.le).elim

private theorem dominates {P Q : ℤ[X]} (hp : 0 < P.leadingCoeff)
    (h : Q.natDegree < P.natDegree) : ∀ᶠ n : ℕ in atTop, ev Q n < ev P n := by
  have ht := positive_tail (P := P-Q) (by rwa [leadingCoeff_sub_of_degree_lt (degree_lt_degree h)])
  simpa [sub_pos] using ht

private theorem drops {A B : ℤ[X]} (ha : 0 < A.natDegree)
    (hd : A.natDegree = B.natDegree) (hl : A.leadingCoeff = B.leadingCoeff) :
    (A-B).natDegree < A.natDegree := by
  have ha' := ne_zero_of_natDegree_gt ha
  have hb' := ne_zero_of_natDegree_gt (hd ▸ ha : 0 < B.natDegree)
  by_cases he : A-B=0
  · simpa only [he, natDegree_zero] using ha
  exact natDegree_lt_natDegree he (degree_sub_lt_left
    (by rw [degree_eq_natDegree ha', degree_eq_natDegree hb', hd]) ha' hl)

/-- Clear denominators by taking a remainder of minimal degree. -/
theorem pseudo_division (A B : ℤ[X]) (hb : 0 < B.natDegree)
    (hb' : 0 < B.leadingCoeff) :
    ∃ (c : ℤ) (P : ℤ[X]), 0 < c ∧ (C c*A-P*B).natDegree < B.natDegree := by
  classical
  have ne : ∃ m : ℕ, ∃ (c : ℤ) (P : ℤ[X]), 0 < c ∧ (C c*A-P*B).natDegree = m :=
    ⟨_, 1, 0, zero_lt_one, rfl⟩
  obtain ⟨c, P, hc, he⟩ := Nat.find_spec ne
  refine ⟨c, P, hc, ?_⟩
  let R := C c*A - P*B
  by_contra! h
  have hr : B.natDegree ≤ R.natDegree := h
  have hr' := ne_zero_of_natDegree_gt (hb.trans_le hr)
  let T := C R.leadingCoeff * X^(R.natDegree-B.natDegree)
  have hT : T ≠ 0 := mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hr'))
    (pow_ne_zero _ X_ne_zero)
  have h₁ : (C B.leadingCoeff * R).natDegree = R.natDegree := natDegree_C_mul hb'.ne'
  have h₂ : (T*B).natDegree = R.natDegree := by
    rw [natDegree_mul hT (ne_zero_of_natDegree_gt hb)]
    unfold T
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hr'), natDegree_X_pow, Nat.sub_add_cancel hr]
  have hd := drops (show 0 < (C B.leadingCoeff*R).natDegree by rw [h₁]; exact hb.trans_le hr)
    (h₁.trans h₂.symm) (by simp only [T, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow]; ring)
  rw [h₁] at hd
  apply Nat.find_min ne (hd.trans_eq he)
  refine ⟨B.leadingCoeff*c, C B.leadingCoeff*P+T, mul_pos hb' hc, ?_⟩
  congr 1
  unfold R
  rw [map_mul]
  ring

private theorem quotient_degree {A B P : ℤ[X]} {c : ℤ} (hc : 0 < c)
    (hab : B.natDegree < A.natDegree) (hb : 0 < B.natDegree)
    (h : (C c*A-P*B).natDegree < B.natDegree) :
    P.natDegree + B.natDegree = A.natDegree := by
  have he : (P*B).natDegree = A.natDegree := by
    have h₁ := h.trans hab
    have h₂ : (C c*A).natDegree = A.natDegree := natDegree_C_mul hc.ne'
    have h₃ := natDegree_sub_eq_left_of_natDegree_lt (h₁.trans_eq h₂.symm)
    rw [sub_sub_cancel, h₂] at h₃
    exact h₃
  have hp : P ≠ 0 := by
    rintro rfl
    simp only [zero_mul, natDegree_zero] at he
    omega
  rwa [natDegree_mul hp (ne_zero_of_natDegree_gt hb)] at he

#print axioms pseudo_division

private theorem lower_degree_E (L : ℤ[X]) (D : ℤ) (r : ℕ) :
    (W L D r).natDegree ≤ r*L.natDegree ∧ (E L D r).natDegree ≤ r*L.natDegree := by
  suffices h : (W L D r).natDegree ≤ r*L.natDegree by
    exact ⟨h, (natDegree_C_mul (by positivity : (r.factorial:ℤ) ≠ 0)).le.trans h⟩
  induction r with
  | zero => simp [W]
  | succ r ih =>
    rw [W]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_sub_C, Nat.succ_mul]
    omega

private theorem W_shape (hL : 0 < L.natDegree) (D : ℤ) (r : ℕ) :
    (W L D r).natDegree = r*L.natDegree ∧
    (W L D r).leadingCoeff = L.leadingCoeff^r := by
  induction r with
  | zero => simp [W]
  | succ r ih =>
    have hn : W L D r ≠ 0 := leadingCoeff_ne_zero.mp
      (ih.2 ▸ pow_ne_zero r (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hL)) :
        (W L D r).leadingCoeff ≠ 0)
    have hs : (C (D*(r+1))).natDegree < L.natDegree := by rwa [natDegree_C]
    rw [W, natDegree_mul hn (ne_zero_of_natDegree_gt (by rwa [natDegree_sub_C] :
      0 < (L - C (D*(r+1))).natDegree)), natDegree_sub_C, leadingCoeff_mul,
      leadingCoeff_sub_of_degree_lt (degree_lt_degree hs), ih.1, ih.2, Nat.succ_mul, pow_succ]
    exact ⟨rfl, rfl⟩

private theorem grow_degree {P : ℤ[X]} (hd : 0 < Y.natDegree)
    (hy : 0 < Y.leadingCoeff) (hp : 0 < P.leadingCoeff) (D : ℤ) (r : ℕ) :
    let B := C (r+1:ℤ)*(Y-C (D*r))*P
    B.natDegree = Y.natDegree + P.natDegree ∧ 0 < B.leadingCoeff := by
  have hs : (C (D*r)).natDegree < Y.natDegree := by rwa [natDegree_C]
  have h₁ : 0 < (C (r+1:ℤ)*(Y-C (D*r))).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_sub_of_degree_lt (degree_lt_degree hs)]
    positivity
  dsimp only
  rw [natDegree_mul (leadingCoeff_ne_zero.mp h₁.ne') (leadingCoeff_ne_zero.mp hp.ne'),
    natDegree_C_mul (by positivity), natDegree_sub_C, leadingCoeff_mul]
  exact ⟨rfl, mul_pos h₁ hp⟩

theorem F_shape (hd : 0 < Y.natDegree) (hy : 0 < Y.leadingCoeff) (D : ℤ) (r : ℕ) :
    (F Y D r).natDegree = r*Y.natDegree ∧ 0 < (F Y D r).leadingCoeff := by
  induction r with
  | zero => simp [F]
  | succ r ih =>
    obtain ⟨h₁, h₂⟩ := grow_degree hd hy ih.2 D r
    rw [F, h₁, ih.1, Nat.succ_mul]
    exact ⟨Nat.add_comm .., h₂⟩

theorem G_shape (hd : L.natDegree < Y.natDegree) (hy : 0 < Y.leadingCoeff)
    (D : ℤ) (hu : 0 < U) (r : ℕ) :
    (G Y L D U (r+1)).natDegree = r*Y.natDegree ∧ 0 < (G Y L D U (r+1)).leadingCoeff := by
  induction r with
  | zero =>
    rw [G, G, W, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, mul_one,
      leadingCoeff_C, natDegree_C, zero_mul]
    exact ⟨rfl, hu⟩
  | succ r ih =>
    obtain ⟨h₁, h₂⟩ := grow_degree (Nat.zero_le _ |>.trans_lt hd) hy ih.2 D (r+1)
    have h₃ : (C (U*((r+1).factorial:ℤ)) * W L D (r+1)).natDegree <
        (C ((r+1:ℕ)+1:ℤ)*(Y-C (D*(r+1:ℕ)))*G Y L D U (r+1)).natDegree := by
      rw [natDegree_C_mul (by positivity), h₁, ih.1, add_comm Y.natDegree]
      refine (lower_degree_E _ _ _).1.trans_lt ?_
      rw [← Nat.succ_mul]
      exact Nat.mul_lt_mul_of_pos_left hd (by omega)
    rw [G, natDegree_add_eq_left_of_natDegree_lt h₃, leadingCoeff_add_of_degree_lt'
      (degree_lt_degree h₃), h₁, ih.1, Nat.succ_mul]
    exact ⟨Nat.add_comm .., h₂⟩

#print axioms F_shape
#print axioms G_shape

/-! ## Integer-boundary comparison -/

def Encloses (a : ℕ → ℝ) (A B T : ℤ[X]) : Prop :=
  ∀ᶠ n : ℕ in atTop, 0 ≤ ev A n - a n * ev B n ∧ ev A n - a n * ev B n ≤ ev T n

def remPoly (c : ℤ) (P A B : ℤ[X]) := C c * A - P*B

variable {a : ℕ → ℝ} {A B P T : ℤ[X]} {c : ℤ}

private theorem compare_rem (h : Encloses a A B T) (hc : 0 < c) (P : ℤ[X]) :
    ∀ᶠ n : ℕ in atTop,
      ev (remPoly c P A B - C c * T) n ≤ (c*a n - ev P n) * ev B n ∧
      (c*a n - ev P n) * ev B n ≤ ev (remPoly c P A B) n := by
  filter_upwards [h] with n hn
  simp only [remPoly, ev_sub, ev_C, ev_mul]
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hn.2 hc'.le]
  · linarith only [mul_nonneg hc'.le hn.1]

theorem nearby (h : Encloses a A B T) (hc : 0 < c) (hb : 0 < B.leadingCoeff)
    (hr : (remPoly c P A B).natDegree < B.natDegree)
    (ht : T.natDegree < B.natDegree) :
    ∀ᶠ n : ℕ in atTop, -1 < c*a n - ev P n ∧ c*a n - ev P n < 1 := by
  have hd : (C c*T-remPoly c P A B).natDegree < B.natDegree := by
    apply (natDegree_sub_le ..).trans_lt
    rw [natDegree_C_mul hc.ne']
    exact max_lt ht hr
  filter_upwards [compare_rem h hc P, positive_tail hb, dominates hb hd, dominates hb hr]
    with n hn hnB hm hp
  rw [ev_sub] at hm
  rw [ev_sub] at hn
  constructor
  · rw [← mul_lt_mul_iff_left₀ hnB, neg_one_mul]
    exact (show -ev B n < _ from by linarith only [hm]).trans_le hn.1
  · rw [← mul_lt_mul_iff_left₀ hnB, one_mul]
    exact hn.2.trans_lt hp

def Decided (a : ℕ → ℝ) (P : ℤ[X]) (c : ℤ) : Prop :=
  (∀ᶠ n : ℕ in atTop, 0 ≤ c*a n - ev P n) ∨ (∀ᶠ n : ℕ in atTop, c*a n - ev P n < 0)

private theorem decide_side (h : Encloses a A B T) (hc : 0 < c)
    (hb : 0 < B.leadingCoeff)
    (he : (∀ᶠ n : ℕ in atTop, ev T n = 0) ∨
      T.natDegree < (remPoly c P A B).natDegree) : Decided a P c := by
  let R := remPoly c P A B
  rcases lt_or_ge R.leadingCoeff 0 with hn | hp
  · right
    filter_upwards [compare_rem h hc P, positive_tail hb, negative_tail hn] with n hm hB hR
    exact neg_of_mul_neg_left (hm.2.trans_lt hR) hB.le
  left
  have hl : ∀ᶠ n : ℕ in atTop, 0 ≤ ev (R-C c*T) n := by
    rcases he with hz | hd
    · have hR : ∀ᶠ n : ℕ in atTop, 0 ≤ ev R n := by
        rcases hp.eq_or_lt with h₀|h₀
        · simp [leadingCoeff_eq_zero.mp h₀.symm]
        · exact (positive_tail h₀).mono fun _ h => h.le
      filter_upwards [hz,hR] with n ht hn
      simpa only [ev_sub, ev_mul, ht, mul_zero, sub_zero] using hn
    · have hR : 0 < R.leadingCoeff := hp.lt_of_ne (Ne.symm (leadingCoeff_ne_zero.mpr
        (ne_zero_of_natDegree_gt hd)))
      have hs : (C c*T).natDegree < R.natDegree := by rw [natDegree_C_mul hc.ne']; exact hd
      filter_upwards [dominates hR hs] with n hn
      rw [ev_sub, sub_nonneg]
      exact hn.le
  filter_upwards [hl,compare_rem h hc P,positive_tail hb] with n hn hm hB
  exact nonneg_of_mul_nonneg_left (hn.trans hm.1) hB

/-! ## A prime order separates the boundary -/

private theorem survives {p : ℕ} (V Z : ℤ[X]) (hp : ¬(p:ℤ) ∣ Z.leadingCoeff) :
    Z.natDegree ≤ (C (p:ℤ)*V-Z).natDegree := by
  by_contra! h
  have he := coeff_eq_zero_of_natDegree_lt h
  rw [coeff_sub, coeff_C_mul, coeff_natDegree, sub_eq_zero] at he
  exact hp ⟨_, he.symm⟩

private theorem prime_order {P L : ℤ[X]} (hp : P ≠ 0) (hl : L ≠ 0) (hu : 0 < U) :
    ∃ k : ℕ, ¬(↑(k+1:ℕ):ℤ) ∣ P.leadingCoeff * (U * k.factorial) * L.leadingCoeff^k := by
  let a := P.leadingCoeff.natAbs
  let b := L.leadingCoeff.natAbs
  obtain ⟨p, h, hpr⟩ := Nat.exists_infinite_primes (a+b+U.natAbs+1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpr.ne_zero
  have ha : 0 < a := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  have hb : 0 < b := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hl)
  have hc : 0 < U.natAbs := Int.natAbs_pos.mpr hu.ne'
  refine ⟨k, ?_⟩
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_natCast]
  change ¬ k+1 ∣ a * (U.natAbs * k.factorial) * b^k
  intro hd
  rcases hpr.dvd_mul.mp hd with he | he
  · rcases hpr.dvd_mul.mp he with he | he
    · have := Nat.le_of_dvd ha he
      omega
    rcases hpr.dvd_mul.mp he with he|he
    · have := Nat.le_of_dvd hc he
      omega
    · exact (Nat.not_succ_le_self _) (hpr.dvd_factorial.mp he)
  · have := Nat.le_of_dvd hb (hpr.dvd_of_dvd_pow he)
    omega

/-- At step p all of F and the inherited part of G carry the factor p.
In the new term, the leading coefficient remains nonzero modulo p.
Its degree exceeds the entire error bound by exactly d-e. -/
theorem prime_separation (hd : L.natDegree < Y.natDegree) (hl : 0 < L.natDegree)
    (hu : 0 < U) (hp : P.natDegree = Y.natDegree) (c D : ℤ) :
    ∃ k : ℕ, (E L D (k+1)).natDegree <
      (remPoly c P (F Y D (k+1)) (G Y L D U (k+1))).natDegree := by
  have hp' : P ≠ 0 := ne_zero_of_natDegree_gt (hd.trans_eq hp.symm)
  obtain ⟨k, hk⟩ := prime_order hp' (ne_zero_of_natDegree_gt hl) hu
  let V := C c * (Y-C (D*k)) * F Y D k - P * (Y-C (D*k)) * G Y L D U k
  let Z := P * C (U * k.factorial) * W L D k
  have hW := W_shape hl D k
  have hz : ¬(↑(k+1:ℕ):ℤ) ∣ Z.leadingCoeff := by
    unfold Z
    rwa [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hW.2]
  have hw : W L D k ≠ 0 := by
    rw [← leadingCoeff_ne_zero, hW.2]
    exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hl))
  have h₀ : (U * k.factorial : ℤ) ≠ 0 := by positivity
  have hdeg : Z.natDegree = Y.natDegree + k*L.natDegree := by
    unfold Z
    rw [natDegree_mul (mul_ne_zero hp' (C_ne_zero.mpr h₀)) hw,
      mul_comm P (C _), natDegree_C_mul h₀, hp, hW.1]
  have he : remPoly c P (F Y D (k+1)) (G Y L D U (k+1)) =
      C (↑(k+1:ℕ):ℤ)*V-Z := by
    unfold remPoly V Z
    rw [F, G, Nat.cast_succ]
    ring
  refine ⟨k, ?_⟩
  rw [he]
  refine lt_of_lt_of_le ?_ (survives V Z hz)
  refine (lower_degree_E ..).2.trans_lt ?_
  rw [hdeg, Nat.succ_mul]
  omega

#print axioms prime_separation

/-! ## Putting the estimates together -/

/-- The denominator of the last term is Y(n), and the length of the
block is ℓ(n) = L(n)/D. Lower-degree blocks may include constant lengths. -/
structure Blocks (Y L : ℤ[X]) (D U : ℤ) (ℓ : ℕ → ℕ) : Prop where
  hD : 0 < D
  hU : 0 < U
  gap : L.natDegree < Y.natDegree
  data : ∀ᶠ n : ℕ in atTop, 0 < ℓ n ∧ ev L n = D * (ℓ n:ℝ) ∧
    ∀ j < ℓ n, 0 < ev Y n - D*(j:ℝ)

def values (Y : ℤ[X]) (D U : ℤ) (ℓ : ℕ → ℕ) (n : ℕ) : ℝ :=
  mean (ev Y n) D U (ℓ n)

variable {ℓ : ℕ → ℕ}

theorem Blocks.lead (b : Blocks Y L D U ℓ) : 0 < Y.leadingCoeff := by
  apply positive_head
  filter_upwards [b.data] with n hn
  simpa using hn.2.2 0 hn.1

theorem Blocks.bounds (b : Blocks Y L D U ℓ) (r : ℕ) :
    Encloses (values Y D U ℓ) (F Y D r) (G Y L D U r) (E L D r) := by
  unfold Encloses
  filter_upwards [b.data] with n hn
  exact residual_bound b.hD b.hU hn.1 hn.2.1 hn.2.2 r

private theorem Blocks.exact_tail (b : Blocks Y L D U ℓ) (h : L.natDegree = 0) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ev (E L D (k+1)) n = 0 := by
  obtain ⟨m, hm, he, _⟩ := b.data.exists
  refine ⟨ℓ m, ?_⟩
  filter_upwards with n
  have hconst : ev L n = ev L m := by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero h]
    conv_rhs => rw [eq_C_of_natDegree_eq_zero h]
    rw [ev_C, ev_C]
  rw [E, ev_mul, ev_W (hconst.trans he)]
  have hs : (D:ℝ) * ℓ m - D = D * (↑(ℓ m-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    ring
  rw [hs, fall_vanish _ (show ℓ m - 1 < ℓ m+1 by omega), mul_zero]

theorem Blocks.side (b : Blocks Y L D U ℓ) (hc : 0 < c)
    (hp : P.natDegree = Y.natDegree) : Decided (values Y D U ℓ) P c := by
  rcases L.natDegree.eq_zero_or_pos with h|h
  · obtain ⟨k, hk⟩ := b.exact_tail h
    exact decide_side (b.bounds (k+1)) hc (G_shape b.gap b.lead D b.hU k).2 (Or.inl hk)
  · obtain ⟨k, hk⟩ := prime_separation b.gap h b.hU hp c D
    exact decide_side (b.bounds (k+1)) hc (G_shape b.gap b.lead D b.hU k).2 (Or.inr hk)

/-- At d+1 steps the error has degree at most (d+1)(d-1), less than
the denominator degree d². This identifies the polynomial part. -/
theorem Blocks.close (b : Blocks Y L D U ℓ) :
    ∃ (c : ℤ) (P : ℤ[X]), 0 < c ∧ P.natDegree = Y.natDegree ∧
      ∀ᶠ n : ℕ in atTop, -1 < c*values Y D U ℓ n - ev P n ∧
        c*values Y D U ℓ n - ev P n < 1 := by
  let d := Y.natDegree
  have h₀ : L.natDegree < d := b.gap
  have hd : 0 < d := Nat.zero_le _ |>.trans_lt h₀
  obtain ⟨h₁,h₂⟩ := G_shape b.gap b.lead D b.hU d
  have h₃ := (F_shape (Y := Y) hd b.lead D (d+1)).1
  have h₄ : 0 < (G Y L D U (d+1)).natDegree := by rw [h₁]; exact Nat.mul_pos hd hd
  have h₅ : (G Y L D U (d+1)).natDegree < (F Y D (d+1)).natDegree := by
    rw [h₁, h₃, Nat.succ_mul]
    exact Nat.lt_add_of_pos_right hd
  obtain ⟨c,P,hc,hp⟩ := pseudo_division (F Y D (d+1)) _ h₄ h₂
  have hq := quotient_degree hc h₅ h₄ hp
  rw [h₁, h₃, Nat.succ_mul] at hq
  refine ⟨c, P, hc, by omega, nearby (b.bounds (d+1)) hc h₂ hp ?_⟩
  rw [h₁]
  refine (lower_degree_E L D (d+1)).2.trans_lt ?_
  change (d+1)*L.natDegree < d*d
  nlinarith

#print axioms Blocks.close
#print axioms Blocks.side

/-- The floor stabilizes to an integer polynomial divided with remainder
by one fixed positive integer. The possible correction is a single unit
in the numerator, even on exact integer boundaries. -/
theorem Blocks.floor_form (b : Blocks Y L D U ℓ) :
    ∃ (c : ℤ) (P : ℤ[X]), 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ⌊values Y D U ℓ n⌋ = P.eval (n:ℤ) / c := by
  obtain ⟨c,P,hc,hp,ha⟩ := b.close
  have hdiv (x : ℝ) : ⌊x⌋ = ⌊(c:ℝ)*x⌋ / c := by
    rw [← Int.floor_div_cast_of_nonneg hc.le, mul_div_cancel_left₀ _ (by positivity)]
  rcases b.side hc hp with h|h
  · refine ⟨c, P, hc, ?_⟩
    filter_upwards [ha,h] with n hn ht
    rw [hdiv]
    exact congrArg (· / c) (Int.floor_eq_iff.mpr
      ⟨sub_nonneg.mp ht, by unfold ev at hn; linarith⟩)
  · refine ⟨c, P-1, hc, ?_⟩
    filter_upwards [ha,h] with n hn ht
    rw [hdiv, eval_sub, eval_one]
    apply congrArg (· / c)
    rw [Int.floor_eq_iff]
    unfold ev at hn ht
    push_cast
    constructor <;> linarith

#print axioms Blocks.floor_form

/-! ## From a polynomial quotient to a linear recurrence -/

/-- A monic recurrence with fixed integer coefficients, valid from index 0. -/
def Recurrent (s : ℕ → ℤ) : Prop :=
  ∃ (r : ℕ) (w : ℕ → ℤ), 0 < r ∧
    ∀ n : ℕ, s (n+r) = ∑ j ∈ range r, w j * s (n+j)

private def TailRec (s : ℕ → ℤ) : Prop :=
  ∃ (r : ℕ) (w : ℕ → ℤ), 0 < r ∧
    ∀ᶠ n : ℕ in atTop, s (n+r) = ∑ j ∈ range r, w j * s (n+j)

private theorem full {s : ℕ → ℤ} (h : TailRec s) : Recurrent s := by
  obtain ⟨r,w,hr,hw⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hw
  let v (j : ℕ) := if j < N then 0 else w (j-N)
  refine ⟨N+r, v, by omega, ?_⟩
  intro n
  rw [sum_range_add, ← Nat.add_assoc n N r, hN _ (by omega : N ≤ n+N)]
  have hz : ∑ j ∈ range N, v j * s (n+j) = 0 := sum_eq_zero fun j hj => by
    simp [v, mem_range.mp hj]
  rw [hz, zero_add]
  apply sum_congr rfl
  intro j _
  simp [v, Nat.add_assoc]

private def impulse (i j : ℕ) : ℤ := if j = i then 1 else 0

private theorem impulse_sum (s : ℕ → ℤ) (n : ℕ) {r i : ℕ} (h : i < r) :
    ∑ j ∈ range r, impulse i j * s (n+j) = s (n+i) := by
  simp [impulse, ite_mul, h]

private theorem integrate {s : ℕ → ℤ} {r : ℕ} (hr : 0 < r) (hc : 0 < c)
    (h : TailRec (fun n => c*(s (n+r)-s n))) : TailRec s := by
  obtain ⟨k,w,hk,hw⟩ := h
  let v (j : ℕ) := impulse k j +
    ∑ i ∈ range k, w i * (impulse (i+r) j - impulse i j)
  refine ⟨k+r, v, by omega, ?_⟩
  filter_upwards [hw] with n hn
  have ht : ∀ i ∈ range k,
      (∑ j ∈ range (k+r), w i * (impulse (i+r) j - impulse i j) * s (n+j)) =
        w i * (s (n+i+r) - s (n+i)) := by
    intro i hi
    have := mem_range.mp hi
    simp_rw [mul_assoc, sub_mul]
    rw [← mul_sum, sum_sub_distrib, impulse_sum s _ (by omega : i+r < k+r),
      impulse_sum s _ (by omega : i < k+r), Nat.add_assoc]
  unfold v
  simp_rw [add_mul, sum_mul]
  rw [sum_add_distrib, impulse_sum s _ (by omega : k < k+r), sum_comm, sum_congr rfl ht]
  apply mul_left_cancel₀ hc.ne'
  rw [mul_add, mul_sum, ← Nat.add_assoc]
  simp_rw [mul_left_comm (w _) c] at hn
  linarith only [hn]

private theorem eventually_poly {s : ℕ → ℤ} (P : ℤ[X])
    (hs : ∀ᶠ n : ℕ in atTop, s n = P.eval (n:ℤ)) : TailRec s := by
  by_cases h : P.natDegree = 0
  · refine ⟨1, fun _ => 1, Nat.one_pos, ?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp hs
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hN _ (show N ≤ n+1 by omega)]
    simp only [sum_range_one, Nat.add_zero, one_mul, hN n hn]
    rw [eq_C_of_natDegree_eq_zero h, eval_C, eval_C]
  · let Q := taylor (1:ℤ) P - P
    have hlt : Q.natDegree < P.natDegree := by
      have hd := natDegree_taylor P 1
      exact (drops (hd.symm ▸ Nat.pos_of_ne_zero h) hd (leadingCoeff_taylor 1 P)).trans_eq hd
    apply integrate (r := 1) (c := 1) (by norm_num) (by norm_num)
    apply eventually_poly Q
    obtain ⟨N,hN⟩ := eventually_atTop.mp hs
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hN _ (show N ≤ n+1 by omega), hN _ hn]
    simp [Q, taylor_eval]
termination_by P.natDegree

theorem quotient_recurrent {s : ℕ → ℤ} (P : ℤ[X]) (hc : 0 < c)
    (hs : ∀ᶠ n : ℕ in atTop, s n = P.eval (n:ℤ) / c) : Recurrent s := by
  apply full
  have hc' : 0 < c.toNat := by omega
  apply integrate hc' hc
  apply eventually_poly (taylor c P - P)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [hN _ (show N ≤ n+c.toNat by omega), hN _ hn, eval_sub, taylor_eval,
    Nat.cast_add, Int.toNat_of_nonneg hc.le]
  have hdiv : c ∣ P.eval ((n:ℤ)+c) - P.eval (n:ℤ) := by
    simpa only [add_sub_cancel_left] using sub_dvd_eval_sub ((n:ℤ)+c) (n:ℤ) P
  have he : P.eval (n:ℤ) % c = P.eval ((n:ℤ)+c) % c := Int.modEq_iff_dvd.mpr hdiv
  rw [mul_sub]
  linarith only [he, Int.emod_add_mul_ediv (P.eval (n:ℤ)) c,
    Int.emod_add_mul_ediv (P.eval ((n:ℤ)+c)) c]

theorem Blocks.recurrent (b : Blocks Y L D U ℓ) :
    Recurrent fun n => ⌊values Y D U ℓ n⌋ := by
  obtain ⟨_, P, hc, hh⟩ := b.floor_form
  exact quotient_recurrent P hc hh

#print axioms quotient_recurrent
#print axioms Blocks.recurrent

/-! ## Integer-valued polynomial endpoints -/

/-- Lagrange interpolation with all denominators cleared at once. -/
private theorem integral_interpolant (s : Finset ℕ) (g : ℕ → ℕ) :
    ∃ (b : ℤ) (Q : ℤ[X]), 0 < b ∧ Q.natDegree ≤ #s-1 ∧
      ∀ i ∈ s, Q.eval (i:ℤ) = b * g i := by
  let H (i : ℕ) : ℤ[X] := ∏ j ∈ s.erase i, (X-C (j:ℤ))
  let v (i : ℕ) := (H i).eval (i:ℤ)
  have hv (i : ℕ) (_hi : i ∈ s) : v i ≠ 0 := by
    unfold v H
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact_mod_cast (mem_erase.mp hj).1.symm
  let b := ∏ i ∈ s, (v i)^2
  have hb : 0 < b := by
    unfold b
    rw [Finset.prod_pow]
    exact sq_pos_of_ne_zero (prod_ne_zero_iff.mpr hv)
  let w (i : ℕ) := (b / v i) * (g i:ℤ)
  refine ⟨b, ∑ i ∈ s, C (w i)*H i, hb, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    unfold H
    refine (natDegree_prod_le _ _).trans ?_
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hi,
      le_refl]
  · intro i hi
    rw [eval_finsetSum, sum_eq_single_of_mem i hi]
    · have hd : v i ∣ b := (dvd_pow_self (v i) (show 2 ≠ 0 by norm_num)).trans
        (dvd_prod_of_mem (fun j => (v j)^2) hi)
      rw [eval_mul, eval_C]
      change (b / v i) * (g i:ℤ) * v i = b * g i
      rw [mul_right_comm, Int.ediv_mul_cancel hd]
    · intro j _ hji
      rw [eval_mul]
      suffices h : (H j).eval (i:ℤ) = 0 by rw [h, mul_zero]
      unfold H
      rw [eval_prod]
      exact prod_eq_zero (mem_erase.mpr ⟨hji.symm,hi⟩) (by simp)

theorem clear_endpoints (g : ℕ → ℕ) (p : ℝ[X])
    (hp : ∀ᶠ n : ℕ in atTop, p.eval (n:ℝ) = g n) :
    ∃ (b : ℤ) (Q : ℤ[X]), 0 < b ∧ ∀ᶠ n : ℕ in atTop, Q.eval (n:ℤ) = b * g n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  let s := Ico N (N+p.natDegree+1)
  have hs : #s = p.natDegree+1 := by rw [show #s = _ from Nat.card_Ico ..]; omega
  obtain ⟨b,Q,hb,hq,he⟩ := integral_interpolant s g
  let f := Int.castRingHom ℝ
  have hf : Function.Injective f := Int.cast_injective
  have hv (n : ℕ) : (Q.map f).eval (n:ℝ) = ev Q n := by
    rw [eval_map, show (n:ℝ) = f (n:ℤ) by simp [f], eval₂_at_apply]
    rfl
  have hid : Q.map f = C (b:ℝ)*p := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : s => (i.val:ℝ))
      (fun i j h => Subtype.ext (Nat.cast_injective (R := ℝ) h))
    · intro i
      rw [hv, eval_mul, eval_C, hN _ (mem_Ico.mp i.prop).1]
      unfold ev
      exact_mod_cast he _ i.prop
    · rw [Fintype.card_coe, natDegree_map_eq_of_injective hf,
        natDegree_C_mul (by positivity), hs]
      omega
  refine ⟨b, Q, hb, ?_⟩
  filter_upwards [hp] with n hn
  have h := (hv n).symm
  rw [hid, eval_mul, eval_C, hn] at h
  unfold ev at h
  exact_mod_cast h

#print axioms clear_endpoints

/-! ## Kimberling's polynomial blocks -/

/-- Block n goes from g(n)+1 to g(n+1), inclusive. Thus n=0 is the
first term in the one-based indexing of A227012. -/
def blockMean (g : ℕ → ℕ) (u v w : ℤ) (n : ℕ) : ℝ :=
  (↑(g (n+1) - g n : ℕ) : ℝ) /
    ∑ j ∈ Ioc (g n) (g (n+1)), (u:ℝ)/(v*(j:ℝ)+w)

private theorem reverse_sum (f : ℕ → ℝ) (i k : ℕ) :
    ∑ j ∈ Ioc i k, f j = ∑ j ∈ range (k-i), f (k-j) := by
  have he : Ioc i k = Ico (i+1) (k+1) := by
    ext j
    rw [mem_Ioc, mem_Ico]
    omega
  rw [he, sum_Ico_eq_sum_range, Nat.add_sub_add_right,
    ← sum_range_reflect (fun j => f (i+1+j))]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  congr 1
  omega

private theorem model_point {g : ℕ → ℕ} {u v w b : ℤ}
    (hb : 0 < b) (he : ev Y n = b * ((v:ℝ)*g (n+1)+w)) :
    blockMean g u v w n = mean (ev Y n) (b*v) (b*u) (g (n+1)-g n) := by
  unfold blockMean mean
  rw [reverse_sum, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hij := mem_range.mp hj
  have hjk : j ≤ g (n+1) := by omega
  rw [weight, he, Nat.cast_sub hjk]
  rw [show (b:ℝ)*((v:ℝ)*g (n+1)+w) - (b:ℝ)*v*j = b * ((v:ℝ)*((g (n+1):ℝ)-j)+w) by ring,
    ← mul_div_assoc, mul_one, mul_div_mul_left _ _ (by positivity)]

theorem block_model (g : ℕ → ℕ) (hg : StrictMono g) (p : ℝ[X])
    (hp : ∀ᶠ n : ℕ in atTop, p.eval (n:ℝ) = g n) (u v w : ℤ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < v+w) :
    ∃ (Y L : ℤ[X]) (D U : ℤ),
      Blocks Y L D U (fun n => g (n+1)-g n) ∧
      ∀ᶠ n : ℕ in atTop, blockMean g u v w n =
        values Y D U (fun n => g (n+1)-g n) n := by
  obtain ⟨b,Q,hb,hq⟩ := clear_endpoints g p hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp hq
  have hd : 0 < Q.natDegree := by
    by_contra! h
    have h₀ := (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h))
    have h₁ : Q.eval ((N+1:ℕ):ℤ) = Q.eval (N:ℤ) := by rw [h₀, eval_C, eval_C]
    rw [hN _ (by omega : N ≤ N+1), hN _ le_rfl] at h₁
    exact (hg N.lt_succ_self).ne' (Nat.cast_injective (mul_left_cancel₀ hb.ne' h₁))
  let Y := C v * taylor 1 Q + C (b*w)
  let L := C v * (taylor 1 Q - Q)
  have hY (n : ℕ) (hn : N ≤ n) : ev Y n = b * ((v:ℝ) * g (n+1) + w) := by
    unfold Y ev
    rw [eval_add, eval_mul, eval_C, taylor_eval, eval_C, ← Nat.cast_one (R := ℤ),
      ← Nat.cast_add, hN _ (by omega : N ≤ n+1)]
    push_cast
    ring
  refine ⟨Y,L,b*v,b*u, ⟨mul_pos hb hv, mul_pos hb hu, ?_, ?_⟩, ?_⟩
  · have h := natDegree_taylor Q 1
    unfold L Y
    rw [natDegree_add_C, natDegree_C_mul hv.ne', natDegree_C_mul hv.ne']
    exact drops (h.symm ▸ hd) h (leadingCoeff_taylor 1 Q)
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : g n < g (n+1) := hg n.lt_succ_self
    refine ⟨by omega, ?_, ?_⟩
    · unfold ev L
      rw [eval_mul, eval_C, eval_sub, taylor_eval, ← Nat.cast_one (R := ℤ),
        ← Nat.cast_add, hN _ (by omega : N ≤ n+1), hN _ hn, Nat.cast_sub hlt.le]
      push_cast
      ring
    · intro j hj
      rw [hY _ hn]
      push_cast
      have hkn : (j:ℝ)+1 ≤ g (n+1) := by exact_mod_cast (show j+1 ≤ g (n+1) by omega)
      have hv' : (0:ℝ) < v := by exact_mod_cast hv
      have hw' : (0:ℝ) < (v:ℝ)+w := by exact_mod_cast hw
      have hm : 0 < (v:ℝ)*g (n+1)+w-(v:ℝ)*j := by
        linarith only [mul_le_mul_of_nonneg_left hkn hv'.le, hw']
      linarith only [mul_pos (by positivity : 0 < (b:ℝ)) hm]
  · filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [values, Int.cast_mul] using model_point (u := u) (g := g) hb (hY n hn)

#print axioms block_model

/-- A polynomial quotient for every positive affine progression of
reciprocal weights, including arbitrary integer-valued polynomial endpoints. -/
theorem floor_form_pos (g : ℕ → ℕ) (hg : StrictMono g) (p : ℝ[X])
    (hp : ∀ᶠ n : ℕ in atTop, p.eval (n:ℝ) = g n) (u v w : ℤ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < v+w) :
    ∃ (c : ℤ) (P : ℤ[X]), 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ⌊blockMean g u v w n⌋ = P.eval (n:ℤ) / c := by
  obtain ⟨Y,L,D,U,hb,he⟩ := block_model g hg p hp u v w hu hv hw
  obtain ⟨c,P,hc,hh⟩ := hb.floor_form
  refine ⟨c,P,hc,?_⟩
  filter_upwards [he,hh] with n hn h
  rwa [hn]

private theorem normalize {u v w : ℤ} (hv : 0 < v)
    (h : ∀ j : ℕ, 0 < j → 0 < (u:ℝ)/(v*(j:ℝ)+w)) : 0 < u ∧ 0 < v+w := by
  obtain ⟨j,hj⟩ := exists_nat_gt (|w|)
  have hj' : 0 < (j:ℤ) := lt_of_le_of_lt (abs_nonneg _) hj
  have hd : 0 < v*(j:ℤ)+w := by
    have h₁ : 1 ≤ v := hv
    have h₂ := mul_le_mul_of_nonneg_right h₁ hj'.le
    linarith only [hj,h₂,neg_le_abs w]
  have hu : 0 < (u:ℝ) :=
    (div_pos_iff_of_pos_right (by exact_mod_cast hd : 0 < (v:ℝ)*(j:ℝ)+w)).mp
      (h j (by exact_mod_cast hj'))
  have h₁ := h 1 Nat.one_pos
  rw [Nat.cast_one, mul_one] at h₁
  have h₂ := (div_pos_iff_of_pos_left hu).mp h₁
  exact ⟨by exact_mod_cast hu, by exact_mod_cast h₂⟩

theorem polynomial_floor (g : ℕ → ℕ) (hg : StrictMono g) (p : ℝ[X])
    (hp : ∀ᶠ n : ℕ in atTop, p.eval (n:ℝ) = g n) (u v w : ℤ)
    (h : ∀ j : ℕ, 0 < j → 0 < (u:ℝ)/(v*(j:ℝ)+w)) :
    ∃ (c : ℤ) (P : ℤ[X]), 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ⌊blockMean g u v w n⌋ = P.eval (n:ℤ) / c := by
  rcases lt_trichotomy v 0 with hv|hv|hv
  · have he (j : ℕ) : ((-u:ℤ):ℝ)/(((-v:ℤ):ℝ)*j+((-w:ℤ):ℝ)) = (u:ℝ)/(v*(j:ℝ)+w) := by
      push_cast
      rw [neg_mul, ← neg_add, neg_div_neg_eq]
    have h' : ∀ j : ℕ, 0 < j → 0 < ((-u:ℤ):ℝ)/(((-v:ℤ):ℝ)*j+((-w:ℤ):ℝ)) :=
      fun j hj => by rw [he]; exact h j hj
    obtain ⟨hu,hw⟩ := normalize (neg_pos.mpr hv) h'
    have h₀ (n : ℕ) : blockMean g (-u) (-v) (-w) n = blockMean g u v w n := by
      unfold blockMean
      simp_rw [he]
    simpa only [h₀] using floor_form_pos g hg p hp (-u) (-v) (-w) hu (neg_pos.mpr hv) hw
  · subst v
    refine ⟨1, C ⌊1/((u:ℝ)/w)⌋, zero_lt_one, Eventually.of_forall fun n => ?_⟩
    have hn : 0 < g (n+1)-g n := Nat.sub_pos_of_lt (hg n.lt_succ_self)
    unfold blockMean
    simp only [Int.cast_zero, zero_mul, zero_add, sum_const, Nat.card_Ioc, nsmul_eq_mul,
      eval_C, Int.ediv_one]
    rw [← mul_div_mul_left 1 ((u:ℝ)/w) (by positivity : (↑(g (n+1)-g n : ℕ):ℝ) ≠ 0),
      mul_one]
  · obtain ⟨hu,hw⟩ := normalize hv h
    exact floor_form_pos g hg p hp u v w hu hv hw

/-- The general linear-recurrence conjecture in the comments of A227012. -/
theorem kimberling (g : ℕ → ℕ) (hg : StrictMono g) (p : ℝ[X])
    (hp : ∀ᶠ n : ℕ in atTop, p.eval (n:ℝ) = g n) (u v w : ℤ)
    (h : ∀ j : ℕ, 0 < j → 0 < (u:ℝ)/(v*(j:ℝ)+w)) :
    Recurrent fun n => ⌊blockMean g u v w n⌋ := by
  obtain ⟨_,P,hc,hh⟩ := polynomial_floor g hg p hp u v w h
  exact quotient_recurrent P hc hh

#print axioms polynomial_floor
#print axioms kimberling

end
end PolynomialBlocks
end
