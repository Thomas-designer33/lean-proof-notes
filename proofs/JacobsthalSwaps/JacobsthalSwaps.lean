/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Rémy Sigrist's greedy permutation A377980. A negative digit occupies a
  periodic interval, whose length is a Jacobsthal number. These intervals
  force whole pairs of consecutive blocks to trade places.
-/
module
public import Mathlib.Data.Nat.Dist
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace JacobsthalSwaps

/-- Drop the low signed digit. The odd residue 3 calls for a digit -1. -/
def up (x : ℕ) : ℕ := x / 2 + if x % 4 = 3 then 1 else 0

/-- Bit i in the negative part of the signed nonadjacent form (A184616). -/
def negDigit (x : ℕ) : ℕ → Prop
  | 0 => x % 4 = 3
  | i + 1 => negDigit (up x) i

theorem digit_rule (x : ℕ) :
    (x % 2 = 0 ∧ x = 2 * up x) ∨
    (x % 4 = 1 ∧ x = 2 * up x + 1 ∧ up x % 2 = 0) ∨
    (x % 4 = 3 ∧ x + 1 = 2 * up x ∧ up x % 2 = 0) := by
  unfold up
  split <;> omega

theorem up_lt {x : ℕ} (hx : 0 < x) : up x < x := by
  have := digit_rule x
  omega

private theorem nonzero (i : ℕ) : 2 ^ i % 3 ≠ 0 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ]; omega

/-- A negative digit is an open interval repeated with period four times its weight. -/
theorem window (x i : ℕ) :
    negDigit x i ↔ ∃ q : ℕ, 8 * 2^i + 12 * (2^i * q) < 3 * x ∧
      3 * x < 10 * 2^i + 12 * (2^i * q) := by
  induction i generalizing x with
  | zero =>
    simp only [negDigit, pow_zero, one_mul]
    constructor
    · intro h
      exact ⟨x / 4, by omega⟩
    · rintro ⟨q, h⟩
      omega
  | succ i ih =>
    rw [negDigit, ih]
    apply exists_congr
    intro q
    rw [pow_succ, mul_right_comm (2^i) 2 q]
    have := nonzero i
    have hd := digit_rule x
    omega

/-- A001045. -/
def jac : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => jac (k + 1) + 2 * jac k

theorem jac_nearest (k : ℕ) : jac k + jac (k + 1) = 2^k ∧
    2^k ≤ 3 * jac k + 1 ∧ 3 * jac k ≤ 2^k + 1 := by
  induction k with
  | zero => simp [jac]
  | succ k ih =>
    rw [jac, pow_succ]
    omega

def start (i : ℕ) := 8 * 2^i / 3 + 1

theorem width (i : ℕ) : jac (i + 1) = 2 * (2^i / 3) + 1 := by
  have := nonzero i
  have h := jac_nearest i
  omega

def compatible (x y : ℕ) : Prop := ∀ i, negDigit x i → negDigit y i → False

theorem compatible.symm {x y : ℕ} (h : compatible x y) : compatible y x :=
  fun i hy hx => h i hx hy

private theorem small {x i : ℕ} (h : negDigit x i) : 8 * 2^i < 3 * x := by
  obtain ⟨q,hq⟩ := (window x i).mp h
  omega

private theorem no_high {x i j : ℕ} (hx : x < start (i + 1)) (hj : i < j) :
    ¬negDigit x j := by
  have h : 2^(i+1) ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by omega) hj
  unfold start at hx
  intro hn
  have := small hn
  omega

private theorem two_multiples {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b)
    (h : a < b + d) (g : b < a + d) : a = b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  have step (x y : ℕ) (hlt : x < y) : d * x + d ≤ d * y := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hlt
  rcases lt_trichotomy u v with h₁ | h₁ | h₁
  · exact (not_lt_of_ge (step u v h₁) g).elim
  · rw [h₁]
  · exact (not_lt_of_ge (step v u h₁) h).elim

/-- Even far from its first occurrence, no lower bit can survive this shift.
    The two interval centers, after rescaling, would have to be equal. -/
theorem shift_clears {i j x : ℕ} (hj : j ≤ i)
    (hx : negDigit x j) (hy : negDigit (x + jac (i + 1)) j) : False := by
  obtain ⟨q, hq⟩ := (window _ _).mp hx
  obtain ⟨r, hr⟩ := (window _ _).mp hy
  have hJ := (jac_nearest (i + 1)).2
  rw [pow_succ] at hJ
  have div (a : ℕ) : 2 * 2^j ∣ 12 * (2^j * a) := ⟨6 * a, by ring⟩
  have ha : 2 * 2^j ∣ 12 * (2^j * q) + 2 * 2^i :=
    by
      obtain ⟨z, hz⟩ := Nat.pow_dvd_pow 2 hj
      exact ⟨6 * q + z, by rw [hz]; ring⟩
  have eq := two_multiples ha (div r) (by omega) (by omega)
  have := nonzero i
  omega

theorem first_window {x i : ℕ} (hl : start i ≤ x) (hr : x < start i + jac (i + 1)) :
    negDigit x i := by
  rw [window]
  refine ⟨0, ?_⟩
  rw [mul_zero]
  rw [width] at hr
  have := nonzero i
  unfold start at *
  have hs : 8 * 2^i / 3 + 1 + 2^i / 3 ≤ 3 * 2^i := by omega
  omega

theorem shifted {x i : ℕ} (hx : x < start i + jac (i + 1)) :
    compatible x (x + jac (i + 1)) := by
  intro j h g
  by_cases hj : j ≤ i
  · exact shift_clears hj h g
  · apply no_high (i := i) _ (Nat.lt_of_not_ge hj) h
    unfold start at *
    rw [pow_succ]
    have := jac_nearest i
    omega

theorem periodic_digit {i j : ℕ} (hj : j ≤ i) (x : ℕ) :
    negDigit (4 * 2^i + x) j ↔ negDigit x j := by
  obtain ⟨z, hz⟩ := Nat.pow_dvd_pow 2 hj
  rw [window, window, hz]
  constructor
  · rintro ⟨q, hq⟩
    have hzq : z ≤ q := by
      by_contra h
      have hmul := Nat.mul_le_mul_left (2^j) (show q + 1 ≤ z by omega)
      rw [Nat.mul_succ] at hmul
      omega
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hzq
    rw [mul_add (2^j)] at hq
    exact ⟨b, by omega⟩
  · rintro ⟨q, hq⟩
    refine ⟨z + q, ?_⟩
    rw [mul_add (2^j)]
    omega

/-- From the next power of two to the next swap the initial digits repeat. -/
theorem copy_digit {i x : ℕ} (h : 4 * 2^i + x < start (i + 1)) (j : ℕ) :
    negDigit (4 * 2^i + x) j ↔ negDigit x j := by
  by_cases hj : j ≤ i
  · exact periodic_digit hj x
  · exact iff_of_false (no_high h (by omega)) (no_high (i := i) (by omega) (by omega))

theorem copy_compatible {i x y : ℕ}
    (hx : 4 * 2^i + x < start (i + 1)) (hy : 4 * 2^i + y < start (i + 1)) :
    compatible (4 * 2^i + x) (4 * 2^i + y) ↔ compatible x y := by
  unfold compatible
  simp only [copy_digit hx, copy_digit hy]


/-- A valid involution on [l,r). A compatible smaller value y is already
    occupied precisely when its partner f y is earlier than the input x. -/
structure Block (l r : ℕ) (f : ℕ → ℕ) : Prop where
  bounds : ∀ x, l ≤ x → x < r → l ≤ f x ∧ f x < r
  inv : ∀ x, l ≤ x → x < r → f (f x) = x
  fits : ∀ x, l ≤ x → x < r → compatible x (f x)
  least : ∀ x, l ≤ x → x < r → ∀ y, l ≤ y → y < f x → compatible x y → f y < x
  gaps : ∀ x, l ≤ x → x < r → ∃ k, Nat.dist x (f x) = jac k

def glue (b : ℕ) (f g : ℕ → ℕ) (x : ℕ) : ℕ := if x < b then f x else g x

theorem Block.join {l b r : ℕ} {f g : ℕ → ℕ} (u : Block l b f) (v : Block b r g)
    (hl : l ≤ b) (hr : b ≤ r) : Block l r (glue b f g) := by
  constructor
  · intro x h k
    unfold glue
    split
    · have := u.bounds x h (by omega)
      omega
    · have := v.bounds x (by omega) k
      omega
  · intro x h k
    by_cases a : x < b
    · simp only [glue, ite_eq_left a, ite_eq_left (u.bounds x h a).2, u.inv x h a]
    · have e := le_of_not_gt a
      simp only [glue, ite_eq_right a, ite_eq_right (not_lt_of_ge (v.bounds x e k).1), v.inv x e k]
  · intro x h k
    unfold glue
    split
    · exact u.fits _ h (by omega)
    · exact v.fits _ (by omega) k
  · intro x h k y j d c
    unfold glue at *
    by_cases a : x < b
    · rw [ite_eq_left a] at d
      have hy := d.trans (u.bounds x h a).2
      rw [ite_eq_left hy]
      exact u.least _ h a _ j d c
    · rw [ite_eq_right a] at d
      split
      · exact lt_of_lt_of_le (u.bounds y j (by omega)).2 (by omega)
      · exact v.least _ (by omega) k _ (by omega) d c
  · intro x h k
    unfold glue
    split
    · exact u.gaps _ h (by omega)
    · exact v.gaps _ (by omega) k

/-- No negative digit occurs before the first interval. -/
theorem initial {r : ℕ} (h : r ≤ 3) : Block 0 r id := by
  refine ⟨fun _ l u => ⟨l,u⟩, fun _ _ _ => rfl, ?_, fun _ _ _ _ _ h _ => h,
    fun x _ _ => ⟨0, Nat.dist_self x⟩⟩
  intro x _ hx i hi _
  have := small hi
  have hp : 0 < (2:ℕ)^i := Nat.pow_pos (by omega)
  omega

def exchange (i x : ℕ) :=
  if x < start i + jac (i + 1) then x + jac (i + 1) else x - jac (i + 1)

def stop (i : ℕ) := start i + 2 * jac (i + 1)

theorem exchange_block (i : ℕ) : Block (start i) (stop i) (exchange i) := by
  unfold stop
  constructor
  · intro x h k
    unfold exchange
    split <;> omega
  · intro x h k
    unfold exchange
    split <;> split <;> omega
  · intro x h k
    unfold exchange
    split
    · exact shifted (by omega)
    · have c := shifted (i := i) (x := x - jac (i + 1)) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at c
      exact c.symm
  · intro x h k y j d c
    unfold exchange at *
    by_cases a : x < start i + jac (i + 1)
    · rw [ite_eq_left a] at d
      split
      · exact (c i (first_window h a) (first_window j (by omega))).elim
      · omega
    · rw [ite_eq_right a] at d
      split <;> omega
  · intro x h k
    refine ⟨i + 1, ?_⟩
    unfold exchange Nat.dist
    split <;> omega

theorem Block.zero {r : ℕ} {f : ℕ → ℕ} (hf : Block 0 r f) (hr : 0 < r) : f 0 = 0 := by
  by_contra h
  have c := (initial (r := 1) (by omega)).fits 0 (by omega) (by omega)
  exact (Nat.not_lt_zero _) (hf.least 0 (by omega) hr 0 (by omega) (by omega) c)

theorem limits (i : ℕ) :
    4 * 2^i ≤ stop i ∧ stop i ≤ 4 * 2^i + 1 ∧ 4 * 2^i + 1 ≤ start (i + 1) := by
  have hj := (jac_nearest (i + 1)).2
  unfold stop start
  rw [pow_succ] at hj ⊢
  omega

def liftBlock (i : ℕ) (f : ℕ → ℕ) (x : ℕ) := 4 * 2^i + f (x - 4 * 2^i)

/-- The copied prefix can omit its initial zero, which is always fixed. -/
theorem Block.copy {i : ℕ} {f : ℕ → ℕ}
    (hf : Block 0 (start (i + 1) - 4 * 2^i) f) :
    Block (stop i) (start (i + 1)) (liftBlock i f) := by
  have lim := limits i
  have hz := hf.zero (by omega)
  have bound (x : ℕ) (h : stop i ≤ x) (k : x < start (i + 1)) :
      stop i ≤ liftBlock i f x ∧ liftBlock i f x < start (i + 1) := by
    have t := hf.bounds (x - 4 * 2^i) (by omega) (by omega)
    have inv := hf.inv (x - 4 * 2^i) (by omega) (by omega)
    unfold liftBlock
    by_cases z : f (x - 4 * 2^i) = 0
    · rw [z, hz] at inv
      omega
    · omega
  refine ⟨bound, ?_, ?_, ?_, ?_⟩
  · intro x h k
    simp only [liftBlock, Nat.add_sub_cancel_left, hf.inv (x - 4 * 2^i) (by omega) (by omega)]
    omega
  · intro x h k
    have t := (bound x h k).2
    unfold liftBlock at *
    have eq : 4 * 2^i + (x - 4 * 2^i) = x := by omega
    have cp := (copy_compatible (i := i) (x := x - 4 * 2^i) (by omega) t).mpr
      (hf.fits _ (by omega) (by omega))
    rwa [eq] at cp
  · intro x h k y j d c
    have hy := d.trans (bound x h k).2
    have cp := copy_compatible (i := i) (x := x - 4 * 2^i) (y := y - 4 * 2^i)
      (by omega) (by omega)
    rw [show 4 * 2^i + (x - 4 * 2^i) = x by omega,
      show 4 * 2^i + (y - 4 * 2^i) = y by omega] at cp
    unfold liftBlock at d ⊢
    have := hf.least _ (by omega) (by omega) _ (by omega) (by omega) (cp.mp c)
    omega
  · intro x h k
    obtain ⟨a, ha⟩ := hf.gaps (x - 4 * 2^i) (by omega) (by omega)
    refine ⟨a, ?_⟩
    unfold liftBlock
    unfold Nat.dist at *
    omega

def tiled (r : ℕ) := ∃ f, Block 0 r f

private theorem short_prefix (i : ℕ) (ih : ∀ j < i, tiled (start j)) : tiled (start (i+1) - 4 * 2^i) := by
  cases i with
  | zero => exact ⟨id, initial (by unfold start; simp)⟩
  | succ j =>
    rw [show start (j + 1 + 1) - 4 * 2^(j+1) = start j by
      unfold start
      simp only [pow_succ]
      omega]
    exact ih j (by omega)

theorem prefix_tiled (i : ℕ) : tiled (start i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact ⟨id, initial (by unfold start; simp)⟩
    | succ i =>
      obtain ⟨f,hf⟩ := ih i (by omega)
      have prev := short_prefix i (fun j h => ih j (by omega))
      obtain ⟨g, hg⟩ := prev
      have u := hf.join (exchange_block i) (by omega) (by unfold stop; omega)
      have lim := limits i
      exact ⟨_, u.join hg.copy (by omega) (by omega)⟩

/-- The greedy condition refers to all unused naturals, without any block bound. -/
structure First (f : ℕ → ℕ) (x : ℕ) : Prop where
  fits : compatible x (f x)
  fresh : ∀ y, y < x → f y ≠ f x
  least : ∀ y, y < f x → compatible x y → ∃ z, z < x ∧ f z = y

def Greedy (f : ℕ → ℕ) : Prop := ∀ x, First f x

theorem Block.first {r x : ℕ} {f : ℕ → ℕ} (hf : Block 0 r f) (hx : x < r) : First f x := by
  refine ⟨hf.fits _ (by omega) hx, ?_, ?_⟩
  · intro y hy he
    have a := hf.inv y (by omega) (by omega)
    rw [he, hf.inv x (by omega) hx] at a
    omega
  · intro y hy c
    have k := hy.trans (hf.bounds x (by omega) hx).2
    exact ⟨f y, hf.least _ (by omega) hx _ (by omega) hy c, hf.inv _ (by omega) k⟩

private theorem agree {f g : ℕ → ℕ} (x : ℕ)
    (hf : ∀ y ≤ x, First f y) (hg : ∀ y ≤ x, First g y) : f x = g x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    have e (z : ℕ) (hz : z < x) : f z = g z :=
      ih z hz (fun y h => hf y (by omega)) (fun y h => hg y (by omega))
    have u := hf x le_rfl
    have v := hg x le_rfl
    rcases lt_trichotomy (f x) (g x) with h | h | h
    · obtain ⟨z,hz,eq⟩ := v.least _ h u.fits
      exact (u.fresh _ hz ((e z hz).trans eq)).elim
    · exact h
    · obtain ⟨z,hz,eq⟩ := u.least _ h v.fits
      exact (v.fresh _ hz ((e z hz).symm.trans eq)).elim

private theorem before_start (x : ℕ) : x < start x := by
  have : x < 2^x := Nat.lt_two_pow_self
  unfold start
  omega

theorem exists_unique : ∃! a, Greedy a := by
  classical
  let f (i : ℕ) := Classical.choose (prefix_tiled i)
  have h (i : ℕ) : Block 0 (start i) (f i) := Classical.choose_spec (prefix_tiled i)
  let a (x : ℕ) := f x x
  have ha : Greedy a := by
    intro x
    have e (y : ℕ) (hy : y ≤ x) : a y = f x y := by
      have u := before_start y
      have v := before_start x
      exact agree (f := f y) (g := f x) y (fun z hz => (h y).first (by omega)) (fun z hz => (h x).first (by omega))
    have ht := (h x).first (before_start x)
    refine ⟨ht.fits, ?_, ?_⟩
    · intro y hy
      rw [e y (by omega), e x le_rfl]
      exact ht.fresh _ hy
    · intro y hy c
      obtain ⟨z,hz,eq⟩ := ht.least y hy c
      exact ⟨z, hz, (e z (by omega)).trans eq⟩
  exact ⟨a, ha, fun b hb => funext fun x => agree x (fun y _ => hb y) (fun y _ => ha y)⟩

variable {a : ℕ → ℕ}

theorem Greedy.prefix_eq {f : ℕ → ℕ} {r x : ℕ}
    (ha : Greedy a) (hf : Block 0 r f) (hx : x < r) : a x = f x :=
  agree x (fun y _ => ha y) (fun y h => hf.first (by omega))

theorem Greedy.involution (ha : Greedy a) : Function.Involutive a := by
  intro x
  obtain ⟨f, hf⟩ := prefix_tiled x
  have h := before_start x
  rw [ha.prefix_eq hf h, ha.prefix_eq hf (hf.bounds _ (by omega) h).2]
  exact hf.inv _ (by omega) h

theorem Greedy.jacobsthal (ha : Greedy a) (x : ℕ) : ∃ k, Nat.dist x (a x) = jac k := by
  obtain ⟨f, hf⟩ := prefix_tiled x
  have h := before_start x
  rw [ha.prefix_eq hf h]
  exact hf.gaps _ (by omega) h

/-- The choice at each index is lexicographically forced, even when compared
    only to competitors that extend to an infinite injection. -/
def Earliest (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ (∀ x, compatible x (f x)) ∧
    ∀ b : ℕ → ℕ, Function.Injective b → (∀ x, compatible x (b x)) →
      ∀ x, (∀ y < x, b y = f y) → f x ≤ b x

theorem Greedy.earliest (ha : Greedy a) : Earliest a := by
  refine ⟨ha.involution.injective, fun x => (ha x).fits, ?_⟩
  intro b hb hc x e
  by_contra h
  obtain ⟨z,hz,eq⟩ := (ha x).least _ (by omega) (hc x)
  have := hb ((e z hz).trans eq)
  omega

theorem earliest_iff : Earliest a ↔ Greedy a := by
  refine ⟨fun h => ?_, fun h => h.earliest⟩
  obtain ⟨b,hb,_⟩ := exists_unique
  have he := hb.earliest
  have eq : a = b := by
    funext x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      exact le_antisymm (h.2.2 b he.1 he.2.1 x (fun y hy => (ih y hy).symm))
        (he.2.2 a h.1 h.2.1 x ih)
  exact eq.symm ▸ hb

theorem Greedy.exchange_eq (ha : Greedy a) {i x : ℕ} (h : start i ≤ x) (k : x < stop i) :
    a x = exchange i x := by
  obtain ⟨f,hf⟩ := prefix_tiled i
  have u := hf.join (exchange_block i) (by omega) (by unfold stop; omega)
  rw [ha.prefix_eq u k, glue, ite_eq_right (not_lt_of_ge h)]

theorem Greedy.copy_eq (ha : Greedy a) {i x : ℕ}
    (hl : stop i ≤ 4 * 2^i + x) (hr : 4 * 2^i + x < start (i + 1)) :
    a (4 * 2^i + x) = 4 * 2^i + a x := by
  obtain ⟨f,hf⟩ := prefix_tiled i
  obtain ⟨g,hg⟩ := short_prefix i (fun j _ => prefix_tiled j)
  have u := hf.join (exchange_block i) (by omega) (by unfold stop; omega)
  have lim := limits i
  have v := u.join hg.copy (by omega) (by omega)
  rw [ha.prefix_eq v hr, glue, ite_eq_right (not_lt_of_ge hl), liftBlock, Nat.add_sub_cancel_left,
    ha.prefix_eq hg (show x < start (i + 1) - 4 * 2^i by omega)]

theorem Greedy.initial_eq (ha : Greedy a) {x : ℕ} (hx : x < 3) : a x = x :=
  ha.prefix_eq (initial le_rfl) hx

theorem Greedy.dyadic_le (ha : Greedy a) {x k : ℕ} (hx : x ≤ 2^k) : a x ≤ 2^k := by
  by_cases hk : k < 2
  · have t : 2^k ≤ (2:ℕ)^1 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at t
    rwa [ha.initial_eq (by omega)]
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  rw [hi, pow_add] at hx ⊢
  change x ≤ 4 * 2^i at hx
  change a x ≤ 4 * 2^i
  have lim := limits i
  by_cases hs : x < stop i
  · obtain ⟨f,hf⟩ := prefix_tiled i
    have u := hf.join (exchange_block i) (by omega) (by unfold stop; omega)
    rw [ha.prefix_eq u hs]
    have := (u.bounds x (by omega) hs).2
    omega
  · have e := ha.copy_eq (i := i) (x := 0) (by omega) (by omega)
    rw [ha.initial_eq (x := 0) (by omega)] at e
    rw [show x = 4 * 2^i + 0 by omega, e]
    omega

theorem Greedy.dyadic (ha : Greedy a) (x k : ℕ) : a x ≤ 2^k ↔ x ≤ 2^k := by
  constructor
  · intro h
    have t := ha.dyadic_le h
    rwa [ha.involution x] at t
  · exact ha.dyadic_le

/-- Every Jacobsthal number really occurs, arbitrarily far out. -/
theorem Greedy.unbounded_occurrences (ha : Greedy a) (k N : ℕ) :
    ∃ x > N, Nat.dist x (a x) = jac k := by
  have seed : ∃ x > 0, Nat.dist x (a x) = jac k := by
    cases k with
    | zero => exact ⟨1, by omega, by rw [ha.initial_eq (by omega), Nat.dist_self, jac]⟩
    | succ i =>
      have t := width i
      have u : start i < stop i := by unfold stop; omega
      refine ⟨start i, by unfold start; omega, ?_⟩
      rw [ha.exchange_eq le_rfl u, exchange, ite_eq_left (by omega)]
      unfold Nat.dist
      omega
  obtain ⟨x,hx,h⟩ := seed
  let i := x + N
  have hp : x + N < 2^i := Nat.lt_two_pow_self
  have lim := limits i
  have hr : 4 * 2^i + x < start (i + 1) := by
    unfold start
    rw [pow_succ]
    omega
  refine ⟨4 * 2^i + x, by omega, ?_⟩
  rw [ha.copy_eq (by omega) hr]
  unfold Nat.dist at *
  omega

theorem sigrist (ha : Earliest a) (x : ℕ) : ∃ k, Nat.dist x (a x) = jac k :=
  (earliest_iff.mp ha).jacobsthal x

theorem exact_gaps (ha : Earliest a) (m : ℕ) :
    (∀ N, ∃ x > N, Nat.dist x (a x) = m) ↔ ∃ k, m = jac k := by
  constructor
  · intro h
    obtain ⟨x, _, e⟩ := h 0
    rw [← e]
    exact sigrist ha x
  · rintro ⟨k, rfl⟩
    exact (earliest_iff.mp ha).unbounded_occurrences k

/-- The magnitude of the negative part, including all of its binary digits. -/
def mask : ℕ → ℕ
  | 0 => 0
  | x + 1 => 2 * mask (up (x + 1)) + if (x + 1) % 4 = 3 then 1 else 0
termination_by x => x
decreasing_by exact up_lt (by omega)

theorem mask_step (x : ℕ) :
    mask x = 2 * mask (up x) + if x % 4 = 3 then 1 else 0 := by
  cases x with
  | zero => simp [mask, up]
  | succ x => rw [mask]

theorem digits (x : ℕ) :
    mask x / 2 = mask (up x) ∧
    (x + mask x) / 2 = up x + mask (up x) ∧
    (mask x % 2 = 1 ↔ x % 4 = 3) ∧
    ((x + mask x) % 2 = 1 ↔ x % 4 = 1) := by
  have := digit_rule x
  rw [mask_step x]
  split <;> omega

theorem mask_bits (x i : ℕ) : (mask x).testBit i = true ↔ negDigit x i := by
  induction i generalizing x with
  | zero =>
    rw [Nat.testBit_zero, decide_eq_true_eq, negDigit]
    exact (digits x).2.2.1
  | succ i ih => rw [Nat.testBit_add_one, (digits x).1, ih, negDigit]

/-- The difference of p and m is a signed nonadjacent representation if
    their binary supports are disjoint and the union has no adjacent places. -/
def NAF (p m : ℕ) : Prop := ∀ i : ℕ,
  ¬(p.testBit i = true ∧ m.testBit i = true) ∧
  ((p.testBit i = true ∨ m.testBit i = true) →
   ¬(p.testBit (i + 1) = true ∨ m.testBit (i + 1) = true))

theorem mask_naf (x : ℕ) : NAF (x + mask x) (mask x) := by
  intro i
  induction i generalizing x with
  | zero =>
    simp only [Nat.testBit_add_one, (digits x).1, (digits x).2.1, Nat.testBit_zero,
      decide_eq_true_eq, (digits x).2.2.1, (digits x).2.2.2,
      (digits (up x)).2.2.1, (digits (up x)).2.2.2]
    have := digit_rule x
    omega
  | succ i ih =>
    simp only [Nat.testBit_succ, (digits x).1, (digits x).2.1]
    simpa only [Nat.testBit_add_one] using ih (up x)

theorem NAF.half {p m : ℕ} (h : NAF p m) : NAF (p / 2) (m / 2) := by
  intro i
  have g := h (i + 1)
  simpa only [Nat.testBit_add_one] using g

/-- This characterizes the mask without referring to any conversion algorithm. -/
theorem unique_mask {m x : ℕ} : NAF (x + m) m ↔ m = mask x := by
  refine ⟨fun h => ?_, fun e => e.symm ▸ mask_naf x⟩
  apply Nat.eq_of_testBit_eq
  intro i
  induction i generalizing x m with
  | zero =>
    have c := h 0
    simp only [Nat.testBit_add_one, Nat.testBit_zero, decide_eq_true_eq] at c
    rw [Nat.testBit_zero, Nat.testBit_zero]
    have hx := (digits x).2.2.1
    rw [show m % 2 = mask x % 2 by omega]
  | succ i ih =>
    have c := h 0
    simp only [Nat.testBit_add_one, Nat.testBit_zero, decide_eq_true_eq] at c
    have ht := h.half
    rw [show (x + m) / 2 = up x + m / 2 by unfold up; split <;> omega] at ht
    rw [Nat.testBit_add_one, Nat.testBit_add_one, (digits x).1]
    exact ih ht

theorem bitwise (x y : ℕ) : mask x &&& mask y = 0 ↔ compatible x y := by
  constructor
  · intro e i h g
    have a := congrArg (fun z : ℕ => z.testBit i) e
    change (mask x &&& mask y).testBit i = _ at a
    rw [Nat.testBit_and, (mask_bits _ _).mpr h, (mask_bits _ _).mpr g, Nat.zero_testBit] at a
    contradiction
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit, Bool.eq_false_iff, Ne, Bool.and_eq_true, mask_bits, mask_bits]
    exact fun a => h i a.1 a.2

/-- The definition of A377980 in terms of bitwise AND and lexicographic order. -/
def Sigrist (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ (∀ x, mask x &&& mask (a x) = 0) ∧
    ∀ b : ℕ → ℕ, Function.Injective b → (∀ x, mask x &&& mask (b x) = 0) →
      ∀ x, (∀ y < x, b y = a y) → a x ≤ b x

theorem sigrist_iff : Sigrist a ↔ Greedy a := by
  simp only [Sigrist, bitwise, ← earliest_iff, Earliest]

theorem unique_sigrist : ∃! a, Sigrist a := by
  simp only [sigrist_iff]
  exact exists_unique

theorem a377980 (ha : Sigrist a) (x : ℕ) : ∃ k, Nat.dist x (a x) = jac k :=
  (sigrist_iff.mp ha).jacobsthal x

theorem a377980_strong (ha : Sigrist a) (m : ℕ) :
    (∀ N, ∃ x > N, Nat.dist x (a x) = m) ↔ ∃ k, m = jac k :=
  exact_gaps (sigrist_iff.mp ha).earliest m

#print axioms digit_rule
#print axioms up_lt
#print axioms window
#print axioms width
#print axioms exists_unique
#print axioms earliest_iff
#print axioms Greedy.involution
#print axioms Greedy.dyadic
#print axioms Greedy.exchange_eq
#print axioms Greedy.copy_eq
#print axioms sigrist
#print axioms exact_gaps
#print axioms mask_bits
#print axioms mask_naf
#print axioms unique_mask
#print axioms bitwise
#print axioms unique_sigrist
#print axioms a377980
#print axioms a377980_strong


end JacobsthalSwaps
end
