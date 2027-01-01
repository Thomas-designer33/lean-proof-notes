/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Three empirical properties of Rémy Sigrist's A370790 follow from one
  formula using the May code A303767. We prove the greedy traversal
  property of the code directly from the cyclic shift of a shorter row.
-/
module
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace MayBlocks

/-- The supports of the binary expansions are comparable by inclusion. -/
def nested (x y : ℕ) : Prop := x &&& y = x ∨ x &&& y = y

/-- The rule of A370790 also allows disjoint supports. -/
def allowed (x y : ℕ) : Prop := x &&& y = 0 ∨ nested x y

private theorem topBit {k x : ℕ} (hx : x < 2^k) (i : ℕ) :
    (2^k + x).testBit i = if i = k then true else x.testBit i := by
  induction k generalizing x i with
  | zero =>
    rw [pow_zero] at hx ⊢
    have h : x = 0 := by omega
    subst x
    cases i with
    | zero => rfl
    | succ i =>
      rw [Nat.testBit_succ, ite_eq_right (by omega), Nat.zero_testBit]
      exact Nat.zero_testBit _
  | succ k ih =>
    rw [pow_succ] at hx ⊢
    cases i with
    | zero =>
      rw [ite_eq_right (by omega), Nat.testBit_zero, Nat.testBit_zero,
        show (2^k * 2 + x) % 2 = x % 2 by omega]
    | succ i =>
      rw [Nat.testBit_succ, show (2^k * 2 + x) / 2 = 2^k + x / 2 by omega,
        ih (by omega), Nat.testBit_succ]
      simp only [Nat.succ.injEq]

theorem and_cross {x k : ℕ} (hx : x < 2^k) (y : ℕ) (hy : y < 2^k) :
    x &&& (2^k + y) = x &&& y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, topBit hy]
  split
  · subst i
    rw [Nat.testBit_eq_false_of_lt hx]
    rfl
  · rfl

theorem and_same {x y k : ℕ} (hx : x < 2^k) (hy : y < 2^k) :
    (2^k + x) &&& (2^k + y) = 2^k + (x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, topBit hx, topBit hy,
    topBit (lt_of_le_of_lt Nat.and_le_left hx), Nat.testBit_and]
  split <;> rfl

theorem above_nested {x y k : ℕ} (hx : x < 2^k) (hy : y < 2^k) :
    nested (2^k+x) (2^k+y) ↔ nested x y := by
  unfold nested
  rw [and_same hx hy, Nat.add_left_cancel_iff, Nat.add_left_cancel_iff]

theorem above_allowed {x y k : ℕ} (hx : x < 2^k) (hy : y < 2^k) :
    allowed (2^k+x) (2^k+y) ↔ nested x y := by
  unfold allowed
  rw [above_nested hx hy, and_same hx hy, or_iff_right]
  have : 0 < (2:ℕ)^k := Nat.pow_pos (by omega)
  omega

/-- A listing of [0,m) that always takes the smallest remaining neighbor.
    The initial vertex is free and will change under a rotation. -/
structure Tour (R : ℕ → ℕ → Prop) (m : ℕ) (f : ℕ → ℕ) : Prop where
  bound : ∀ i, i < m → f i < m
  inj : ∀ i j, i < m → j < m → f i = f j → i = j
  onto : ∀ x, x < m → ∃ i < m, f i = x
  edge : ∀ i, i + 1 < m → R (f i) (f (i + 1))
  least : ∀ i j, i < j → j < m → R (f i) (f j) → f (i + 1) ≤ f j

variable {R S : ℕ → ℕ → Prop} {m : ℕ} {f g : ℕ → ℕ}

theorem Tour.congr (h : Tour R m f) (e : ∀ i < m, g i = f i) : Tour R m g := by
  constructor
  · intro i hi
    rw [e i hi]
    exact h.bound i hi
  · intro i j hi hj he
    rw [e i hi, e j hj] at he
    exact h.inj i j hi hj he
  · intro x hx
    obtain ⟨i,hi,ei⟩ := h.onto x hx
    exact ⟨i,hi,(e _ hi).trans ei⟩
  · intro i hi
    rw [e i (by omega), e _ hi]
    exact h.edge _ hi
  · intro i j hij hj r
    rw [e i (by omega), e j hj] at r
    rw [e (i+1) (by omega), e j hj]
    exact h.least i j hij hj r

theorem singleton_tour (R : ℕ → ℕ → Prop) : Tour R 1 (fun _ => 0) := by
  refine ⟨fun _ _ => Nat.zero_lt_one, fun _ _ _ _ _ => by omega, ?_,
    fun _ _ => by omega, fun _ _ _ _ _ => le_rfl⟩
  exact fun x hx => ⟨0, by omega, by omega⟩

def join (m : ℕ) (f g : ℕ → ℕ) (i : ℕ) :=
  if i < m then f i else m + g (i - m)

/-- To join two tours it suffices to check the upper copy of the relation
    and the single step across the boundary. -/
theorem Tour.joined (u : Tour R m f) (v : Tour S m g) (hm : 0 < m)
    (lift : ∀ x y, x < m → y < m → (R (m+x) (m+y) ↔ S x y))
    (bridge : R (f (m-1)) (m+g 0))
    (minimum : ∀ y < m, R (f (m-1)) (m+y) → g 0 ≤ y) :
    Tour R (m*2) (join m f g) := by
  constructor
  · intro i hi
    unfold join
    split
    · have := u.bound i (by omega)
      omega
    · have := v.bound (i-m) (by omega)
      omega
  · intro i j hi hj eq
    unfold join at eq
    by_cases a : i < m
    · rw [ite_eq_left a] at eq
      have := u.bound i a
      split at eq
      · exact u.inj i j a (by omega) eq
      · omega
    · rw [ite_eq_right a] at eq
      split at eq
      · have := u.bound j (by omega)
        omega
      · have := v.inj (i-m) (j-m) (by omega) (by omega) (Nat.add_left_cancel eq)
        omega
  · intro x hx
    by_cases a : x < m
    · obtain ⟨i,h,e⟩ := u.onto _ a
      exact ⟨i,by omega,by rw [join, ite_eq_left h, e]⟩
    · obtain ⟨i,h,e⟩ := v.onto (x-m) (by omega)
      refine ⟨m+i,by omega,?_⟩
      rw [join, ite_eq_right (by omega), Nat.add_sub_cancel_left, e]
      omega
  · intro i hi
    unfold join
    by_cases a : i+1 < m
    · rw [ite_eq_left (show i < m by omega), ite_eq_left a]
      exact u.edge _ a
    rw [ite_eq_right a]
    split
    · rwa [show i + 1 - m = 0 by omega, show i = m-1 by omega]
    · rw [show i+1-m = i-m+1 by omega]
      exact (lift _ _ (v.bound _ (by omega)) (v.bound _ (by omega))).mpr
        (v.edge (i-m) (by omega))
  · intro i j hij hj r
    unfold join at *
    by_cases a : j < m
    · rw [ite_eq_left (show i < m by omega), ite_eq_left a] at r
      rw [ite_eq_left (show i+1 < m by omega), ite_eq_left a]
      exact u.least i j hij a r
    rw [ite_eq_right a] at r ⊢
    by_cases b : i < m
    · rw [ite_eq_left b] at r
      split
      · have := u.bound (i+1) (by omega)
        omega
      · rw [show i = m-1 by omega] at r
        rw [show i+1-m = 0 by omega]
        exact Nat.add_le_add_left (minimum _ (v.bound _ (by omega)) r) _
    · rw [ite_eq_right b] at r
      rw [ite_eq_right (by omega), show i+1-m = i-m+1 by omega]
      have rel := (lift _ _ (v.bound _ (by omega)) (v.bound _ (by omega))).mp r
      exact Nat.add_le_add_left (v.least (i-m) (j-m) (by omega) (by omega) rel) _

/-- Move the last entry to the front. -/
def rotate (m : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i = 0 then f (m-1) else f (i-1)

theorem Tour.rotated (h : Tour nested m f) (hz : f 0 = 0) :
    Tour nested m (rotate m f) := by
  constructor
  · intro i hi
    unfold rotate
    split <;> exact h.bound _ (by omega)
  · intro i j hi hj e
    unfold rotate at e
    split at e <;> split at e <;>
      have := h.inj _ _ (by omega) (by omega) e <;> omega
  · intro x hx
    obtain ⟨j,hj,e⟩ := h.onto _ hx
    by_cases a : j = m-1
    · subst j
      exact ⟨0, by omega, by simp [rotate,e]⟩
    · exact ⟨j+1, by omega, by simp [rotate,e]⟩
  · intro i hi
    rw [rotate,rotate,ite_eq_right (show i+1 ≠ 0 by omega),Nat.add_sub_cancel]
    split
    · subst i
      simp [nested,hz]
    · have e := h.edge (i-1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at e
  · intro i j hij hj r
    unfold rotate at *
    rw [ite_eq_right (show j ≠ 0 by omega)] at r ⊢
    rw [ite_eq_right (show i+1 ≠ 0 by omega),Nat.add_sub_cancel]
    split at r
    · subst i
      rw [hz]
      exact Nat.zero_le _
    · have e := h.least (i-1) (j-1) (by omega) (by omega) r
      rwa [Nat.sub_add_cancel (by omega)] at e

/-- May code on the numbers with at most k bits, using the recursion of A303767. -/
def may : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | k+1 => join (2^k) (may k) (rotate (2^k) (may k))

theorem may_zero (k : ℕ) : may k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [may, join, ite_eq_left (Nat.pow_pos (by omega)), ih]

theorem may_tour (k : ℕ) : Tour nested (2^k) (may k) := by
  induction k with
  | zero => exact singleton_tour nested
  | succ k ih =>
    have hp : 0 < (2:ℕ)^k := Nat.pow_pos (by omega)
    rw [pow_succ,may]
    apply ih.joined (ih.rotated (may_zero _)) hp (fun _ _ h g => above_nested h g)
    · rw [rotate,ite_eq_left rfl]
      exact .inl (by rw [and_cross (ih.bound _ (by omega)) _ (ih.bound _ (by omega)),
        Nat.and_self])
    · intro y hy he
      have hv := ih.bound (2^k-1) (by omega)
      rw [nested,and_cross hv y hy] at he
      rw [rotate,ite_eq_left rfl]
      have h1 : may k (2^k-1) &&& y ≤ may k (2^k-1) := Nat.and_le_left
      have h2 : may k (2^k-1) &&& y ≤ y := Nat.and_le_right
      omega

/-- The candidate sequence. A070939(0) is one, so we use log base two plus one. -/
def seq (n : ℕ) :=
  if n = 0 then 0 else
    let k := Nat.log 2 n
    2^k + may k (n - 2^k)

def digits (n : ℕ) := Nat.log 2 n + 1

theorem seq_block (k r : ℕ) (hr : r < 2^k) :
    seq (2^k+r) = 2^k + may k r := by
  have hp : 0 < (2:ℕ)^k := Nat.pow_pos (by omega)
  have e : Nat.log 2 (2^k+r) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  simp [seq, e]

theorem power (k : ℕ) : seq (2^k) = 2^k := by
  simpa only [may_zero, add_zero] using seq_block k 0 (Nat.pow_pos (by omega))

theorem seq_tour (k : ℕ) : Tour allowed (2^k) seq := by
  induction k with
  | zero =>
    apply (singleton_tour allowed).congr
    intro i h
    have : i = 0 := by omega
    simp [this,seq]
  | succ k ih =>
    have hp : 0 < (2:ℕ)^k := Nat.pow_pos (by omega)
    have mid : allowed (seq (2^k-1)) (2^k + may k 0) := by
      apply Or.inl
      rw [may_zero, and_cross (ih.bound _ (by omega)) _ hp, Nat.and_zero]
    have u := ih.joined (may_tour k) hp (fun _ _ h g => above_allowed h g) mid
      (fun y _ _ => by rw [may_zero]; omega)
    rw [pow_succ]
    apply u.congr
    intro i hi
    unfold join
    split
    · rfl
    · have e := seq_block k (i-2^k) (by omega)
      rwa [Nat.add_sub_of_le (by omega)] at e

theorem seq_perm : Function.Bijective seq := by
  constructor
  · intro i j h
    have hlt : i+j < 2^(i+j) := Nat.lt_two_pow_self
    exact (seq_tour (i+j)).inj _ _ (by omega) (by omega) h
  · intro y
    obtain ⟨i,_,h⟩ := (seq_tour y).onto y Nat.lt_two_pow_self
    exact ⟨i,h⟩

theorem legal (i : ℕ) : allowed (seq i) (seq (i+1)) :=
  (seq_tour (i+1)).edge _ Nat.lt_two_pow_self

theorem least_next {i y : ℕ} (fresh : ∀ j ≤ i, seq j ≠ y)
    (rel : allowed (seq i) y) : seq (i+1) ≤ y := by
  obtain ⟨j,hj⟩ := seq_perm.2 y
  have h : i < j := by
    by_contra e
    exact fresh j (by omega) hj
  rw [← hj] at rel ⊢
  exact (seq_tour j).least i j h Nat.lt_two_pow_self rel

def Valid (a : ℕ → ℕ) := Function.Injective a ∧ ∀ i, allowed (a i) (a (i+1))

/-- The exact global lexicographic condition of A370790. -/
def Earliest (a : ℕ → ℕ) := Valid a ∧
  ∀ b : ℕ → ℕ, Valid b → ∀ n, (∀ i < n, b i = a i) → a n ≤ b n

theorem earliest : Earliest seq := by
  refine ⟨⟨seq_perm.1, legal⟩, ?_⟩
  intro b h n same
  cases n with
  | zero => simp [seq]
  | succ i =>
    apply least_next
    · intro j hj eq
      have he := h.1 ((same j (by omega)).trans eq)
      omega
    · rw [← same i (by omega)]
      exact h.2 _

theorem characterized {a : ℕ → ℕ} : Earliest a ↔ a = seq := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ earliest⟩
  funext x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    exact le_antisymm (h.2 seq earliest.1 x (fun i hi => (ih i hi).symm))
      (earliest.2 a h.1 x ih)

theorem stable {k x : ℕ} (hx : x < 2^k) {l : ℕ} (h : k ≤ l) :
    may l x = may k x := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    have he : x < 2^l := hx.trans_le (Nat.pow_le_pow_right (by omega) hl)
    rw [may, join, ite_eq_left he, ih]

def code (x : ℕ) := may x x

theorem code_eq {x k : ℕ} (hx : x < 2^k) : code x = may k x := by
  rcases le_total k x with h | h
  · exact stable hx h
  · exact (stable Nat.lt_two_pow_self h).symm

theorem code_recursion (k r : ℕ) (hr : r < 2^k) :
    code (2^k+r) = 2^k + code (if r = 0 then 2^k-1 else r-1) := by
  rw [code_eq (k := k+1) (by rw [pow_succ]; omega),may,join,ite_eq_right (by omega),
    Nat.add_sub_cancel_left, rotate]
  split
  · rw [code_eq (k := k) (by omega)]
  · rw [code_eq (k := k) (by omega)]

theorem may_formula {a : ℕ → ℕ} (ha : Earliest a) {r k : ℕ} (hr : r < 2^k) :
    a (2^k+r) = 2^k + code r := by
  rw [characterized.mp ha, seq_block k r hr, code_eq hr]

theorem block_of_pos {x : ℕ} (h : x ≠ 0) :
    ∃ k r : ℕ, r < 2^k ∧ x = 2^k+r := by
  have hu := Nat.lt_pow_succ_log_self (b := 2) (by omega) x
  rw [pow_succ] at hu
  have hl := Nat.pow_log_le_self 2 h
  exact ⟨Nat.log 2 x, x-2^(Nat.log 2 x), by omega, by omega⟩

theorem same_length (x : ℕ) : digits (seq x) = digits x := by
  by_cases h : x = 0
  · simp [h,seq]
  obtain ⟨k,r,hr,rfl⟩ := block_of_pos h
  have hlog (y : ℕ) (hy : y < 2^k) : Nat.log 2 (2^k + y) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  rw [digits, digits, seq_block k r hr, hlog _ ((may_tour k).bound r hr), hlog _ hr]

theorem disjoint_iff (n : ℕ) : seq n &&& seq (n+1) = 0 ↔ ∃ k : ℕ, n = 2^k-1 := by
  constructor
  · intro h
    obtain ⟨k,r,hr,e⟩ := block_of_pos (Nat.succ_ne_zero n)
    by_cases z : r = 0
    · exact ⟨k, by omega⟩
    have u : seq n = 2^k + may k (r-1) := by
      have b := seq_block k (r-1) (by omega)
      rwa [show 2^k+(r-1) = n by omega] at b
    change n + 1 = 2^k + r at e
    rw [e, u, seq_block k r hr, and_same ((may_tour k).bound _ (by omega))
        ((may_tour k).bound _ hr)] at h
    omega
  · rintro ⟨k,rfl⟩
    have hp : 0 < (2:ℕ)^k := Nat.pow_pos (by omega)
    have hl := (seq_tour k).bound (2^k-1) (by omega)
    have hb := and_cross hl 0 hp
    rw [Nat.sub_add_cancel hp,power]
    simpa only [Nat.add_zero, Nat.and_zero] using hb

/-- All three observations, with the zero index included. -/
theorem sigrist {a : ℕ → ℕ} (ha : Earliest a) :
    (∀ k : ℕ, a (2^k) = 2^k) ∧
    (∀ n, a n &&& a (n+1) = 0 ↔ ∃ k : ℕ, n = 2^k-1) ∧
    (∀ n, digits (a n) = digits n) := by
  rw [characterized.mp ha]
  exact ⟨power,disjoint_iff,same_length⟩

#print axioms may_tour
#print axioms seq_perm
#print axioms earliest
#print axioms characterized
#print axioms code_recursion
#print axioms may_formula
#print axioms sigrist


end MayBlocks
end
