/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A306696. Odd positions in each level of the greedy sequence
  are the initial points of residue classes, refined one at a time.
-/
module
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Function
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace GreedyReflections

/- A row contains b odd starting points, in increasing order. The shortest
period is 2p, where p is the largest power of two at most b. -/
structure Row where
  b : ℕ
  p : ℕ
  s : ℕ → ℕ

namespace Row
variable {R : Row} {x y z i j k m : ℕ}

def cut (R : Row) := 2*R.p-R.b-1
def width (R : Row) (i : ℕ) := if i ≤ R.cut then 2*R.p else 4*R.p
def cell (R : Row) (i x : ℕ) := i < R.b ∧ x ≡ R.s i [MOD R.width i]
def first (R : Row) := R.s 0
def parent (R : Row) (i : ℕ) := if i ≤ R.cut then i else i-1

/-- Shift each ray by one period. Split the last short ray in two. -/
def next (R : Row) : Row where
  b := R.b+1
  p := if R.cut = 0 then 2*R.p else R.p
  s := fun i => R.s (R.parent i) + R.width i

structure Regular (R : Row) : Prop where
  pos : 0 < R.p
  lo : R.p ≤ R.b
  hi : R.b < 2*R.p
  start : R.p ≤ R.first
  last : R.s (R.b-1)+1 = 2*R.first
  lead : 1 < R.b → R.s 1 = R.first + R.p
  parity : ∀ i, i < R.b → R.s i % 2 = 1
  gap : ∀ i, i+1 < R.b → R.s i < R.s (i+1) ∧ R.s (i+1) ≤ R.s i + 2*R.p
  cover : ∀ x, x%2 = 1 → ∃ i, R.cell i x
  order : ∀ {i j k x y z}, R.cell i x → R.cell j y → R.cell k z →
    x+z = y+y → i ≤ j → j ≤ k → i = k

theorem cut_bound (h : R.Regular) : R.cut < R.b := by
  unfold cut
  have := h.lo
  have := h.hi
  omega

theorem parent_lt (h : R.Regular) (hi : i < R.next.b) : R.parent i < R.b := by
  have := cut_bound h
  change i < R.b + 1 at hi
  unfold parent
  split <;> omega

theorem parent_mono (h : i ≤ j) : R.parent i ≤ R.parent j := by
  unfold parent
  split_ifs <;> omega

theorem parent_pair (h : i < j) (he : R.parent i = R.parent j) :
    i = R.cut ∧ j = R.cut+1 := by
  unfold parent at he
  split_ifs at he <;> omega

theorem next_width (h : R.Regular) (i : ℕ) (hi : i < R.next.b) :
    R.next.width i = if i < R.cut then 2*R.p else 4*R.p := by
  have := h.lo
  have := h.hi
  change i < R.b+1 at hi
  unfold width
  by_cases h0 : R.cut = 0
  · have he : R.next.p = 2*R.p := by simp [next,h0]
    have hcut : i ≤ R.next.cut := by
      unfold cut
      rw [he]
      change i ≤ 2*(2*R.p) - (R.b+1) - 1
      omega
    rw [ite_eq_left hcut, he,ite_eq_right (by omega : ¬ i < R.cut)]
    omega
  · have he : R.next.p = R.p := by simp [next,h0]
    have hcut : i ≤ R.next.cut ↔ i < R.cut := by
      unfold cut
      rw [he]
      change i ≤ 2*R.p - (R.b+1) - 1 ↔ _
      unfold cut at h0
      omega
    simp only [he,hcut]

theorem next_first (R : Row) : R.next.first = R.first+2*R.p := by
  simp [first,next,parent,width]

theorem next_last (h : R.Regular) : R.next.s (R.next.b-1)+1 = 2*R.next.first := by
  have := cut_bound h
  have := h.last
  rw [next_first]
  change R.s (R.parent (R.b+1-1)) + R.width (R.b+1-1)+1 = _
  rw [Nat.add_sub_cancel]
  unfold parent width
  split <;> omega

theorem next_lead (h : R.Regular) : R.next.s 1 = R.next.first+R.next.p := by
  rw [next_first]
  change R.s (R.parent 1)+R.width 1 = _ + (if R.cut = 0 then 2*R.p else R.p)
  have := cut_bound h
  unfold parent width
  split_ifs
  all_goals first | omega | (have := h.lead (by omega); omega) | (change R.s 0 + _ = _; unfold first; omega)

theorem next_gap (h : R.Regular) (hi : i+1 < R.next.b) :
    R.next.s i < R.next.s (i+1) ∧ R.next.s (i+1) ≤ R.next.s i + 2*R.next.p := by
  have h1 := parent_lt h hi
  have h2 := parent_mono (R:=R) (Nat.le_succ i)
  have h3 : R.p ≤ R.next.p := by simp only [next]; split <;> omega
  change R.s (R.parent i)+R.width i < R.s (R.parent (i+1))+R.width (i+1) ∧
    R.s (R.parent (i+1))+R.width (i+1) ≤ R.s (R.parent i)+R.width i+2*R.next.p
  by_cases he : R.parent i = R.parent (i+1)
  · obtain ⟨he',_⟩ := parent_pair (Nat.lt_succ_self i) he
    have := h.pos
    rw [he]
    unfold width
    split_ifs <;> omega
  · have hp : R.parent (i+1) = R.parent i + 1 := by
      unfold parent at *
      split_ifs at * <;> omega
    have hw : R.width i = R.width (i+1) := by
      unfold parent at he
      unfold width
      split_ifs at * <;> omega
    rw [hp] at h1 ⊢
    obtain ⟨h₁,h₂⟩ := h.gap _ h1
    rw [hw]
    omega


theorem mod_gap (h : x ≡ y [MOD m]) (hxy : x < y) : x + m ≤ y := by
  have := Nat.le_of_dvd (show 0 < y-x by omega) ((Nat.modEq_iff_dvd' hxy.le).mp h)
  omega

theorem mod_split (h : x ≡ y [MOD m]) :
    x ≡ y [MOD 2*m] ∨ x ≡ y+m [MOD 2*m] := by
  obtain ⟨t,ht⟩ := Nat.modEq_iff_dvd.mp h
  rcases (show t = 2*(t/2) ∨ t = 2*(t/2)+1 by omega) with ht' | ht'
  · left
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨t/2,?_⟩
    push_cast
    rw [ht]
    conv_lhs => rhs; rw [ht']
    ring
  · right
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨t/2+1,?_⟩
    push_cast
    rw [ht'] at ht
    linarith only [ht]

theorem parent_cell (h : R.Regular) (hi : R.next.cell i x) :
    R.cell (R.parent i) x := by
  obtain ⟨hi,hx⟩ := hi
  refine ⟨parent_lt h hi,?_⟩
  rw [next_width h _ hi] at hx
  change x ≡ R.s (R.parent i) + R.width i [MOD _] at hx
  rcases lt_trichotomy i R.cut with hl|he|hg
  · rw [ite_eq_left hl] at hx
    rw [show R.width i = 2*R.p by unfold width; split <;> omega, Nat.modEq_add_modulus_iff] at hx
    rwa [show R.width (R.parent i) = 2*R.p by unfold width parent; split_ifs <;> omega]
  · rw [ite_eq_right (by omega : ¬ i < R.cut)] at hx
    have h' := Nat.ModEq.of_dvd (show 2*R.p ∣ 4*R.p from ⟨2,by omega⟩) hx
    rw [show R.width i = 2*R.p by unfold width; split <;> omega, Nat.modEq_add_modulus_iff] at h'
    rwa [show R.width (R.parent i) = 2*R.p by unfold width parent; split_ifs <;> omega]
  · rw [ite_eq_right (by omega : ¬ i < R.cut)] at hx
    rw [show R.width i = 4*R.p by unfold width; split <;> omega, Nat.modEq_add_modulus_iff] at hx
    exact Nat.ModEq.of_dvd (by
      unfold width
      split
      · exact ⟨2,by omega⟩
      · exact dvd_refl _) hx

theorem next_cover (h : R.Regular) (hx : x%2 = 1) : ∃ i, R.next.cell i x := by
  obtain ⟨i,hi,he⟩ := h.cover x hx
  have h1 : i < R.next.b := by change i < R.b+1; omega
  have h2 : i+1 < R.next.b := by change i+1 < R.b+1; omega
  have h3 : R.parent (i+1) = i ↔ R.cut ≤ i := by unfold parent; split <;> omega
  rcases lt_trichotomy i R.cut with hl|eq|hg
  · refine ⟨i,h1,?_⟩
    rw [next_width h _ h1,ite_eq_left hl]
    change x ≡ R.s (R.parent i) + R.width i [MOD _]
    rw [show R.parent i = i by unfold parent; split <;> omega]
    rw [show R.width i = 2*R.p by unfold width; split <;> omega] at he ⊢
    rwa [Nat.modEq_add_modulus_iff]
  · rw [show R.width i = 2*R.p by unfold width; split <;> omega] at he
    have hm := mod_split he
    rw [show 2*(2*R.p)=4*R.p by omega] at hm
    rcases hm with hm|hm
    · refine ⟨i+1,h2,?_⟩
      rw [next_width h _ h2,ite_eq_right (by omega : ¬ i+1 < R.cut)]
      change x ≡ R.s (R.parent (i+1)) + R.width (i+1) [MOD _]
      rwa [h3.mpr (by omega),show R.width (i+1) = 4*R.p by unfold width; split <;> omega,
        Nat.modEq_add_modulus_iff]
    · refine ⟨i,h1,?_⟩
      rw [next_width h _ h1,ite_eq_right (by omega : ¬ i < R.cut)]
      change x ≡ R.s (R.parent i) + R.width i [MOD _]
      rwa [show R.parent i = i by unfold parent; split <;> omega,
        show R.width i = 2*R.p by unfold width; split <;> omega]
  · refine ⟨i+1,h2,?_⟩
    rw [next_width h _ h2,ite_eq_right (by omega : ¬ i+1 < R.cut)]
    change x ≡ R.s (R.parent (i+1)) + R.width (i+1) [MOD _]
    rw [h3.mpr (by omega),show R.width (i+1) = 4*R.p by unfold width; split <;> omega,
      Nat.modEq_add_modulus_iff]
    rwa [show R.width i = 4*R.p by unfold width; split <;> omega] at he

theorem reflected (e : x+z = y+y) (hx : x ≡ y [MOD m]) :
    x ≡ z [MOD m] := by
  have hz : z ≡ y [MOD m] := hx.add_left_cancel (by rw [e])
  exact hx.trans hz.symm

/-- In an arithmetic progression the middle class cannot lie between
the endpoint classes, except when all three classes coincide. -/
theorem next_order (h : R.Regular)
    (hx : R.next.cell i x) (hy : R.next.cell j y) (hz : R.next.cell k z)
    (e : x+z = y+y) (h₁ : i ≤ j) (h₂ : j ≤ k) : i = k := by
  have ep := h.order (parent_cell h hx) (parent_cell h hy) (parent_cell h hz)
    e (parent_mono h₁) (parent_mono h₂)
  by_contra hne
  obtain ⟨hi,hk⟩ := parent_pair (by omega : i < k) ep
  have wi : R.next.width i = 4*R.p := by rw [next_width h i hx.1,ite_eq_right (by omega)]
  have wk : R.next.width k = 4*R.p := by rw [next_width h k hz.1,ite_eq_right (by omega)]
  have eq : x ≡ z [MOD 4*R.p] := by
    rcases (show j = i ∨ j = k by omega) with rfl|rfl
    · rw [← wi]
      exact reflected e (hx.2.trans hy.2.symm)
    · rw [← wk]
      exact (reflected (by rwa [add_comm] : z+x = y+y) (hz.2.trans hy.2.symm)).symm
  have hx' := hx.2
  have hz' := hz.2
  rw [wi] at hx'
  rw [wk] at hz'
  have hh := hx'.symm.trans (eq.trans hz')
  change R.s (R.parent i)+R.width i ≡ R.s (R.parent k)+R.width k [MOD 4*R.p] at hh
  rw [ep,show R.width i = 2*R.p by unfold width; split <;> omega,
    show R.width k = 4*R.p by unfold width; split <;> omega] at hh
  have := h.pos
  have := mod_gap hh (by omega)
  omega

theorem step (h : R.Regular) : R.next.Regular := by
  have hl := h.lo
  have hu := h.hi
  have hp := h.pos
  refine ⟨?_,?_,?_,?_,next_last h,fun _ => next_lead h,?_,fun i => next_gap h,
    fun _ => next_cover h,next_order h⟩
  · simp only [next]; split <;> omega
  · simp only [next]; split <;> unfold cut at * <;> omega
  · simp only [next]; split <;> unfold cut at * <;> omega
  · rw [next_first]
    have := h.start
    simp only [next]
    split <;> omega
  · intro i hi
    have := h.parity _ (parent_lt h hi)
    change (R.s (R.parent i)+R.width i)%2 = 1
    unfold width
    split <;> omega

def initial : Row := ⟨1,1,fun _ => 1⟩
def layer : ℕ → Row
  | 0 => initial
  | n+1 => (layer n).next

theorem initial_ok : initial.Regular := by
  refine ⟨by simp [initial],by simp [initial],by simp [initial],by simp [initial,first],
    by simp [initial,first],by simp [initial],by simp [initial],by simp [initial],?_,?_⟩
  · intro x hx
    exact ⟨0,Nat.zero_lt_one,(show x%2 = 1 from hx)⟩
  · rintro i j k x y z ⟨hi,_⟩ _ ⟨hk,_⟩ _ _ _
    change i < 1 at hi
    change k < 1 at hk
    omega

theorem regular (m : ℕ) : (layer m).Regular := by
  induction m with
  | zero => exact initial_ok
  | succ m ih => exact step ih

theorem count (m : ℕ) : (layer m).b = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [layer,next,ih]

theorem inc (h : R.Regular) (hi : i < j) (hj : j < R.b) : R.s i < R.s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hlt := (h.gap j hj).1
    rcases Nat.eq_or_lt_of_le (show i ≤ j by omega) with rfl | ht
    · exact hlt
    · exact (ih ht (by omega)).trans hlt

theorem bounds (h : R.Regular) (hi : i < R.b) :
    R.first ≤ R.s i ∧ R.s i < 2*R.first := by
  constructor
  · by_cases he : i = 0
    · rw [he]; exact le_rfl
    · exact (inc h (by omega : 0 < i) hi).le
  · have := h.last
    by_cases he : i = R.b-1
    · rw [he]; omega
    · have := inc h (by omega : i < R.b-1) (by omega)
      omega

theorem single (h : R.Regular) (hi : R.cell i x) (hj : R.cell j x) : i = j := by
  rcases le_total i j with h'|h'
  · exact h.order hi hi hj rfl le_rfl h'
  · exact (h.order hj hj hi rfl le_rfl h').symm

/-- The odd arguments still eligible at the start of this row. -/
def alive (R : Row) (x : ℕ) := ∃ i, R.cell i x ∧ R.s i ≤ x
def seed (R : Row) (x : ℕ) := ∃ i, i < R.b ∧ R.s i = x

theorem seed_alive (hx : R.seed x) : R.alive x := by
  obtain ⟨i,hi,rfl⟩ := hx
  exact ⟨i,⟨hi,.refl _⟩,le_rfl⟩

theorem seed_bounds (h : R.Regular) (hx : R.seed x) :
    R.first ≤ x ∧ x < 2*R.first := by
  obtain ⟨i,hi,rfl⟩ := hx
  exact bounds h hi

theorem first_seed (h : R.Regular) : R.seed R.first :=
  ⟨0,h.pos.trans_le h.lo,rfl⟩

theorem width_lower (R : Row) (i : ℕ) : 2*R.p ≤ R.width i := by
  unfold width
  split <;> omega

theorem seed_parity (h : R.Regular) (hx : R.seed x) : x % 2 = 1 := by
  obtain ⟨i,hi,rfl⟩ := hx
  exact h.parity i hi

theorem alive_min (h : R.Regular) (hx : R.alive x) : R.first ≤ x := by
  obtain ⟨i,hi,hx⟩ := hx
  exact (bounds h hi.1).1.trans hx

/-- Refinement removes exactly the starts, retaining all later points. -/
theorem refine_iff (h : R.Regular) (hodd : x%2 = 1) :
    R.next.alive x ↔ R.alive x ∧ ¬ R.seed x := by
  constructor
  · rintro ⟨i,hi,hx⟩
    have hc := parent_cell h hi
    have hl : R.s (R.parent i) < x := by
      have := width_lower R i
      have := h.pos
      change R.s (R.parent i)+R.width i ≤ x at hx
      omega
    refine ⟨⟨_,hc,hl.le⟩,?_⟩
    rintro ⟨j,hj,hj'⟩
    have eq := single h hc (show R.cell j x from ⟨hj,by rw [hj']⟩)
    rw [eq,hj'] at hl
    omega
  · rintro ⟨⟨j,hj,hx⟩,hne⟩
    obtain ⟨k,hk⟩ := next_cover h hodd
    have hc := parent_cell h hk
    have he := single h hj hc
    have hl : R.s j < x := hx.lt_of_ne (fun e => hne ⟨j,hj.1,e⟩)
    have hgap := mod_gap hj.2.symm hl
    have := width_lower R j
    refine ⟨k,hk,?_⟩
    change R.s (R.parent k)+R.width k ≤ x
    rw [← he]
    unfold width
    split
    · omega
    · rename_i hbig
      have hm := hk.2
      rw [next_width h _ hk.1,ite_eq_right (by omega : ¬ k < R.cut)] at hm
      change x ≡ R.s (R.parent k)+R.width k [MOD 4*R.p] at hm
      rw [← he,show R.width k = 4*R.p by unfold width; split <;> omega,
        Nat.modEq_add_modulus_iff] at hm
      exact mod_gap hm.symm hl

theorem late (h : R.Regular) (ho : x%2 = 1) (hl : 2*R.first ≤ x+2*R.p) :
    R.alive x := by
  obtain ⟨i,hi⟩ := h.cover x ho
  refine ⟨i,hi,?_⟩
  by_contra! ht
  have := mod_gap hi.2 ht
  have := width_lower R i
  have := bounds h hi.1
  omega

theorem index_le (h : R.Regular) (hi : i < R.b) (hle : R.s i ≤ R.s j) : i ≤ j := by
  by_contra! hne
  exact (inc h hne hi).not_ge hle

/-- Two starts cannot form the last two places of a forbidden progression. -/
theorem clear (h : R.Regular) (hx : R.seed x) (hy : R.seed y)
    (e : x+z = y+y) (hlt : y < x) (hz : R.alive z) : False := by
  obtain ⟨i,hi,rfl⟩ := hx
  obtain ⟨j,hj,rfl⟩ := hy
  obtain ⟨k,hk,hz⟩ := hz
  have h₁ := index_le h hk.1 (show R.s k ≤ R.s j by omega)
  have h₂ := index_le h hj hlt.le
  have h₃ := h.order hk (show R.cell j (R.s j) from ⟨hj,.refl _⟩)
    (show R.cell i (R.s i) from ⟨hi,.refl _⟩) (by omega) h₁ h₂
  have : i = j := by omega
  rw [this] at hlt
  omega

/-- Close to an odd start, reflection puts a later point on a ray whose
start is earlier. Its period is too large to leave a hole this close. -/
theorem nearby (h : R.Regular) (hx : R.alive x) (hn : ¬R.seed x)
    (hy : R.seed y) (ho : z%2 = 1) (e : x+z = y+y)
    (hr : x < y+2*R.p) : R.alive z := by
  obtain ⟨i,hi,hx⟩ := hx
  obtain ⟨j,hj,rfl⟩ := hy
  obtain ⟨k,hk⟩ := h.cover z ho
  have hl : R.s i < x := hx.lt_of_ne (fun eq => hn ⟨i,hi.1,eq⟩)
  have hg := mod_gap hi.2.symm hl
  have hw := width_lower R i
  have hij : R.s i < R.s j := by omega
  have h₁ := index_le h hi.1 hij.le
  have hd : k < j := by
    by_contra! he
    have := h.order hi (show R.cell j (R.s j) from ⟨hj,.refl _⟩) hk e h₁ he
    have : i = j := by omega
    rw [this] at hij
    omega
  refine ⟨k,hk,?_⟩
  by_contra! ht
  have := mod_gap hk.2 ht
  have := width_lower R k
  have := inc h hd hj
  omega

def core (x : ℕ) : ℕ :=
  if h : 0 < x ∧ x%2 = 0 then core (x/2) else x
termination_by x
decreasing_by omega

theorem core_odd (ho : x%2 = 1) : core x = x := by
  rw [core]
  split <;> omega

theorem core_double (x : ℕ) : core (2*x) = core x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [core]
    split
    · rw [show 2*x/2 = x by omega]
    · omega

theorem core_facts (hx : 0 < x) : core x % 2 = 1 ∧ core x ≤ x ∧ ∃ r, x = 2^r*core x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases ho : x%2 = 1
    · rw [core_odd ho]
      exact ⟨ho,le_rfl,0,by simp⟩
    · obtain ⟨y,rfl⟩ : ∃ y, x = 2*y := ⟨x/2,by omega⟩
      obtain ⟨hy,hl,r,hr⟩ := ih y (by omega) (by omega)
      rw [core_double]
      exact ⟨hy,by omega,r+1,by rw [pow_succ',mul_assoc,← hr]⟩

theorem core_pow (r y : ℕ) : core (2^r*y) = core y := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ',mul_assoc,core_double,ih]

def active (R : Row) (x : ℕ) := 0 < x ∧ R.alive (core x)
def point (R : Row) (x : ℕ) := 0 < x ∧ R.seed (core x)

theorem point_double : R.point (2*x) ↔ R.point x := by
  rw [point,point,core_double]
  exact and_congr_left' (by omega)

theorem active_double : R.active (2*x) ↔ R.active x := by
  rw [active,active,core_double]
  exact and_congr_left' (by omega)

theorem point_active (h : R.point x) : R.active x := ⟨h.1,seed_alive h.2⟩

theorem active_lower (h : R.Regular) (ha : R.active x) : R.first ≤ x :=
  (alive_min h ha.2).trans (core_facts ha.1).2.1

theorem seed_point (h : R.Regular) (hs : R.seed x) : R.point x := by
  have ho := seed_parity h hs
  exact ⟨by omega,by rw [core_odd ho]; exact hs⟩

theorem next_active (h : R.Regular) : R.next.active x ↔ R.active x ∧ ¬R.point x := by
  by_cases hx : 0 < x
  · simp only [active,point,hx,true_and,refine_iff h (core_facts hx).1]
  · simp [active,point,hx]

/-- Find adjacent starts bracketing x below twice the first start. -/
theorem gap_below (h : R.Regular) (hl : R.first ≤ x) (hu : x < 2*R.first) :
    ∃ y, R.seed y ∧ y ≤ x ∧ x < y+2*R.p ∧ x+R.first < 2*y+R.p := by
  have h₁ : ∀ i, i < R.b → R.s i ≤ x →
      ∃ j, j < R.b ∧ R.s j ≤ x ∧ (j+1 < R.b → x < R.s (j+1)) := by
    intro i hi he
    have hu' : i ≤ R.b-1 := by omega
    induction hu' using Nat.decreasingInduction with
    | self => exact ⟨R.b-1,hi,he,by omega⟩
    | of_succ i hb ih =>
      by_cases ht : R.s (i+1) ≤ x
      · exact ih (by omega) ht
      · exact ⟨i,hi,he,by omega⟩
  obtain ⟨j,hj,hx,hnext⟩ := h₁ 0 (h.pos.trans_le h.lo) hl
  refine ⟨_,⟨j,hj,rfl⟩,hx,?_⟩
  have hp := h.pos
  have h0 := (bounds h hj).1
  by_cases hn : j+1 < R.b
  · have hg := h.gap j hn
    have hsteps := hnext hn
    by_cases hj0 : j = 0
    · subst j
      rw [h.lead hn] at hsteps
      unfold first at *
      omega
    · have hh : R.s 1 ≤ R.s j := by
        rcases Nat.eq_or_lt_of_le (show 1 ≤ j by omega) with ht | ht
        · rw [ht]
        · exact (inc h ht hj).le
      rw [h.lead (by omega)] at hh
      omega
  · have hl' := h.last
    rw [show R.b-1 = j by omega] at hl'
    omega

/-- Every x on or beyond the first start has a preceding point y.
For odd y use a local gap, and for even y a scaled lower estimate. -/
theorem bracket (h : R.Regular) (hl : R.first ≤ x) :
    ∃ y, R.point y ∧ y ≤ x ∧ x < 2*y ∧ x+R.first < 2*y+R.p ∧
      (y%2 = 1 → x < y+2*R.p) ∧ (y%2 = 0 → x+2*R.first < 2*y+2*R.p) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have hp := h.pos
    have hh := h.start
    by_cases hu : x < 2*R.first
    · obtain ⟨y,hy,he,hw,hb⟩ := gap_below h hl hu
      have := seed_bounds h hy
      have := seed_parity h hy
      exact ⟨y,seed_point h hy,he,by omega,hb,fun _ => hw,by omega⟩
    · obtain ⟨y,hy,he,hw,hb,_⟩ := ih (x/2) (by omega) (by omega)
      exact ⟨2*y,point_double.mpr hy,by omega,by omega,by omega,by omega,by omega⟩


/-- No selected point is forbidden by an earlier point on this level. -/
theorem safe (h : R.Regular) (hx : R.point x) (hy : R.point y)
    (hz : R.active z) (e : x+z = y+y) (lt : y < x) : False := by
  induction x using Nat.strong_induction_on generalizing y z with
  | _ x ih =>
    by_cases ho : x%2 = 1
    · have sx := hx.2
      rw [core_odd ho] at sx
      have := seed_bounds h sx
      have yo : y%2 = 1 := by
        by_contra h'
        have ey : y = 2*(y/2) := by omega
        rw [ey,point_double] at hy
        have := active_lower h (point_active hy)
        omega
      have sy := hy.2
      rw [core_odd yo] at sy
      have sz := hz.2
      rw [core_odd (show z%2 = 1 by omega)] at sz
      exact clear h sx sy e lt sz
    · obtain ⟨a,rfl⟩ : ∃ a, x = 2*a := ⟨x/2,by omega⟩
      obtain ⟨b,rfl⟩ : ∃ b, z = 2*b := ⟨z/2,by omega⟩
      rw [point_double] at hx
      rw [active_double] at hz
      by_cases yo : y%2 = 1
      · have sy := hy.2
        rw [core_odd yo] at sy
        have := seed_bounds h sy
        have := active_lower h (point_active hx)
        have := active_lower h hz
        omega
      · obtain ⟨c,rfl⟩ : ∃ c, y = 2*c := ⟨y/2,by omega⟩
        exact ih a (by omega) hx (point_double.mp hy) hz (by omega) (by omega)

/-- All the other eligible arguments are forbidden. The preceding point
supplies the middle term, and reflection gives the first term. -/
theorem blocked (h : R.Regular) (hx : R.active x) (hne : ¬ R.point x) :
    ∃ y z, R.point y ∧ R.active z ∧ x+z = y+y ∧ y < x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases ho : x%2 = 1
    · obtain ⟨y,hy,hle,hpos,_,ho',he'⟩ := bracket h (active_lower h hx)
      have hlt : y < x := hle.lt_of_ne (fun he => hne (he ▸ hy))
      let z := y+y-x
      have eq : x+z = y+y := by unfold z; omega
      have hz : z%2 = 1 := by omega
      refine ⟨y,z,hy,⟨by omega,?_⟩,eq,hlt⟩
      rw [core_odd hz]
      by_cases yo : y%2 = 1
      · have sy := hy.2
        rw [core_odd yo] at sy
        have ax := hx.2
        rw [core_odd ho] at ax
        exact nearby h ax (fun hs => hne (seed_point h hs)) sy hz eq (ho' yo)
      · have := he' (by omega)
        exact late h hz (by omega)
    · obtain ⟨a,rfl⟩ : ∃ a, x = 2*a := ⟨x/2,by omega⟩
      have := hx.1
      rw [active_double] at hx
      rw [point_double] at hne
      obtain ⟨y,z,hy,hz,e,lt⟩ := ih a (by omega) hx hne
      exact ⟨2*y,2*z,point_double.mpr hy,active_double.mpr hz,by omega,by omega⟩

end Row
open Row

theorem grows (m : ℕ) : m+1 ≤ (layer m).first := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [layer,next_first]
    have := (regular m).pos
    omega

theorem inhabited_layer {x : ℕ} (hx : 0 < x) : ∃ m, (layer m).point x := by
  by_contra! hn
  have hall : ∀ m, (layer m).active x := by
    intro m
    induction m with
    | zero =>
      obtain ⟨i,hi⟩ := (regular 0).cover _ (core_facts hx).1
      refine ⟨hx,i,hi,?_⟩
      change 1 ≤ core x
      have := (core_facts hx).1
      omega
    | succ m ih =>
      exact (next_active (regular m)).mpr ⟨ih,hn m⟩
  have := active_lower (regular x) (hall x)
  have := grows x
  omega

/-- The unique level whose starts include the odd part of x. -/
noncomputable def value (x : ℕ) : ℕ :=
  if h : 0 < x then Classical.choose (inhabited_layer h) else 0

theorem value_point {x : ℕ} (hx : 0 < x) : (layer (value x)).point x := by
  rw [value,dite_eq_left hx]
  exact Classical.choose_spec (inhabited_layer hx)

theorem active_down {x i j : ℕ} (h : i ≤ j) (hj : (layer j).active x) :
    (layer i).active x := by
  induction j, h using Nat.le_induction with
  | base => exact hj
  | succ k _ ih => exact ih ((next_active (regular k)).mp hj).1

theorem active_iff {x m : ℕ} (hx : 0 < x) : (layer m).active x ↔ m ≤ value x := by
  constructor
  · intro ha
    by_contra! ht
    have hu := active_down (Nat.succ_le_of_lt ht) ha
    exact ((next_active (regular (value x))).mp hu).2 (value_point hx)
  · intro h
    exact active_down h (point_active (value_point hx))

theorem point_iff {x m : ℕ} (hx : 0 < x) : (layer m).point x ↔ value x = m := by
  constructor
  · intro hp
    have hlo := (active_iff hx).mp (point_active hp)
    have hhi : ¬ m+1 ≤ value x := by
      intro ht
      have := (active_iff hx).mpr ht
      exact ((next_active (regular m)).mp this).2 hp
    omega
  · rintro rfl
    exact value_point hx

/-- Entries begin at 1. This is precisely the constraint in A306696. -/
def legal (a : ℕ → ℕ) : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → a (n+k) ≤ a n → a (n+2*k) ≠ a (n+k)

/-- At any position, no legal sequence agreeing on the preceding positive
indices can use a smaller entry. -/
def earliest (a : ℕ → ℕ) : Prop := legal a ∧
  ∀ (b : ℕ → ℕ), legal b → ∀ x, 0 < x → (∀ y, 0 < y → y < x → a y = b y) → a x ≤ b x

theorem legal_value : legal value := by
  intro n k hn hk hle he
  have hx := (point_iff (x:=n+2*k) (by omega)).mpr he
  have hy := value_point (x:=n+k) (by omega)
  have hz := (active_iff hn).mpr hle
  exact safe (regular _) hx hy hz (by omega) (by omega)

theorem A306696 : earliest value := by
  refine ⟨legal_value,?_⟩
  intro b hb x hx hprev
  by_contra! hl
  have ha := (active_iff hx).mpr hl.le
  have hn : ¬(layer (b x)).point x := fun hp => hl.ne ((point_iff hx).mp hp).symm
  obtain ⟨y,z,hy,hz,he,hlt⟩ := blocked (regular _) ha hn
  have hy' := (point_iff hy.1).mp hy
  have hz' := (active_iff hz.1).mp hz
  rw [hprev y hy.1 hlt] at hy'
  rw [hprev z hz.1 (by omega)] at hz'
  have ht := hb z (x-y) hz.1 (by omega)
  rw [show z+(x-y) = y by omega,show z+2*(x-y) = x by omega] at ht
  exact ht (by omega) hy'.symm

theorem unique {a : ℕ → ℕ} (ha : earliest a) (x : ℕ) (hx : 0 < x) : a x = value x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    exact le_antisymm
      (ha.2 value legal_value x hx (fun y hy hl => ih y hl hy))
      (A306696.2 a ha.1 x hx (fun y hy hl => (ih y hl hy).symm))

theorem double (n : ℕ) : value (2*n) = value n := by
  by_cases hn : 0 < n
  · exact (point_iff (by omega : 0 < 2*n)).mp (point_double.mpr (value_point hn))
  · rw [show n = 0 by omega,mul_zero]

theorem odd_classes {n m : ℕ} (hn : 0 < n) :
    value n = m ↔ ∃ i, i ≤ m ∧ ∃ r, n = 2^r * (layer m).s i := by
  rw [← point_iff hn]
  constructor
  · rintro ⟨_,i,hi,he⟩
    obtain ⟨r,hr⟩ := (core_facts hn).2.2
    rw [count] at hi
    exact ⟨i,by omega,r,by rw [he]; exact hr⟩
  · rintro ⟨i,hi,r,he⟩
    have hlt : i < (layer m).b := by rw [count]; omega
    exact ⟨hn,i,hlt,by rw [he,core_pow,core_odd ((regular m).parity i hlt)]⟩

theorem zeros {n : ℕ} (hn : 0 < n) : value n = 0 ↔ ∃ r : ℕ, n = 2^r := by
  rw [odd_classes hn]
  constructor
  · rintro ⟨i,_,r,hr⟩
    change n = 2^r*1 at hr
    exact ⟨r,by simpa only [mul_one] using hr⟩
  · rintro ⟨r,hr⟩
    exact ⟨0,le_rfl,r,by change n = 2^r*1; rw [mul_one,hr]⟩

theorem ones {n : ℕ} (hn : 0 < n) :
    value n = 1 ↔ ∃ r : ℕ, n = 2^r*3 ∨ n = 2^r*5 := by
  rw [odd_classes hn]
  constructor
  · rintro ⟨i,hi,r,hr⟩
    refine ⟨r,?_⟩
    by_cases h0 : i = 0
    · subst i; exact Or.inl hr
    · rw [show i = 1 by omega] at hr
      exact Or.inr hr
  · rintro ⟨r,hr|hr⟩
    · exact ⟨0,Nat.zero_le _,r,hr⟩
    · exact ⟨1,le_rfl,r,hr⟩

/-- A164095 listed from offset zero here, with the given first two entries. -/
def tailOne : ℕ → ℕ
  | 0 => 5
  | 1 => 6
  | i+2 => 2*tailOne i

theorem tail_pair (r : ℕ) : tailOne (2*r) = 2^r*5 ∧ tailOne (2*r+1) = 2^r*6 := by
  induction r with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+2 by omega,show 2*r+2+1 = 2*r+1+2 by omega]
    rw [tailOne,tailOne,ih.1,ih.2,pow_succ']
    constructor <;> ring

theorem ones_entry {n : ℕ} (hn : 0 < n) :
    value n = 1 ↔ n = 3 ∨ ∃ i, tailOne i = n := by
  rw [ones hn]
  constructor
  · rintro ⟨r,h|h⟩
    · cases r with
      | zero => exact .inl (by simpa using h)
      | succ r => exact .inr ⟨2*r+1,by rw [(tail_pair r).2,h,pow_succ]; ring⟩
    · exact .inr ⟨2*r,by rw [(tail_pair r).1,h]⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨0,.inl rfl⟩
    · rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with he|he
      · exact ⟨i/2,.inr ((congrArg tailOne he).trans (tail_pair _).1)⟩
      · refine ⟨i/2+1,.inl ?_⟩
        exact ((congrArg tailOne he).trans (tail_pair _).2).trans (by rw [pow_succ]; ring)

theorem dyadic (m : ℕ) : ∃ j : ℕ, (layer m).p = 2^j := by
  induction m with
  | zero => exact ⟨0,rfl⟩
  | succ m ih =>
    obtain ⟨j,hj⟩ := ih
    simp only [layer,Row.next]
    split
    · exact ⟨j+1,by rw [pow_succ',hj]⟩
    · exact ⟨j,hj⟩

theorem increment (m : ℕ) : 2^(Nat.clog 2 (m+2)) = 2*(layer m).p := by
  have hl := (regular m).lo
  have hu := (regular m).hi
  rw [count] at hl hu
  obtain ⟨j,hj⟩ := dyadic m
  have h₁ : j < Nat.clog 2 (m+2) :=
    (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mpr (by omega)
  have h₂ : Nat.clog 2 (m+2) ≤ j+1 :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (by rw [pow_succ']; omega)
  rw [show Nat.clog 2 (m+2) = j+1 by omega,pow_succ',hj]

/-- A181497 via its published sum of upper powers of two. -/
def staircase (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, 2 ^ Nat.clog 2 (i+1)

theorem start_formula (m : ℕ) : (layer m).first = staircase (m+1) := by
  induction m with
  | zero => simp [layer,initial,first,staircase,Nat.clog_one_right]
  | succ m ih =>
    rw [layer,next_first,ih]
    unfold staircase
    conv_rhs => rw [Finset.sum_range_succ]
    rw [increment m]

/-- The value m appears first at A181497(m+1), with the shift dictated by
the zero-based indexing of that sequence and positive input positions here. -/
theorem first_occurrence (m : ℕ) :
    IsLeast {n : ℕ | 0 < n ∧ value n = m} (staircase (m+1)) := by
  rw [← start_formula]
  have hp := seed_point (regular m) (first_seed (regular m))
  refine ⟨⟨hp.1,(point_iff hp.1).mp hp⟩,?_⟩
  rintro x ⟨hx,he⟩
  exact active_lower (regular m) (point_active ((point_iff hx).mpr he))

theorem unshifted_false (m : ℕ) :
    ¬ IsLeast {n : ℕ | 0 < n ∧ value n = m} (staircase m) := by
  intro h
  have eq := h.unique (first_occurrence m)
  unfold staircase at eq
  rw [Finset.sum_range_succ] at eq
  have : 0 < 2 ^ Nat.clog 2 (m+1) := by positivity
  omega

/-- Exactly m+1 odd positions carry the value m. -/
def oddPositions (m : ℕ) := {x : ℕ | x%2 = 1 ∧ value x = m}

theorem odd_iff_seed (m x : ℕ) : x ∈ oddPositions m ↔ (layer m).seed x := by
  constructor
  · rintro ⟨ho,he⟩
    have hp := (point_iff (x:=x) (by omega)).mpr he
    have := hp.2
    rwa [core_odd ho] at this
  · intro hx
    have hp := seed_point (regular m) hx
    exact ⟨seed_parity (regular m) hx,(point_iff hp.1).mp hp⟩

theorem odd_bijection (m : ℕ) :
    Set.BijOn (layer m).s (Set.Iio (m+1)) (oddPositions m) := by
  rw [← count m]
  refine ⟨fun i hi => (odd_iff_seed _ _).mpr ⟨i,hi,rfl⟩,?_,?_⟩
  · intro i hi j hj he
    exact le_antisymm (index_le (regular m) hi he.le) (index_le (regular m) hj he.ge)
  · intro x hx
    obtain ⟨i,hi,he⟩ := (odd_iff_seed _ _).mp hx
    exact ⟨i,hi,he⟩

theorem last_odd (m : ℕ) :
    IsGreatest (oddPositions m) (2*staircase (m+1)-1) := by
  rw [← start_formula]
  have hr := regular m
  have hl := hr.last
  have hb := hr.lo
  have hp := hr.pos
  refine ⟨(odd_iff_seed _ _).mpr ⟨(layer m).b-1,by omega,by omega⟩,?_⟩
  intro x hx
  have := seed_bounds hr ((odd_iff_seed _ _).mp hx)
  omega

#print axioms Row.next_order
#print axioms Row.step
#print axioms Row.refine_iff
#print axioms Row.bracket
#print axioms Row.safe
#print axioms Row.blocked
#print axioms A306696
#print axioms unique
#print axioms odd_classes
#print axioms zeros
#print axioms ones_entry
#print axioms double
#print axioms start_formula
#print axioms first_occurrence
#print axioms unshifted_false
#print axioms odd_bijection
#print axioms last_odd

end GreedyReflections
end
