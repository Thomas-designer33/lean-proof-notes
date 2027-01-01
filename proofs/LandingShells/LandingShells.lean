/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A361070. Count all integer starting states for the discrete landing
  problem, allowing any integer acceleration from -a through b.
  Each strip at fixed velocity is an unbroken interval of altitudes.
  Summing the endpoints makes consecutive ball sizes telescope.
-/
module
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace LandingShells
open Finset

/-- A move changes velocity first, then altitude by the new velocity.
The target at time zero is exactly zero velocity and zero altitude. -/
def Lands (a b : ℕ) : ℕ → ℤ → ℤ → Prop
  | 0, v, h => v = 0 ∧ h = 0
  | n+1, v, h => ∃ r : ℤ, -(a : ℤ) ≤ r ∧ r ≤ (b : ℤ) ∧
      Lands a b n (v+r) (h+(v+r))

/-- The offset for the altitude. -/
def shift (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => shift a n + a*n

/-- Nonnegative coordinates. x counts the total acceleration after
translation by a. The first move adds no weight to the moment z.
Prepending a move increases the moment by the old total t. -/
def Feasible (m : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, x, z => x = 0 ∧ z = 0
  | n+1, x, z => ∃ t y, t ≤ x ∧ x ≤ t+m ∧ z = y+t ∧ Feasible m n t y

theorem translate (a b n : ℕ) (v h : ℤ) :
    Lands a b n v h ↔ ∃ x z : ℕ, Feasible (a+b) n x z ∧
      v = (↑(a*n) : ℤ)-x ∧ h = (z : ℤ)-↑(shift a n) := by
  induction n generalizing v h with
  | zero =>
    simp [Lands,Feasible,shift]
  | succ n ih =>
    rw [Lands,shift,Nat.mul_succ]
    constructor
    · rintro ⟨r,hr,hb,hl⟩
      obtain ⟨t,y,ht,he,hf⟩ := (ih _ _).mp hl
      refine ⟨t+(r+a).toNat,y+t,?_,by omega,by omega⟩
      rw [Feasible]
      exact ⟨t,y,by omega,by omega,rfl,ht⟩
    · rintro ⟨x,z,hx,he,hf⟩
      rw [Feasible] at hx
      obtain ⟨t,y,ht,hs,hz,hprev⟩ := hx
      refine ⟨(x : ℤ)-t-a,by omega,by omega,(ih _ _).mpr ?_⟩
      exact ⟨t,y,hprev,by omega,by omega⟩

/-- Endpoints of the vertical strip at total x. -/
def low (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => low m n (x-m) + (x-m)

def high (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => high m n x + min x (m*n)

variable {m n x z : ℕ}

theorem low_mono (m n : ℕ) : Monotone (low m n) := by
  induction n with
  | zero => exact fun i j _ => le_rfl
  | succ n ih =>
    intro i j hij
    rw [low,low]
    exact Nat.add_le_add (ih (by omega)) (by omega)

theorem high_mono (m n : ℕ) : Monotone (high m n) := by
  induction n with
  | zero => exact fun i j _ => le_rfl
  | succ n ih =>
    intro i j hij
    rw [high,high]
    exact Nat.add_le_add (ih hij) (by omega)

private theorem cap (m n x : ℕ) : high m n (min x (m*n)) = high m n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hx : min (min x (m*(n+1))) (m*n) = min x (m*n) := by
      rw [Nat.mul_succ]; omega
    rw [high,high,← ih (min x (m*(n+1))),hx,ih]

private theorem ends (m n : ℕ) :
    low m n 0 = 0 ∧ high m n (m*n) = shift m n := by
  induction n with
  | zero => simp [low,high,shift]
  | succ n ih =>
    have hx : min (m*(n+1)) (m*n) = m*n := by rw [Nat.mul_succ]; omega
    rw [low,high,shift,← cap m n (m*(n+1)),hx,ih.2]
    simp [ih.1]

theorem nonempty (m n : ℕ) {x : ℕ} (hx : x ≤ m*n) : low m n x ≤ high m n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Nat.mul_succ] at hx
    rw [low,high]
    exact Nat.add_le_add ((ih (by omega : x-m ≤ m*n)).trans
      (high_mono m n (by omega))) (by omega)

/-- Adjacent translated strips leave no uncovered integer. -/
private theorem overlap (hm : 0 < m) (hx : x < m*n) :
    low m n (x+1) ≤ high m n x := by
  cases n with
  | zero => rw [mul_zero] at hx; omega
  | succ n =>
    rw [Nat.mul_succ] at hx
    rw [low,high]
    exact Nat.add_le_add ((nonempty m n (by omega : x+1-m ≤ m*n)).trans
      (high_mono m n (by omega))) (by omega)


/-- A union of adjacent integer intervals, by the first upper endpoint
which reaches the target. The lower endpoints may meet with a unit gap. -/
private theorem bridge (f g : ℕ → ℕ) {l r z : ℕ}
    (hl : l ≤ r) (hx : f l ≤ z) (hy : z ≤ g r)
    (h : ∀ i < r, f (i+1) ≤ g i+1) :
    ∃ t, l ≤ t ∧ t ≤ r ∧ f t ≤ z ∧ z ≤ g t := by
  have hex : ∃ t, l ≤ t ∧ z ≤ g t := ⟨r,hl,hy⟩
  let t := Nat.find hex
  have ht : l ≤ t ∧ z ≤ g t := Nat.find_spec hex
  have hr : t ≤ r := Nat.find_min' hex ⟨hl,hy⟩
  refine ⟨t,ht.1,hr,?_,ht.2⟩
  rcases ht.1.eq_or_lt with he|he
  · rw [← he]; exact hx
  have hu : g (t-1) < z := by
    by_contra! hz
    exact Nat.find_min hex (show t-1 < t by omega) ⟨by omega,hz⟩
  have hs := h (t-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hs
  omega

theorem strips (hm : 0 < m) (n x z : ℕ) :
    Feasible m n x z ↔ x ≤ m*n ∧ low m n x ≤ z ∧ z ≤ high m n x := by
  induction n generalizing x z with
  | zero => simp [Feasible,low,high]
  | succ n ih =>
    rw [Feasible,low,high,Nat.mul_succ]
    constructor
    · rintro ⟨t,y,ht,hu,rfl,hf⟩
      obtain ⟨hc,hl,hr⟩ := (ih t y).mp hf
      have hv := low_mono m n (by omega : x-m ≤ t)
      have hw := high_mono m n ht
      omega
    · rintro ⟨hc,hl,hr⟩
      let f := fun t => low m n t+t
      let g := fun t => high m n t+t
      have hleft : f (x-m) ≤ z := hl
      have hright : z ≤ g (min x (m*n)) := by
        unfold g
        rw [cap]
        exact hr
      have adj (i : ℕ) (hi : i < min x (m*n)) : f (i+1) ≤ g i+1 := by
        have := overlap hm (show i < m*n by omega)
        unfold f g
        omega
      obtain ⟨t,hs,ht,hlo,hhi⟩ := bridge f g (by omega) hleft hright adj
      unfold f at hlo
      unfold g at hhi
      exact ⟨t,z-t,by omega,by omega,by omega,(ih _ _).mpr ⟨by omega,by omega,by omega⟩⟩

/-- The finite set of normalized points, defined directly from endpoints. -/
def region (m n : ℕ) :=
  (range (m*n+1)).biUnion fun x => ({x} : Finset ℕ) ×ˢ Icc (low m n x) (high m n x)

theorem mem_region (hm : 0 < m) (n x z : ℕ) :
    (x,z) ∈ region m n ↔ Feasible m n x z := by
  rw [strips hm]
  simp [region]

def decode (a n : ℕ) (p : ℕ × ℕ) : ℤ × ℤ :=
  ((↑(a*n) : ℤ) - p.1,(p.2 : ℤ) - ↑(shift a n))

def ball (a b n : ℕ) := (region (a+b) n).image (decode a n)

theorem mem_ball {a b : ℕ} (hm : 0 < a+b) (n : ℕ) (v h : ℤ) :
    (v,h) ∈ ball a b n ↔ Lands a b n v h := by
  rw [ball,mem_image,translate]
  constructor
  · rintro ⟨⟨x,z⟩,he,hp⟩
    have hv := congrArg Prod.fst hp
    have hh := congrArg Prod.snd hp
    exact ⟨x,z,(mem_region hm _ _ _).mp he,hv.symm,hh.symm⟩
  · rintro ⟨x,z,hz,rfl,rfl⟩
    exact ⟨(x,z),(mem_region hm _ _ _).mpr hz,rfl⟩

theorem ball_card (a b n : ℕ) : (ball a b n).card = (region (a+b) n).card := by
  apply card_image_of_injective
  rintro ⟨x,z⟩ ⟨y,w⟩ he
  simp [decode] at he
  simp [he]

/-- Keep the equation subtraction-free for summation over columns. -/
theorem area (m n : ℕ) :
    (region m n).card + ∑ x ∈ range (m*n+1), low m n x =
      (∑ x ∈ range (m*n+1), high m n x) + (m*n+1) := by
  unfold region
  rw [card_biUnion]
  · rw [← sum_add_distrib]
    have h : (m*n+1) = ∑ _x ∈ range (m*n+1), (1 : ℕ) := by simp
    conv_rhs => rhs; rw [h]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [card_product,card_singleton,one_mul,Nat.card_Icc]
    have := nonempty m n (Nat.le_of_lt_succ (mem_range.mp hi))
    omega
  · intro x _ y _ hxy
    apply disjoint_left.mpr
    intro p hp hq
    exact hxy ((mem_singleton.mp (mem_product.mp hp).1).symm.trans
      (mem_singleton.mp (mem_product.mp hq).1))

private theorem totalLow (m n : ℕ) :
    (∑ x ∈ range (m*(n+1)+1), low m (n+1) x) =
      (∑ x ∈ range (m*n+1), low m n x) + ∑ x ∈ range (m*n+1), x := by
  rw [show m*(n+1)+1 = m+(m*n+1) by ring,sum_range_add]
  have hz : (∑ x ∈ range m, low m (n+1) x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have h := mem_range.mp hx
    rw [low,Nat.sub_eq_zero_of_le h.le,(ends m n).1,zero_add]
  rw [hz,zero_add,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [low,Nat.add_sub_cancel_left]

private theorem totalHigh (m n : ℕ) :
    (∑ x ∈ range (m*(n+1)+1), high m (n+1) x) =
      (∑ x ∈ range (m*n+1), high m n x) +
      (∑ x ∈ range (m*n+1), x) + m * shift m (n+1) := by
  rw [show m*(n+1)+1 = m*n+1+m by ring,sum_range_add,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [high,min_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
  · have hg (i : ℕ) : high m (n+1) (m*n+1+i) = shift m (n+1) := by
      have hl : min (m*n+1+i) (m*n) = m*n := by omega
      rw [high,← cap m n (m*n+1+i),hl,(ends m n).2,shift]
    simp [hg]

theorem growth (m n : ℕ) :
    (region m (n+1)).card = (region m n).card + m * shift m (n+1) + m := by
  have h := area m (n+1)
  rw [totalLow,totalHigh,Nat.mul_succ m n] at h
  have := area m n
  omega

theorem wait {a b : ℕ} {v h : ℤ} (hl : Lands a b n v h) : Lands a b (n+1) v h := by
  induction n generalizing v h with
  | zero =>
    rw [Lands] at hl
    obtain ⟨rfl,rfl⟩ := hl
    rw [Lands]
    exact ⟨0,by omega,by omega,by simp [Lands]⟩
  | succ n ih =>
    rw [Lands] at hl
    obtain ⟨r,hr,hu,hl⟩ := hl
    rw [Lands]
    exact ⟨r,hr,hu,ih hl⟩

theorem nested {a b i j : ℕ} {v h : ℤ} (hij : i ≤ j) (hl : Lands a b i v h) :
    Lands a b j v h := by
  induction j, hij using Nat.le_induction with
  | base => exact hl
  | succ j _ ih => exact wait ih

/-- Exact distance, stated without a minimization convention. -/
def Exact (a b n : ℕ) (v h : ℤ) :=
  Lands a b n v h ∧ ∀ k < n, ¬ Lands a b k v h

def shell (a b n : ℕ) := ball a b (n+1) \ ball a b n

theorem mem_shell {a b : ℕ} (hm : 0 < a+b) (n : ℕ) (v h : ℤ) :
    (v,h) ∈ shell a b n ↔ Exact a b (n+1) v h := by
  rw [shell,mem_sdiff,mem_ball hm,mem_ball hm,Exact]
  exact ⟨fun ⟨hs,hn⟩ => ⟨hs,fun _ hk hl => hn (nested (Nat.le_of_lt_succ hk) hl)⟩,
    fun ⟨hs,ht⟩ => ⟨hs,ht n (by omega)⟩⟩

theorem shift_twice (m n : ℕ) : 2*shift m (n+1) = m*n*(n+1) := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    rw [shift,Nat.mul_add,ih]
    ring

/-- The incremental count depends only on the length of the acceleration interval. -/
theorem shell_card {a b : ℕ} (hm : 0 < a+b) (n : ℕ) :
    2*(shell a b n).card = (a+b)^2*n*(n+1)+2*(a+b) := by
  have hs : ball a b n ⊆ ball a b (n+1) := by
    rintro ⟨v,h⟩ hp
    exact (mem_ball hm _ _ _).mpr (wait ((mem_ball hm _ _ _).mp hp))
  rw [shell,card_sdiff_of_subset hs,ball_card,ball_card,growth,
    add_assoc,Nat.add_sub_cancel_left]
  have h := shift_twice (a+b) n
  calc
    _ = (a+b)*(2*shift (a+b) (n+1))+2*(a+b) := by ring
    _ = _ := by rw [h]; ring

/-- Number of starting states in the entire integer plane at distance n+1. -/
theorem sigrist (n : ℕ) : (shell 1 1 n).card = 2*(n*(n+1)+1) := by
  have h := shell_card (by omega : 0 < 1+1) n
  nlinarith

/-- Quarter-squares, A002620. -/
def quarter (n : ℕ) := n^2 / 4

theorem step_two (n : ℕ) : quarter (n+2) = quarter n + n+1 := by
  unfold quarter
  rw [show (n+2)^2 = n^2+4*(n+1) by ring]
  omega

theorem quarter_mono : Monotone quarter := by
  intro i j h
  exact Nat.div_le_div_right (Nat.pow_le_pow_left h 2)

private theorem diagonal (n x : ℕ) :
    high 2 (n+1) (x+2) = high 2 n x + 2*n := by
  induction n with
  | zero => simp [high]
  | succ n ih =>
    rw [high,ih,high]
    omega

theorem high_center (n : ℕ) : high 2 n n = shift 1 n + quarter n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [high,shift,quarter]
  | one => norm_num [high,shift,quarter]
  | more n ih _ =>
    rw [diagonal,high,ih,step_two,shift,shift]
    omega

theorem low_center (n : ℕ) : low 2 n n ≤ shift 1 n := by
  induction n with
  | zero => simp [low,shift]
  | succ n ih =>
    have := low_mono 2 n (by omega : n+1-2 ≤ n)
    rw [low,shift]
    omega

theorem edge (v t : ℕ) :
    high 2 (v+t) t + shift 1 v = shift 1 (v+t) + quarter t := by
  induction v with
  | zero => simp [high_center,shift]
  | succ v ih =>
    rw [Nat.succ_add,high,shift,shift]
    omega

/-- The time test for nonnegative velocity and altitude.
The triangular correction is the distance traveled while braking. -/
theorem quadrant (n v h : ℕ) :
    Lands 1 1 n v h ↔ ∃ t, n = v+t ∧ h + shift 1 v ≤ quarter t := by
  rw [translate]
  constructor
  · rintro ⟨x,z,hz,he,hf⟩
    have htop := ((strips (by omega : 0 < 1+1) _ _ _).mp hz).2.2
    have hn : n = v+x := by omega
    refine ⟨x,hn,?_⟩
    have h := edge v x
    rw [← hn] at h
    change z ≤ high 2 n x at htop
    omega
  · rintro ⟨t,rfl,ht⟩
    have hp := (low_mono 2 (v+t) (show t ≤ v+t by omega)).trans (low_center _)
    have he := edge v t
    refine ⟨t,h+shift 1 (v+t),?_,by omega,by omega⟩
    apply (strips (by omega : 0 < 1+1) _ _ _).mpr
    change t ≤ 2*(v+t) ∧ low 2 (v+t) t ≤ _ ∧ _ ≤ high 2 (v+t) t
    omega

theorem quarter_strict (n : ℕ) : quarter (n+1) < quarter (n+2) := by
  induction n with
  | zero => norm_num [quarter]
  | succ n ih =>
    rw [show n.succ+1 = n+2 by omega,step_two n,step_two (n+1)]
    have h := quarter_mono (show n ≤ n+1 by omega)
    omega

theorem altitude {n v h : ℕ} (hl : Lands 1 1 n v h) : h ≤ quarter n := by
  obtain ⟨t,rfl,ht⟩ := (quadrant _ _ _).mp hl
  exact (show h ≤ quarter t by omega).trans (quarter_mono (by omega))

/-- Sharp largest column of the quadrant table containing n+1. -/
theorem largest (n : ℕ) :
    (∀ v h : ℕ, Exact 1 1 (n+1) v h → h ≤ quarter (n+1)) ∧
    ∃ v : ℕ, Exact 1 1 (n+1) v (quarter (n+1)) := by
  refine ⟨fun _ _ hl => altitude hl.1,?_⟩
  cases n with
  | zero =>
    refine ⟨1,(quadrant 1 1 _).mpr ⟨0,rfl,by norm_num [shift,quarter]⟩,?_⟩
    intro k hk hl
    rw [show k = 0 by omega,Lands] at hl
    omega
  | succ n =>
    refine ⟨0,(quadrant _ 0 _).mpr ⟨n+2,by omega,by simp [shift]⟩,?_⟩
    intro k hk hl
    have hmax := altitude (nested (Nat.le_of_lt_succ hk) hl)
    exact (quarter_strict n).not_ge hmax

#print axioms translate
#print axioms strips
#print axioms mem_shell
#print axioms growth
#print axioms shell_card
#print axioms sigrist
#print axioms quadrant
#print axioms largest

/-- Closed count for all starting states that can land in at most n steps. -/
theorem ball_size (a b n : ℕ) :
    6*(ball a b n).card + (a+b)^2*n = (a+b)^2*n^3 + 6*(a+b)*n + 6 := by
  rw [ball_card]
  induction n with
  | zero =>
    have h := area (a+b) 0
    simp [low,high] at h
    simp [h]
  | succ n ih =>
    rw [growth]
    have hs := shift_twice (a+b) n
    have he : 6*((a+b)*shift (a+b) (n+1)) = 3*(a+b)*((a+b)*n*(n+1)) := by
      rw [← hs]
      ring
    nlinarith

#print axioms ball_size

end LandingShells
end
