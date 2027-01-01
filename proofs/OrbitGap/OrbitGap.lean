/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A gap criterion for merger in Manto and McMahon's recurrence A400113.
  Every seed either meets the orbit of 1 or drops below 3n/16
  arbitrarily late. An explicit logarithmic window suffices for a dip
  or a meeting. No finite set of seeds is tested.
-/
module
public import Mathlib.Data.Nat.Basic

@[expose] public section
namespace OrbitGap

def next (n a : ℕ) := if a % 2 = 1 then a+n else ((a-n)+(n-a))/2

/-- Index zero in the auxiliary sequence stores the seed. -/
def terms (s : ℕ) : ℕ → ℕ
  | 0 => s
  | i+1 => next (i+2) (terms s i)

/-- The original indexing starts at one. -/
def x (s n : ℕ) := terms s (n-1)

def Merges (s : ℕ) : Prop := ∃ b, ∀ n ≥ b, x s n = x 1 n

def Above (s : ℕ) : Prop := ∃ b, ∀ n ≥ b, 3*n ≤ 16*x s n

variable {s m j n b a : ℕ}

theorem initial (s : ℕ) : x s 1 = s := rfl

theorem step (s : ℕ) (hn : 0 < n) : x s (n+1) = next (n+1) (x s n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

theorem odd_step (hn : 0 < n) (ha : x s n % 2 = 1) :
    x s (n+1) = x s n + (n+1) := by rw [step s hn, next, ite_eq_left ha]

theorem even_step (hn : 0 < n) (ha : x s n % 2 = 0) :
    x s (n+1) = (x s n - (n+1) + ((n+1) - x s n))/2 := by
  rw [step s hn, next, ite_eq_right (by omega)]

theorem join (hn : 0 < n) (h : x s n = x 1 n) : Merges s := by
  refine ⟨n, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih => rw [step s (by omega : 0 < k), step 1 (by omega : 0 < k), ih]

/-- From an odd value at an even index, two updates simply drop the low bit. -/
theorem halve (hm : 0 < m) (h : x s (2*m) % 2 = 1) :
    2*x s (2*(m+1)) + 1 = x s (2*m) := by
  have h1 := odd_step (by omega : 0 < 2*m) h
  have h2 := even_step (s := s) (by omega : 0 < 2*m+1) (by omega)
  rw [show 2*(m+1) = 2*m+1+1 by omega, h2]
  omega

/-- An odd entry at an odd index forces two additions, then a halving. -/
theorem after_odd (hm : 0 < m) (h : x s (2*m+1) % 2 = 1) :
    2*x s (2*(m+2)) = x s (2*m+1) + 2*m + 1 := by
  have h1 := odd_step (by omega : 0 < 2*m+1) h
  rw [show 2*m+1+1 = 2*(m+1) by omega] at h1
  have h2 := halve (s := s) (by omega : 0 < m+1) (by omega)
  rw [show 2*(m+2) = 2*(m+1+1) by omega]
  omega

/-- Every orbit visits an even value no larger than its even index,
starting as far out as desired. -/
theorem entrance (s : ℕ) (hm : 0 < m) :
    ∃ k ≥ m, ∃ j ≤ k, x s (2*k) = 2*j := by
  generalize he : x s (2*m) = a
  induction a using Nat.strong_induction_on generalizing m with
  | ind a ih =>
    by_cases ha : a % 2 = 1
    · have hh := halve (s := s) hm (by omega)
      obtain ⟨k,hk,hj⟩ := ih _ (show x s (2*(m+1)) < a by omega) (by omega : 0 < m+1) rfl
      exact ⟨k, by omega, hj⟩
    by_cases hl : a ≤ 2*m
    · exact ⟨m, le_rfl, a/2, by omega, by omega⟩
    have h1 := even_step (s := s) (by omega : 0 < 2*m) (by omega)
    by_cases ho : x s (2*m+1) % 2 = 1
    · have hh := after_odd hm ho
      obtain ⟨k,hk,hj⟩ := ih _ (show x s (2*(m+2)) < a by omega) (by omega : 0 < m+2) rfl
      exact ⟨k, by omega, hj⟩
    · have h2 := even_step (s := s) (by omega : 0 < 2*m+1) (by omega)
      rw [show 2*m+1+1 = 2*(m+1) by omega] at h2
      obtain ⟨k,hk,hj⟩ := ih _ (show x s (2*(m+1)) < a by omega) (by omega : 0 < m+1) rfl
      exact ⟨k, by omega, hj⟩


/-- At an even checkpoint x(2m)=2j≤2m, the next odd-indexed term is m−j. -/
theorem complement (hm : 0 < m) (hj : j ≤ m) (he : x s (2*m) = 2*j) :
    x s (2*m+1)+j = m := by
  rw [even_step (by omega) (by omega)]
  omega

theorem pair_step (hm : 0 < m) (hj : j ≤ m) (he : x s (2*m) = 2*j) :
    2*x s (2*(m+1)) = m+j+2 ∨ 2*x s (2*(m+2)) + j = 3*m+1 := by
  have hc := complement hm hj he
  by_cases ho : x s (2*m+1) % 2 = 1
  · have := after_odd hm ho
    right
    omega
  · have h := even_step (s := s) (by omega : 0 < 2*m+1) (by omega)
    rw [show 2*m+1+1 = 2*(m+1) by omega] at h
    left
    omega

/-- The finite interval on which the ratio is at least 3/16. -/
def Band (s b z : ℕ) := ∀ n ≥ b, n ≤ z → 3*n ≤ 16*x s n

variable {z p : ℕ}

/-- A small odd value at an even index would halve and violate the floor. -/
theorem low_even (floor : Band s b z) (hm : 48 ≤ m) (hb : b ≤ 2*m)
    (hz : 2*m+2 ≤ z) (hu : 4*x s (2*m) ≤ 3*m+6) : x s (2*m) % 2 = 0 := by
  by_contra h
  have hh := halve (s := s) (by omega : 0 < m) (by omega)
  have := floor (2*(m+1)) (by omega) (by omega)
  omega

def inner (s m : ℕ) := ∃ j, 2*j+8 ≤ m ∧ x s (2*m) = 2*j

theorem low_inner (floor : Band s b z) (hm : 48 ≤ m) (hb : b ≤ 2*m)
    (hz : 2*m+2 ≤ z) (hu : 4*x s (2*m) ≤ 3*m+6) : inner s m := by
  have := low_even floor hm hb hz hu
  exact ⟨x s (2*m)/2, by omega, by omega⟩

/-- The only transition able to stay outside has a nonzero contracting
integer coordinate. -/
def outerError (m j : ℕ) := ((25 : ℤ)*j - 15*m + 19).natAbs

theorem outer_contract {k : ℕ} (h : 4*k+j = 3*m+1) :
    4*outerError (m+2) k = outerError m j := by
  unfold outerError
  omega

theorem enter_inner (floor : Band s b z) (hm : 48 ≤ m) (hb : b ≤ 2*m)
    (hj : j ≤ m) (he : x s (2*m) = 2*j) (hw : outerError m j < 2^p)
    (hz : 2*m+4*p+8 ≤ z) : ∃ k ≥ m, k ≤ m+2*p+3 ∧ inner s k := by
  induction p generalizing m j with
  | zero =>
    rw [Nat.pow_zero] at hw
    unfold outerError at hw
    omega
  | succ p ih =>
    rw [Nat.pow_succ] at hw
    rcases pair_step (by omega) hj he with h | h
    · have hc := complement (by omega) hj he
      have hf := floor (2*m+1) (by omega) (by omega)
      by_cases hp : x s (2*(m+1)) % 2 = 1
      · have hh := halve (by omega) hp
        rw [show m+1+1 = m+2 by omega] at hh
        exact ⟨m+2, by omega, by omega, low_inner floor (by omega) (by omega) (by omega) (by omega)⟩
      · exact ⟨m+1, by omega, by omega, x s (2*(m+1))/2, by omega, by omega⟩
    · by_cases hp : x s (2*(m+2)) % 2 = 1
      · have hh := halve (by omega) hp
        rw [show m+2+1 = m+3 by omega] at hh
        exact ⟨m+3, by omega, by omega, low_inner floor (by omega) (by omega) (by omega) (by omega)⟩
      · let k := x s (2*(m+2))/2
        have hk : x s (2*(m+2)) = 2*k := by dsimp [k]; omega
        have hl := outer_contract (show 4*k+j = 3*m+1 by omega)
        obtain ⟨u,hu,hu',hinner⟩ := ih (m := m+2) (j := k)
          (by omega) (by omega) (by omega) hk (by omega) (by omega)
        exact ⟨u, by omega, by omega, hinner⟩


/-- Error from the seed-one checkpoint x(6j+6) = 2j. -/
def U (m j : ℕ) : ℤ := 3*(j:ℤ) - m + 3

theorem return_inner (floor : Band s b z) (hm : 48 ≤ m) (hb : b ≤ 2*m)
    (hz : 2*m+8 ≤ z) (hj : 2*j+8 ≤ m) (he : x s (2*m) = 2*j) :
    ∃ k t, m < k ∧ k ≤ m+3 ∧ 2*t+8 ≤ k ∧ x s (2*k) = 2*t ∧
      (4*U k t = U m j + 11 ∨ 8*U k t = -U m j) := by
  rcases pair_step (by omega : 0 < m) (by omega : j ≤ m) he with h | h
  · have hu : 4*x s (2*(m+1)) ≤ 3*(m+1)+6 := by omega
    obtain ⟨t, ht, hx⟩ := low_inner floor (by omega) (by omega) (by omega) hu
    refine ⟨m+1,t,by omega,by omega,ht,hx,.inl ?_⟩
    unfold U
    omega
  · have hp : x s (2*(m+2)) % 2 = 1 := by
      by_contra hodd
      let t := x s (2*(m+2))/2
      have ht : x s (2*(m+2)) = 2*t := by dsimp [t]; omega
      have hc := complement (by omega : 0 < m+2) (by omega : t ≤ m+2) ht
      have := floor (2*(m+2)+1) (by omega) (by omega)
      omega
    have hh := halve (by omega) hp
    rw [show m+2+1 = m+3 by omega] at hh
    have hu : 4*x s (2*(m+3)) ≤ 3*(m+3)+6 := by omega
    obtain ⟨t,ht,hx⟩ := low_inner floor (by omega) (by omega) (by omega) hu
    refine ⟨m+3,t,by omega,by omega,ht,hx,.inr ?_⟩
    unfold U
    omega

/-- Centering at 5/2 gives a common geometric descent for both affine maps
on their integral domains, except at the target zero. -/
def height (u : ℤ) := (2*u-5).natAbs

theorem height_drop {u v : ℤ} (hu : u ≠ 0) (h : 4*v = u+11 ∨ 8*v = -u) :
    3*height v ≤ 2*height u := by
  unfold height
  omega


def Hit (s b z : ℕ) : Prop := ∃ j, b ≤ 6*j+6 ∧ 6*j+6 ≤ z ∧ x s (6*j+6) = 2*j

theorem hits_zero (h : U m j = 0) (he : x s (2*m) = 2*j)
    (hb : b ≤ 2*m) (hz : 2*m ≤ z) : Hit s b z := by
  unfold U at h
  exact ⟨j, by omega, by omega, by rw [show 6*j+6 = 2*m by omega, he]⟩

/-- Two returns more than halve the integer height. -/
theorem collapse (floor : Band s b z) (hm : 48 ≤ m) (hb : b ≤ 2*m)
    (hj : 2*j+8 ≤ m) (he : x s (2*m) = 2*j)
    (hw : height (U m j) < 2^p) (hz : 2*m+12*p+8 ≤ z) : Hit s b z := by
  induction p generalizing m j with
  | zero =>
    rw [Nat.pow_zero] at hw
    unfold height at hw
    omega
  | succ p ih =>
    rw [Nat.pow_succ] at hw
    by_cases hu : U m j = 0
    · exact hits_zero hu he hb (by omega)
    obtain ⟨k,t,hk,hk',ht,he',h⟩ := return_inner floor hm hb (by omega) hj he
    have hd := height_drop hu h
    by_cases hv : U k t = 0
    · exact hits_zero hv he' (by omega) (by omega)
    obtain ⟨i,l,hi,hi',hl,he'',h'⟩ :=
      return_inner floor (by omega) (by omega) (by omega) ht he'
    have hd' := height_drop hv h'
    exact ih (m := i) (j := l) (by omega) (by omega) hl he'' (by omega) (by omega)

theorem pow_bound (p : ℕ) : p ≤ 2^p := by
  induction p with
  | zero => omega
  | succ p ih =>
    have h : 0 < 2^p := Nat.pow_pos (by omega)
    rw [Nat.pow_succ]
    omega

theorem from_even (floor : Band s b z) (hm : 48 ≤ m) (hb : b ≤ 2*m)
    (hj : j ≤ m) (he : x s (2*m) = 2*j) (hp : m ≤ 2^p)
    (hz : 2*m+16*p+80 ≤ z) : Hit s b z := by
  have hp' : 2^(p+4) = 2^p * 16 := by rw [Nat.pow_add]
  have ho : outerError m j < 2^(p+4) := by
    unfold outerError
    omega
  obtain ⟨k,hk,hk',t,ht,he'⟩ := enter_inner floor hm hb hj he ho (by omega)
  have hi : height (U k t) < 2^(p+4) := by
    unfold height U
    have := pow_bound p
    omega
  exact collapse floor (by omega) (by omega) ht he' hi (by omega)


theorem short_step (hm : 0 < m) (hu : x s (2*m) ≤ 4*m) :
    ∃ i ≥ m, i ≤ m+2 ∧ x s (2*i) ≤ 2*i := by
  by_cases ho : x s (2*m) % 2 = 1
  · have := halve hm ho
    exact ⟨m+1, by omega, by omega, by omega⟩
  have hh := even_step (s := s) (by omega : 0 < 2*m) (by omega)
  have hy : x s (2*m+1) ≤ m := by omega
  by_cases h : x s (2*m+1) % 2 = 1
  · have := after_odd hm h
    exact ⟨m+2, by omega, le_rfl, by omega⟩
  · have h2 := even_step (s := s) (by omega : 0 < 2*m+1) (by omega)
    rw [show 2*m+1+1 = 2*(m+1) by omega] at h2
    exact ⟨m+1, by omega, by omega, by omega⟩

theorem short_even (floor : Band s b z) (hm : 48 ≤ m) (hb : b ≤ 2*m)
    (hz : 2*m+6 ≤ z) (hx : x s (2*m) ≤ 2*m) :
    ∃ k ≥ m, k ≤ m+2 ∧ ∃ j ≤ k, x s (2*k) = 2*j := by
  by_cases h : x s (2*m) % 2 = 1
  · have h1 := halve (by omega) h
    by_cases h' : x s (2*(m+1)) % 2 = 1
    · have h2 := halve (by omega) h'
      rw [show m+1+1 = m+2 by omega] at h2
      have := low_even (m := m+2) floor (by omega) (by omega) (by omega) (by omega)
      exact ⟨m+2, by omega, le_rfl, x s (2*(m+2))/2, by omega, by omega⟩
    · exact ⟨m+1, by omega, by omega, x s (2*(m+1))/2, by omega, by omega⟩
  · exact ⟨m, le_rfl, by omega, x s (2*m)/2, by omega, by omega⟩

/-- A finite band of logarithmic length forces a meeting within that band. -/
theorem finite_criterion (hm : 48 ≤ m) (hx : x s (2*m) ≤ 4*m) (hp : m ≤ 2^p)
    (floor : Band s (2*m) (2*m+16*p+104)) : Hit s (2*m) (2*m+16*p+104) := by
  obtain ⟨i,hi,hi',h⟩ := short_step (by omega : 0 < m) hx
  obtain ⟨k,hk,hk',j,hj,he⟩ := short_even floor (by omega) (by omega) (by omega) h
  have hp' : k ≤ 2^(p+1) := by rw [Nat.pow_succ]; omega
  exact from_even floor (by omega) (by omega) hj he hp' (by omega)

theorem eventually_bounded (s : ℕ) :
    ∃ m₀ ≥ 48, ∀ m ≥ m₀, x s (2*m) ≤ 4*m := by
  obtain ⟨i,hi,j,hj,hx⟩ := entrance s (show 0 < 48 by omega)
  refine ⟨i,hi,fun m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => omega
  | succ m hm ih =>
    by_cases h : x s (2*m) % 2 = 1
    · have := halve (by omega) h
      omega
    · have hh := even_step (s := s) (by omega : 0 < 2*m) (by omega)
      have hy : x s (2*m+1) ≤ m := by omega
      rw [show 2*(m+1) = 2*m+1+1 by omega, step _ (by omega : 0 < 2*m+1), next]
      split <;> omega

theorem anchor_from_floor (floor : ∀ n ≥ b, 3*n ≤ 16*x s n) : ∃ j, x s (6*j+6) = 2*j := by
  obtain ⟨i,hi,h⟩ := eventually_bounded s
  obtain ⟨j,_,_,he⟩ := finite_criterion (by omega : 48 ≤ i+b)
    (h _ (by omega : i ≤ i+b)) (pow_bound _) (fun n hn _ => floor n (by omega))
  exact ⟨j,he⟩

/-- A single symbolic block of the known six-phase orbit. -/
theorem block {r : ℕ} (h : x 1 (6*r+6) = 2*r) :
    x 1 (6*r+7) = 2*r+3 ∧ x 1 (6*r+8) = 8*r+11 ∧
    x 1 (6*r+9) = 14*r+20 ∧ x 1 (6*r+10) = 4*r+5 ∧
    x 1 (6*r+11) = 10*r+16 ∧ x 1 (6*r+12) = 2*r+2 := by
  have h1 : x 1 (6*r+7) = 2*r+3 := by
    rw [even_step (s := 1) (by omega : 0 < 6*r+6) (by omega)]
    omega
  have h2 : x 1 (6*r+8) = 8*r+11 := by
    rw [odd_step (s := 1) (by omega : 0 < 6*r+7) (by omega)]
    omega
  have h3 : x 1 (6*r+9) = 14*r+20 := by
    rw [odd_step (s := 1) (by omega : 0 < 6*r+8) (by omega)]
    omega
  have h4 : x 1 (6*r+10) = 4*r+5 := by
    rw [even_step (s := 1) (by omega : 0 < 6*r+9) (by omega)]
    omega
  have h5 : x 1 (6*r+11) = 10*r+16 := by
    rw [odd_step (s := 1) (by omega : 0 < 6*r+10) (by omega)]
    omega
  have h6 : x 1 (6*r+12) = 2*r+2 := by
    rw [even_step (s := 1) (by omega : 0 < 6*r+11) (by omega)]
    omega
  exact ⟨h1,h2,h3,h4,h5,h6⟩

theorem anchor (r : ℕ) : x 1 (6*r+6) = 2*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 6*(r+1)+6 = 6*r+12 by omega, (block ih).2.2.2.2.2]
    omega

private def Within (p q : ℕ) := ∀ n, p ≤ n → n < q → 3*n ≤ 16*x 1 n

private theorem extend {p q : ℕ} (h : Within p q) (hu : 3*q ≤ 16*x 1 q) :
    Within p (q+1) := by
  intro n hlo hhi
  by_cases he : n = q
  · exact he.symm ▸ hu
  · exact h n hlo (by omega)

theorem above_one (hn : 18 ≤ n) : 3*n ≤ 16*x 1 n := by
  let r := n/6-1
  have hr : 2 ≤ r := by dsimp [r]; omega
  have h0 := anchor r
  obtain ⟨h1,h2,h3,h4,h5,_⟩ := block h0
  have empty : Within (6*r+6) (6*r+6) := by intro i hi hj; omega
  have z1 : Within (6*r+6) (6*r+7) := extend empty (by omega)
  have z2 : Within (6*r+6) (6*r+8) := extend z1 (by omega)
  have z3 : Within (6*r+6) (6*r+9) := extend z2 (by omega)
  have z4 : Within (6*r+6) (6*r+10) := extend z3 (by omega)
  have z5 : Within (6*r+6) (6*r+11) := extend z4 (by omega)
  have z6 : Within (6*r+6) (6*r+12) := extend z5 (by omega)
  exact z6 n (by dsimp [r]; omega) (by dsimp [r]; omega)

/-- An exact merger criterion for each seed. -/
theorem merger_iff (s : ℕ) : Merges s ↔ Above s := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b+18,fun n hn => ?_⟩
    rw [hb n (by omega)]
    exact above_one (by omega)
  · rintro ⟨b,hb⟩
    obtain ⟨r,hr⟩ := anchor_from_floor (s := s) (b := b) hb
    exact join (by omega : 0 < 6*r+6) (hr.trans (anchor r).symm)

theorem recurrent_dips (h : ¬Merges s) (N : ℕ) :
    ∃ n ≥ N, 16*x s n < 3*n := by
  by_contra hn
  apply h
  apply (merger_iff s).mpr
  refine ⟨N,fun n hN => ?_⟩
  have : ¬ 16*x s n < 3*n := fun hlt => hn ⟨n,hN,hlt⟩
  omega

theorem universal_reduction :
    (∀ s, 1 < s → Merges s) ↔ (∀ s, 1 < s → Above s) := by
  exact ⟨fun h s hs => (merger_iff s).mp (h s hs), fun h s hs => (merger_iff s).mpr (h s hs)⟩

#print axioms entrance
#print axioms enter_inner
#print axioms return_inner
#print axioms anchor_from_floor
#print axioms merger_iff
#print axioms recurrent_dips
#print axioms universal_reduction


/-- Every nonmerging orbit must have dips with at most logarithmic gaps. -/
theorem frequent_dips (h : ¬Merges s) :
    ∃ m₀ ≥ 48, ∀ m ≥ m₀, ∀ p : ℕ, m ≤ 2^p →
      ∃ n ≥ 2*m, n ≤ 2*m+16*p+104 ∧ 16*x s n < 3*n := by
  obtain ⟨i,hi,hb⟩ := eventually_bounded s
  refine ⟨i,hi,fun m hm p hp => ?_⟩
  by_contra hd
  have hf : Band s (2*m) (2*m+16*p+104) := by
    intro n hn hn'
    have : ¬16*x s n < 3*n := fun hh => hd ⟨n,hn,hn',hh⟩
    omega
  obtain ⟨j,_,_,he⟩ := finite_criterion (by omega) (hb m hm) hp hf
  exact h (join (by omega : 0 < 6*j+6) (he.trans (anchor j).symm))

#print axioms finite_criterion
#print axioms frequent_dips

end OrbitGap
end
