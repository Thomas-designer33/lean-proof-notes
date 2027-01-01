/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A323420. The lexicographically least sequence satisfying a(n + a(n)) > a(n).
  Dyadic progressions based at triangular numbers tile all positions.
-/
module
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace TriangleReturns

variable {p q c u b i j k m n d : ℕ}

def T : ℕ → ℕ
  | 0 => 0
  | n+1 => T n + (n+1)

theorem twice (k : ℕ) : 2 * T k = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [T,mul_add,ih]; ring

def Dyadic (p : ℕ) := ∃ r : ℕ, p = 2^r

theorem Dyadic.pos (h : Dyadic p) : 0 < p := by
  obtain ⟨r,rfl⟩ := h
  positivity

theorem Dyadic.double (h : Dyadic p) : Dyadic (2*p) := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨r+1,by rw [pow_succ,mul_comm]⟩

theorem Dyadic.total (hp : Dyadic p) (hq : Dyadic q) : p ∣ q ∨ q ∣ p := by
  obtain ⟨r,rfl⟩ := hp
  obtain ⟨s,rfl⟩ := hq
  exact (le_total r s).imp (pow_dvd_pow 2) (pow_dvd_pow 2)

/-- k+1 is a possible value at the zero-based index T(k)+b. -/
def Tile (k b : ℕ) : Prop :=
  ∃ p c, Dyadic p ∧ b = p*c ∧ c+2*(k+1) ≤ 2*p

theorem reflect_tri (hk : k < p) :
    T (2*p-1-k) = T k + p*(2*p-1-2*k) := by
  have h1 : 2*p-1-k+k+1 = 2*p := by omega
  have h3 : 2*p-1-2*k+k = 2*p-1-k := by omega
  have h4 : (2*p-1-k)*(2*p-1-k+1) =
      k*(k+1) + (2*p-1-k+k+1)*(2*p-1-2*k) := by
    rw [← h3]
    ring
  rw [h1] at h4
  nlinarith [twice (2*p-1-k),twice k]

theorem one : Dyadic 1 := ⟨0,rfl⟩

theorem zero_offset (k : ℕ) : Tile k 0 := by
  have hp : k < 2^k := Nat.lt_two_pow_self
  exact ⟨2^k,0,⟨k,rfl⟩,by simp,by omega⟩

/-- At each step either stop, or keep one of the two reflected triangular
indices, whichever gives the right residue at twice the scale. -/
theorem lift (n p k c : ℕ) (hp : Dyadic p) (hk : k < p) (he : n = T k + p*c) :
    ∃ i b, n = T i + b ∧ Tile i b := by
  by_cases h : c+2*(k+1) ≤ 2*p
  · exact ⟨k,p*c,he,p,c,hp,rfl,h⟩
  have hp0 := hp.pos
  have hsmall : p ≤ n := by
    have : p ≤ p*c := Nat.le_mul_of_pos_right _ (by omega)
    omega
  by_cases even : c%2 = 0
  · have hc : c = 2*(c/2) := by omega
    apply lift n (2*p) k (c/2) hp.double (by omega)
    rw [he]
    have : p*c = 2*p*(c/2) := by rw [show 2*p*(c/2) = p*(2*(c/2)) by ring,← hc]
    rw [this]
  let i := 2*p-1-k
  let e := 2*p-1-2*k
  let w := (c-e)/2
  have hdiff : c = e+2*w := by unfold w e; omega
  have hi : i < 2*p := by unfold i; omega
  apply lift n (2*p) i w hp.double hi
  have heq : T i = T k + p*e := reflect_tri hk
  rw [he,heq,hdiff]
  ring
termination_by n+1-p
decreasing_by all_goals omega

theorem cover (n : ℕ) : ∃ i b, n = T i + b ∧ Tile i b := by
  exact lift n 1 0 n one (by omega) (by simp [T])

theorem triangle_difference (h : k < j) :
    2 * T j = 2 * T k + (j-k)*(j+k+1) := by
  rw [twice,twice]
  have h1 : j-k+k = j := by omega
  nlinarith [congrArg (fun v => v*(j+k+1)) h1]

theorem rising (h : k < j) : T k < T j := by
  have hp := Nat.mul_pos (show 0 < j-k by omega) (show 0 < j+k+1 by omega)
  have := triangle_difference h
  omega

/-- Of the factors of twice a difference of triangular numbers exactly
one is odd. The other must absorb the entire power of two. -/
theorem separate (hp : Dyadic p) (h : k < j) (he : T k+u = T j+b)
    (ha : p ∣ u) (hb : p ∣ b) : 2*p ≤ j+k+1 := by
  have hh := rising h
  have hdiff : 2*(u-b) = (j-k)*(j+k+1) := by
    have := triangle_difference h
    omega
  have hd := Nat.mul_dvd_mul_left 2 (Nat.dvd_sub ha hb)
  rw [hdiff] at hd
  obtain ⟨r,hr⟩ := hp.double
  by_cases hodd : (j-k)%2 = 1
  · have hc : Nat.Coprime (2*p) (j-k) := by
      rw [hr]
      exact (Nat.coprime_two_left.mpr (show Odd (j-k) from ⟨(j-k)/2,by omega⟩)).pow_left _
    exact Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left hd)
  have hc : Nat.Coprime (2*p) (j+k+1) := by
    rw [hr]
    exact (Nat.coprime_two_left.mpr (show Odd (j+k+1) from ⟨(j+k+1)/2,by omega⟩)).pow_left _
  have hl := Nat.le_of_dvd (by omega : 0 < j-k) (hc.dvd_of_dvd_mul_right hd)
  omega

theorem disjoint (hk : Tile k u) (hj : Tile j b)
    (he : T k+u = T j+b) (hlt : k < j) : False := by
  obtain ⟨p,c,hp,rfl,hc⟩ := hk
  obtain ⟨q,d,hq,rfl,hd⟩ := hj
  rcases hp.total hq with h|h
  · have hl := separate hp hlt he (dvd_mul_right _ _) (dvd_mul_of_dvd_left h _)
    have hm : T (2*p-1-k) ≤ T j := by
      rcases Nat.eq_or_lt_of_le (show 2*p-1-k ≤ j by omega) with h'|h'
      · rw [h']
      · exact (rising h').le
    rw [reflect_tri (by omega)] at hm
    have := Nat.mul_lt_mul_of_pos_left (show c < 2*p-1-2*k by omega) hp.pos
    omega
  have hl := separate hq hlt he (dvd_mul_of_dvd_left h _) (dvd_mul_right _ _)
  omega

theorem unique (hk : Tile k u) (hj : Tile j b) (he : T k+u = T j+b) : k = j := by
  exact Nat.le_antisymm (Nat.le_of_not_lt (disjoint hj hk he.symm))
    (Nat.le_of_not_lt (disjoint hk hj he))

noncomputable def level (n : ℕ) := (cover n).choose

noncomputable def a (n : ℕ) := level (n-1)+1

theorem position (n : ℕ) : ∃ k b, n = T k + b ∧ Tile k b ∧ level n = k := by
  obtain ⟨b,he,hb⟩ := (cover n).choose_spec
  exact ⟨_,b,he,hb,rfl⟩

theorem labelled (h : Tile k b) : level (T k+b) = k := by
  obtain ⟨j,d,he,hj,hl⟩ := position (T k+b)
  exact hl.trans (unique hj h he.symm)

theorem at_tile (h : Tile k b) : a (T k+b+1) = k+1 := by
  rw [a,Nat.add_sub_cancel,labelled h]

theorem diagonal (k : ℕ) : a (T k+1) = k+1 := by simpa using at_tile (zero_offset k)

theorem occurs (n : ℕ) (hn : 0 < n) : ∃ k b, n = T k+b+1 ∧ Tile k b := by
  obtain ⟨k,b,he,hb,_⟩ := position (n-1)
  exact ⟨k,b,by omega,hb⟩

theorem previous_row (h : Tile (k+1) b) : Tile k b := by
  obtain ⟨p,c,hp,he,hc⟩ := h
  exact ⟨p,c,hp,he,by omega⟩

/-- Move up one row at fixed offset. At the last odd multiple, the
destination is exactly a later triangular number. -/
theorem advance (h : Tile k b) : k < level (T (k+1)+b) := by
  by_cases hh : Tile (k+1) b
  · rw [labelled hh]; omega
  obtain ⟨p,c,hp,rfl,hc⟩ := h
  have hnot : ¬ c+2*(k+2) ≤ 2*p := fun he => hh ⟨p,c,hp,rfl,he⟩
  have odd : c+2*(k+1) ≠ 2*p := by
    intro he
    apply hh
    refine ⟨2*p,c/2,hp.double,?_,by omega⟩
    rw [show 2*p*(c/2) = p*(2*(c/2)) by ring,show 2*(c/2) = c by omega]
  have he : c = 2*p-1-2*(k+1) := by omega
  have hp' : k+1 < p := by omega
  have ht : level (T (2*p-1-(k+1))) = 2*p-1-(k+1) := by
    simpa using labelled (zero_offset (2*p-1-(k+1)))
  rw [he,← reflect_tri hp',ht]
  omega

def Admissible (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → 0 < f n ∧ f n < f (n+f n)

/-- Compare at the first differing positive position. -/
def Earliest (f : ℕ → ℕ) : Prop :=
  Admissible f ∧ ∀ g, Admissible g → ∀ n : ℕ, 0 < n →
    (∀ i, 0 < i → i < n → f i = g i) → f n ≤ g n

theorem admissible : Admissible a := by
  intro n hn
  obtain ⟨k,b,rfl,hb⟩ := occurs n hn
  rw [at_tile hb]
  have := advance hb
  rw [a,show T k+b+1+(k+1)-1 = T (k+1)+b by rw [T]; omega]
  omega

theorem earliest : Earliest a := by
  refine ⟨admissible,?_⟩
  intro g hg n hn he
  obtain ⟨k,b,rfl,hb⟩ := occurs n hn
  rw [at_tile hb]
  cases k with
  | zero => exact (hg _ hn).1
  | succ k =>
    have hv := at_tile (previous_row hb)
    have eq := he (T k+b+1) (by omega) (by rw [T]; omega)
    have hh := (hg (T k+b+1) (by omega)).2
    rw [← eq,hv,show T k+b+1+(k+1) = T (k+1)+b+1 by rw [T]; omega] at hh
    omega

theorem exact_positions (x k : ℕ) (hx : 0 < x) :
    a x = k+1 ↔ ∃ p c, Dyadic p ∧ x = T k+p*c+1 ∧ c+2*(k+1) ≤ 2*p := by
  constructor
  · intro h
    obtain ⟨j,b,rfl,hb⟩ := occurs x hx
    rw [at_tile hb] at h
    have : j = k := by omega
    subst j
    obtain ⟨p,c,hp,rfl,hc⟩ := hb
    exact ⟨p,c,hp,rfl,hc⟩
  · rintro ⟨p,c,hp,rfl,hc⟩
    exact at_tile ⟨p,c,hp,rfl,hc⟩

/-- A step of p works, except at the last point of that progression.
There the offset is divisible by 2p and the step can double. -/
theorem step_bound (hp : Dyadic p) (hc : c+2*(k+1) ≤ 2*p) :
    ∃ d, 0 < d ∧ d ≤ 2*p ∧ Tile k (p*c+d) := by
  have h := hp.pos
  by_cases he : c+2*(k+1) = 2*p
  · refine ⟨2*p,by omega,le_rfl,2*p,c/2+1,hp.double,?_,by omega⟩
    have eq : c = 2*(c/2) := by omega
    calc
      _ = p*(2*(c/2))+2*p := by rw [← eq]
      _ = _ := by ring
  exact ⟨p,h,by omega,p,c+1,hp,by ring,by omega⟩

def Return (n d : ℕ) : Prop :=
  0 < d ∧ a (n+d) = a n ∧ ∀ e, 0 < e → e < d → a (n+e) ≠ a n

theorem tile_return (h : Tile k b) :
    a (T k+b+1+d) = a (T k+b+1) ↔ Tile k (b+d) := by
  rw [at_tile h,show T k+b+1+d = T k+(b+d)+1 by omega]
  constructor
  · intro hg
    obtain ⟨p,c,hp,he,hc⟩ := (exact_positions _ k (by omega)).mp hg
    exact ⟨p,c,hp,by omega,hc⟩
  exact at_tile

theorem exists_return (hn : 0 < n) : ∃ d, Return n d := by
  classical
  obtain ⟨k,b,rfl,hb⟩ := occurs n hn
  have hh : ∃ d, 0 < d ∧ a (T k+b+1+d) = a (T k+b+1) := by
    obtain ⟨p,c,hp,he,hc⟩ := hb
    obtain ⟨d,hd,_,hg⟩ := step_bound hp hc
    exact ⟨d,hd,(tile_return ⟨p,c,hp,he,hc⟩).mpr (by rwa [he])⟩
  obtain ⟨hl,hr⟩ := Nat.find_spec hh
  refine ⟨Nat.find hh,hl,hr,?_⟩
  intro e he hs hg
  exact (Nat.not_lt_of_ge (Nat.find_min' hh ⟨he,hg⟩)) hs

theorem gap (hn : 0 < n) (h : Return n d) : Dyadic d := by
  obtain ⟨k,b,rfl,hb⟩ := occurs n hn
  obtain ⟨hd,hr,hi⟩ := h
  have least : ∀ e, 0 < e → Tile k (b+e) → d ≤ e := by
    intro e he ht
    by_contra! hl
    exact hi e he hl ((tile_return hb).mpr ht)
  obtain ⟨q,j,hq,he,hj⟩ := (tile_return hb).mp hr
  obtain ⟨p,c,hp,rfl,hc⟩ := hb
  rcases hp.total hq with hdiv|hdiv
  · have hm : p ∣ d := (Nat.dvd_add_iff_right (dvd_mul_right p c)).mpr
      (by rw [he]; exact dvd_mul_of_dvd_left hdiv _)
    obtain ⟨e,he',hle,ht⟩ := step_bound hp hc
    have hle' := least e he' ht
    obtain ⟨w,hw⟩ := hm
    have hw2 : w ≤ 2 := Nat.le_of_mul_le_mul_left (by rw [← hw,mul_comm p 2]; omega) hp.pos
    have hw1 : 0 < w := by by_contra! hz; rw [show w = 0 by omega,mul_zero] at hw; omega
    rcases (show w = 1 ∨ w = 2 by omega) with h|h
    · simpa [hw,h] using hp
    · simpa [hw,h,mul_comm p 2] using hp.double
  obtain ⟨v,hv⟩ := dvd_mul_of_dvd_left hdiv c
  have hdq : q ∣ d := (Nat.dvd_add_iff_right (show q ∣ p*c from ⟨v,hv⟩)).mpr
    (by rw [he]; exact dvd_mul_right q j)
  have hjv : v < j := by
    by_contra! hge
    have := Nat.mul_le_mul_left q hge
    omega
  have hd' := least q hq.pos (show Tile k (p*c+q) from ⟨q,v+1,hq,by rw [hv]; ring,by omega⟩)
  rwa [show d = q by have := Nat.le_of_dvd hd hdq; omega]

theorem A323420 (n : ℕ) (hn : 0 < n) : ∃ r : ℕ, Return n (2^r) := by
  obtain ⟨d,hd⟩ := exists_return hn
  obtain ⟨r,rfl⟩ := gap hn hd
  exact ⟨r,hd⟩

/-- First 1 from which the outgoing gap is 2p. Positions are one based. -/
def start (p : ℕ) := 2*p*(p-1)+1

theorem start_one : start 1 = 1 := rfl

theorem join (hp : 0 < p) : start (2*p) = start p + 2*p*(3*p-1) := by
  unfold start
  have h1 : p-1+1 = p := by omega
  have h2 : 2*p-1+1 = 2*p := by omega
  have h3 : 3*p-1+1 = 3*p := by omega
  nlinarith [congrArg (fun x => p*x) h1,congrArg (fun x => p*x) h2,
    congrArg (fun x => p*x) h3]

theorem one_in_row (hp : Dyadic p) (hi : i ≤ 3*p-1) :
    a (start p+2*p*i) = 1 := by
  have h := hp.pos
  have hh : Tile 0 (2*p*(p-1+i)) := ⟨2*p,p-1+i,hp.double,rfl,by omega⟩
  have := at_tile hh
  rw [show start p+2*p*i = T 0+2*p*(p-1+i)+1 by
    rw [T,start,mul_add]; omega]
  exact this

theorem dyadic_jump (hp : Dyadic p) (hq : Dyadic q) (hlt : p < q) : 2*p ∣ q := by
  obtain ⟨r,rfl⟩ := hp
  obtain ⟨s,rfl⟩ := hq
  have h : r < s := by
    by_contra! hn
    have hle := Nat.le_of_dvd (by positivity : 0 < 2^r) (pow_dvd_pow 2 hn)
    omega
  rw [mul_comm,← pow_succ]
  exact pow_dvd_pow 2 h

/-- Later 1's past the endpoint for p have spacing divisible by 2p. -/
theorem after_start (hp : Dyadic p) (hx : start p < n) (hv : a n = 1) :
    2*p ∣ n-1 := by
  obtain ⟨q,c,hq,rfl,hc⟩ := (exact_positions n 0 (by omega)).mp hv
  rw [T,zero_add,Nat.add_sub_cancel]
  have hqp : p < q := by
    rw [start,T,zero_add] at hx
    by_contra! hle
    have := Nat.mul_le_mul hle (show c ≤ 2*(p-1) by omega)
    nlinarith
  exact dvd_mul_of_dvd_left (dyadic_jump hp hq hqp) _

theorem one_gap (hp : Dyadic p) (hi : i < 3*p-1) :
    Return (start p+2*p*i) (2*p) := by
  have h := hp.pos
  refine ⟨by omega,?_,?_⟩
  · rw [show start p+2*p*i+2*p = start p+2*p*(i+1) by ring]
    rw [one_in_row hp (by omega),one_in_row hp hi.le]
  intro e he he' heq
  rw [one_in_row hp hi.le] at heq
  have hdiv := after_start hp (by omega) heq
  have hediv : 2*p ∣ e := by
    rw [start,show 2*p*(p-1)+1+2*p*i+e-1 = 2*p*(p-1+i)+e by rw [mul_add]; omega] at hdiv
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hdiv
  have := Nat.le_of_dvd he hediv
  omega

theorem return_unique (hi : Return n i) (hj : Return n j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hj.2.2 i hi.1 h hi.2.1).elim
  · exact h
  exact (hi.2.2 j hj.1 h hj.2.1).elim

noncomputable def distance (x : ℕ) : ℕ :=
  if h : 0 < x then (exists_return h).choose else 1

noncomputable def ones : ℕ → ℕ
  | 0 => 1
  | n+1 => ones n + distance (ones n)

theorem first_dist (hn : 0 < n) : Return n (distance n) := by
  rw [distance,dite_eq_left hn]
  exact (exists_return hn).choose_spec

theorem listed (n : ℕ) : 0 < ones n ∧ a (ones n) = 1 := by
  induction n with
  | zero => exact ⟨by rw [ones]; omega,by rw [ones]; exact diagonal 0⟩
  | succ n ih =>
    have h := first_dist ih.1
    rw [ones]
    exact ⟨by have := ih.1; omega,h.2.1.trans ih.2⟩

/-- This is the enumeration of positions of 1 in their original order. -/
theorem enumeration (n : ℕ) :
    ones n < ones (n+1) ∧ a (ones n) = 1 ∧
    ∀ t, ones n < t → t < ones (n+1) → a t ≠ 1 := by
  obtain ⟨hp,hv⟩ := listed n
  have h := first_dist hp
  rw [show ones (n+1) = ones n+distance (ones n) by rw [ones]]
  refine ⟨by have := h.1; omega,hv,?_⟩
  intro t hl hu h1
  apply h.2.2 (t-ones n) (by omega) (by omega)
  rw [Nat.add_sub_of_le hl.le,h1,hv]

def countBefore : ℕ → ℕ
  | 0 => 0
  | r+1 => countBefore r + (3*2^r-1)

theorem in_block (hp : Dyadic p) (hm : ones m = start p) (hi : i ≤ 3*p-1) :
    ones (m+i) = start p+2*p*i := by
  induction i with
  | zero => simpa using hm
  | succ i ih =>
    have h := ih (by omega)
    have hr : Return (ones (m+i)) (2*p) := by rw [h]; exact one_gap hp (by omega)
    have hv := return_unique (first_dist (listed (m+i)).1) hr
    rw [← Nat.add_assoc,ones,hv,h]
    ring

theorem block_start (r : ℕ) : ones (countBefore r) = start (2^r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [countBefore,in_block ⟨r,rfl⟩ ih le_rfl,← join (by positivity),pow_succ,mul_comm (2^r)]

/-- A055010 without its initial zero. Blocks are adjacent, have different
gap sizes and cover all indices of the first differences of ones. -/
theorem A055010 (r i : ℕ) (hi : i < 3*2^r-1) :
    ones (countBefore r+i+1) - ones (countBefore r+i) = 2^(r+1) := by
  have h : Dyadic (2^r) := ⟨r,rfl⟩
  rw [Nat.add_assoc,in_block h (block_start r) (by omega),in_block h (block_start r) hi.le]
  rw [show start (2^r)+2*2^r*(i+1) = start (2^r)+2*2^r*i+2^(r+1) by ring]
  omega

theorem every_gap (n : ℕ) : ∃ r i, n = countBefore r+i ∧ i < 3*2^r-1 := by
  induction n with
  | zero => exact ⟨0,0,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨r,i,rfl,hi⟩ := ih
    by_cases hh : i+1 < 3*2^r-1
    · exact ⟨r,i+1,by omega,hh⟩
    refine ⟨r+1,0,by rw [show countBefore (r+1) = countBefore r+(3*2^r-1) by rw [countBefore]]; omega,?_⟩
    have : 0 < (2:ℕ)^(r+1) := by positivity
    omega

#print axioms exact_positions
#print axioms earliest
#print axioms diagonal
#print axioms A323420
#print axioms enumeration
#print axioms A055010
#print axioms every_gap

end TriangleReturns
end
