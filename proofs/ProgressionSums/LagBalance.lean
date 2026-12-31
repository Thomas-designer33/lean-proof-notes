/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A reflection principle for greedy sums at any positive lag d.
  The moving sum of 2d consecutive inverse counts controls the error.
  No congruence restriction on d is needed.
-/
module
public import BoundedGaps

@[expose] public section
namespace Gaps
open Finset Form
noncomputable section
namespace Lag

/-- At the trial following a n this form produces a(n+1-d)+x. -/
def rule (d : ℕ) (hd : 1 ≤ d) : Form where
  r := d
  t := 1
  w := fun i => if i=d-1 then 1 else 0
  active := by omega
  expanding := by
    have e : d-1 < d := by omega
    simp [Finset.sum_ite_eq',e]

structure Run (d : ℕ) (a : Stream) : Prop where
  hd : 1 ≤ d
  good : (rule d hd).Greedy a

variable {d i j k m n t x : ℕ} {a : Stream}

def hole (d : ℕ) (a : Stream) (i : ℕ) := a i + a (i+d)
def eta (a : Stream) (n : ℕ) := a n - n
def B (d : ℕ) (a : Stream) (i : ℕ) := d + i + eta a i + eta a (i+d)
def delta (a : Stream) (n : ℕ) := (3*n-1)/2-a n

theorem rule_sum (hd : 1 ≤ d) : (rule d hd).S = 2 := by
  have e : d-1 < d := by omega
  simp [rule,S,Finset.sum_ite_eq',e]

theorem offset_eq (hd : 1 ≤ d) (a : Stream) (n : ℕ) :
    (rule d hd).offset a n = (a (n-(d-1)):ℤ) := by
  have e : d-1 < d := by omega
  simp [rule,offset,ite_mul,Finset.sum_ite_eq',e]

theorem value_eq (hd : 1 ≤ d) (a : Stream) (n x : ℕ) :
    (rule d hd).value a n x = (x:ℤ)+a (n-(d-1)) := by
  change (1:ℤ)*x+(rule d hd).offset a n = _
  rw [one_mul,offset_eq]

theorem old_eq (hd : 1 ≤ d) (a : Stream) (i : ℕ) :
    (rule d hd).old a (i+d) = (hole d a i:ℤ) := by
  rw [old,value_eq,show i+d-1-(d-1)=i by omega,hole,Nat.cast_add,add_comm]

/-- Every step succeeds. The coefficient of x is one but its offset
    is an earlier positive term, so there is no fixed point. -/
theorem infinite (d : ℕ) (hd : 1 ≤ d) :
    Run d (rule d hd).generate := by
  classical
  let c := rule d hd
  have init (n : ℕ) (le : n ≤ c.r) : c.generate n = n := by
    cases n with
    | zero => rw [generate]
    | succ n => rw [generate,ite_eq_left (by omega : n < c.r)]
  have ok (n : ℕ) (active : c.r ≤ n) (lo : ∀ i, i ≤ n → i ≤ c.generate i) :
      ∃ x, c.Allowed (past c.generate n) n x := by
    apply (c.can_extend _ _).mpr
    right
    have nr : d ≤ n := active
    have t := lo (n-(d-1)) (by omega)
    unfold c at *
    rw [offset_eq,past,ite_eq_left (by omega : n-(d-1) ≤ n)]
    omega
  have low (n : ℕ) : ∀ i, i ≤ n → i ≤ c.generate i := by
    induction n with
    | zero => intro i le; omega
    | succ n ih =>
      intro i le
      by_cases p : i ≤ n
      · exact ih i p
      rw [show i=n+1 by omega]
      by_cases e : c.r ≤ n
      · have exists' := ok n e ih
        have l := ((past_allowed c c.generate n _).mp (Nat.find_spec exists')).1
        have := ih n le_rfl
        rw [c.generate_next e,pick,dite_eq_left exists']
        omega
      · rw [init _ (by omega)]
  refine ⟨hd,init,?_,?_⟩
  · intro n nr
    change c.Allowed c.generate n (c.generate (n+1))
    rw [c.generate_next nr,← past_allowed,pick,dite_eq_left (ok n nr (low n))]
    exact Nat.find_spec _
  · intro n x nr allowed
    change c.generate (n+1) ≤ x
    rw [c.generate_next nr,pick,dite_eq_left (ok n nr (low n))]
    exact Nat.find_min' _ ((past_allowed _ _ _ _).mpr allowed)

theorem Run.zero (h : Run d a) : a 0 = 0 := h.good.start 0 (Nat.zero_le _)
theorem Run.inc (h : Run d a) : StrictMono a := h.good.inc
theorem Run.le (h : Run d a) (n : ℕ) : n ≤ a n := h.good.index_le _
theorem Run.split (h : Run d a) (n : ℕ) : a n = n + eta a n := by
  have := h.le n
  unfold eta
  omega

theorem Run.spacing (h : Run d a) (lt : i < j) : hole d a i + 2 ≤ hole d a j := by
  have l := h.inc lt
  have r := h.inc (show i+d < j+d by omega)
  unfold hole
  omega

theorem Run.disjoint (h : Run d a) (pos : 1 ≤ i) (n : ℕ) :
    hole d a i ≠ a n := by
  intro e
  have l := h.le i
  have top := h.inc.monotone
  have big : i+d < n := by
    by_contra fail
    have := top (show n ≤ i+d by omega)
    unfold hole at e
    omega
  have nr : (rule d h.hd).r ≤ n-1 := show d ≤ n-1 by omega
  apply (h.good.accepts (n-1) nr).2.1
  refine ⟨i+d,show d+1 ≤ i+d by omega,by omega,?_⟩
  rw [old_eq,e,Nat.sub_add_cancel (by omega : 1 ≤ n)]

theorem Run.skip (h : Run d a) (lo : a n < x) (hi : x < a (n+1)) :
    ∃ i, 1 ≤ i ∧ hole d a i = x := by
  have nr : d ≤ n := by
    by_contra fail
    have t := h.good.start (n+1) (show n+1 ≤ d by omega)
    have := h.le n
    omega
  by_contra miss
  apply not_le.mpr hi
  apply h.good.least n x nr
  have hd := h.hd
  have pos := h.le (n-(d-1))
  have above : (x:ℤ) < (rule d h.hd).value a n x := by rw [value_eq]; omega
  refine ⟨lo,?_,ne_of_gt above,?_⟩
  · rintro ⟨j,l,_,e⟩
    change d+1 ≤ j at l
    have t := old_eq h.hd a (j-d)
    rw [Nat.sub_add_cancel (by omega : d ≤ j),e] at t
    exact miss ⟨j-d,by omega,by exact_mod_cast t.symm⟩
  · intro i _ e
    have := h.inc.monotone e
    omega

theorem Run.step (h : Run d a) (n : ℕ) : a (n+1) ≤ a n + 2 := by
  by_contra wide
  obtain ⟨i,_,l⟩ := h.skip (n := n) (x := a n+1) (by omega) (by omega)
  obtain ⟨j,_,r⟩ := h.skip (n := n) (x := a n+2) (by omega) (by omega)
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have := h.spacing lt; omega
  · subst j; omega
  · have := h.spacing gt; omega

theorem Run.eta_step (h : Run d a) (n : ℕ) :
    eta a n ≤ eta a (n+1) ∧ eta a (n+1) ≤ eta a n+1 := by
  have := h.step n
  have lo := h.inc (show n < n+1 by omega)
  unfold eta
  omega

theorem Run.eta_mono (h : Run d a) : Monotone (eta a) :=
  monotone_nat_of_le_succ (fun n => (h.eta_step n).1)

theorem Run.eta_lip (h : Run d a) (n t : ℕ) : eta a (n+t) ≤ eta a n+t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := (h.eta_step (n+t)).2
    rw [← Nat.add_assoc n t 1]
    omega

/-- The i-th excluded integer is a i + a (i+d). The count of holes
    strictly below a n is exactly eta a n. -/
theorem Run.sandwich (h : Run d a) (n : ℕ) :
    (1 ≤ eta a n → hole d a (eta a n) < a n) ∧ a n < hole d a (eta a n+1) := by
  induction n with
  | zero =>
    have z : eta a 0 = 0 := by rw [eta,h.zero]
    rw [z,h.zero]
    have := h.le 1
    unfold hole
    simp only [Nat.zero_add]
    omega
  | succ n ih =>
    have lo := h.inc (show n < n+1 by omega)
    have hi := h.step n
    have add := h.split n
    have add' := h.split (n+1)
    by_cases tight : a (n+1) = a n+1
    · rw [show eta a (n+1) = eta a n by omega]
      have ne := h.disjoint (by omega : 1 ≤ eta a n+1) (n+1)
      exact ⟨fun p => (ih.1 p).trans lo,by omega⟩
    · obtain ⟨j,jp,e⟩ := h.skip (n := n) (x := a n+1) (by omega) (by omega)
      have je : j = eta a n+1 := by
        rcases Nat.lt_trichotomy j (eta a n+1) with lt | eq | gt
        · have l := ih.1 (by omega)
          have inc := h.inc.monotone (show j ≤ eta a n by omega)
          have inc' := h.inc.monotone (show j+d ≤ eta a n+d by omega)
          unfold hole at l e
          omega
        · exact eq
        · have := h.spacing gt
          omega
      rw [show eta a (n+1) = j by omega]
      have := h.spacing (show j < j+1 by omega)
      exact ⟨fun _ => by omega,by omega⟩

theorem Run.hole_eq (h : Run d a) (i : ℕ) : hole d a i = B d a i+i := by
  rw [hole,h.split i,h.split (i+d),B]
  omega

theorem Run.B_inc (h : Run d a) : StrictMono (B d a) := by
  intro i j lt
  have l := h.eta_mono lt.le
  have r := h.eta_mono (show i+d ≤ j+d by omega)
  unfold B
  omega

/-- B i is the last index with fewer than i holes below its term. -/
theorem Run.inverse (h : Run d a) (pos : 1 ≤ i) (n : ℕ) :
    i ≤ eta a n ↔ B d a i < n := by
  have e := h.split n
  obtain ⟨l,r⟩ := h.sandwich n
  constructor
  · intro le
    have x := l (pos.trans le)
    rw [h.hole_eq] at x
    have := h.B_inc.monotone le
    omega
  · intro lt
    by_contra bad
    rw [h.hole_eq] at r
    have := h.B_inc.monotone (show eta a n+1 ≤ i by omega)
    omega

theorem Run.B_index (h : Run d a) (pos : 1 ≤ i) : eta a (B d a i)+1 = i := by
  have hi : ¬ i ≤ eta a (B d a i) := fun e => (lt_irrefl _) ((h.inverse pos _).mp e)
  by_cases e : 1 ≤ i-1
  · have l := (h.inverse e (B d a i)).mpr (h.B_inc (by omega))
    omega
  · omega

theorem Run.before (h : Run d a) (pos : 1 ≤ n) : eta a n+1 ≤ n := by
  by_cases lo : 1 ≤ eta a n
  · have := (h.inverse lo n).mp le_rfl
    unfold B at this
    omega
  · omega

theorem Run.initial (h : Run d a) (le : n ≤ d+1) : eta a n = 0 := by
  by_contra fail
  have := (h.inverse (by omega : 1 ≤ eta a n) n).mp le_rfl
  unfold B at this
  omega

theorem Run.shift_bound (h : Run d a) (pos : 1 ≤ k) : eta a (k+d) ≤ k-1 := by
  have e := h.eta_lip (d+1) (k-1)
  rw [h.initial le_rfl,show d+1+(k-1) = k+d by omega] at e
  omega

/-- The increment of the moving sum and its integral. The factor 12
    below keeps all constants integral. -/
def slope (d : ℕ) (a : Stream) (n : ℕ) : ℤ :=
  (eta a (n+2*d) : ℤ) - eta a n - d

def mass (d : ℕ) (a : Stream) (n : ℕ) : ℤ :=
  ∑ j ∈ range (2*d), (eta a (n+j) : ℤ)

def energy (d : ℕ) (a : Stream) (n : ℕ) : ℤ :=
  12 * (mass d a n - (d:ℤ)*(n-1:ℤ)) - 3 * (d:ℤ)*(d-1:ℤ)

theorem shift_sum (f : ℕ → ℤ) (u s : ℕ) :
    (∑ j ∈ range s, f (u+1+j)) + f u = (∑ j ∈ range s, f (u+j)) + f (u+s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,sum_range_succ,show u+1+s=u+(s+1) by omega]
    omega

theorem energy_step (d : ℕ) (a : Stream) (n : ℕ) :
    energy d a (n+1) = energy d a n + 12*slope d a n := by
  have t := shift_sum (fun x => (eta a x:ℤ)) n (2*d)
  change mass d a (n+1) + (eta a n:ℤ) = mass d a n + eta a (n+2*d) at t
  unfold energy slope
  rw [Nat.cast_add,Nat.cast_one]
  linarith

theorem Run.slope_step (h : Run d a) (n : ℕ) :
    slope d a n-1 ≤ slope d a (n+1) ∧ slope d a (n+1) ≤ slope d a n+1 := by
  have := h.eta_step (n+2*d)
  have l := h.eta_step n
  unfold slope
  rw [show n+1+2*d=n+2*d+1 by omega]
  omega

theorem B_shift (d : ℕ) (a : Stream) (i : ℕ) :
    (B d a (i+d):ℤ) = (B d a i:ℤ) + 2*d + slope d a i := by
  unfold B slope
  rw [show i+d+d=i+2*d by omega]
  omega

/-- Moving to B i reverses the sign of every nonzero slope,
    allowing equality on the positive branch. -/
theorem Run.reverse_slope (h : Run d a) (pos : 1 ≤ i) :
    (0 < slope d a i → slope d a (B d a i) ≤ 0) ∧
    (slope d a i < 0 → 0 ≤ slope d a (B d a i)) := by
  have inverse := h.inverse (show 1 ≤ i+d by omega) (B d a i + 2*d)
  have base := h.B_index pos
  have shift := B_shift d a i
  unfold slope at *
  omega


/-- Count a staircase by rows and by columns. A new column opens
    exactly at an index B i. -/
theorem Run.area (h : Run d a) (n : ℕ) :
    (∑ j ∈ range n, (eta a j:ℤ)) =
      (eta a n:ℤ)*((n:ℤ)-1) - ∑ j ∈ range (eta a n), (B d a (1+j):ℤ) := by
  induction n with
  | zero =>
    have z := h.initial (show 0 ≤ d+1 by omega)
    simp [z]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    have step := h.eta_step n
    by_cases e : eta a (n+1) = eta a n
    · rw [e]; ring
    · have e' : eta a (n+1) = eta a n + 1 := by omega
      have at_n := h.inverse (by omega : 1 ≤ 1+eta a n) n
      have at_next := h.inverse (by omega : 1 ≤ 1+eta a n) (n+1)
      have eq : B d a (1+eta a n) = n := by omega
      rw [e',sum_range_succ,eq,Nat.cast_add,Nat.cast_one]
      ring

theorem triangular (n : ℕ) :
    2 * (∑ j ∈ range n, (j:ℤ)) = (n:ℤ)*((n:ℤ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,mul_add,ih]
    ring

theorem split_mass (a : Stream) (n d : ℕ) :
    mass d a n = (∑ j ∈ range d, (eta a (n+j):ℤ)) +
      ∑ j ∈ range d, (eta a (n+j+d):ℤ) := by
  rw [mass,two_mul,sum_range_add]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show n+(d+j)=n+j+d by omega]

theorem column_sum (d : ℕ) (a : Stream) (i : ℕ) :
    (∑ j ∈ range d, (B d a (1+(i+j)):ℤ)) =
      (d:ℤ)*(d+1+i:ℤ) + (∑ j ∈ range d, (j:ℤ)) + mass d a (i+1) := by
  have term (j : ℕ) : (B d a (1+(i+j)):ℤ) =
      ((d:ℤ)+1+i+j) + ((eta a (i+1+j):ℤ)+eta a (i+1+j+d)) := by
    rw [B,show 1+(i+j)=i+1+j by omega]
    omega
  simp_rw [term]
  simp only [sum_add_distrib,split_mass,sum_const,card_range,nsmul_eq_mul]
  ring

/-- At a stationary window the two moving sums are complements.
    The reflected window starts at the next hole number. -/
theorem Run.reflect_mass (h : Run d a) (z : slope d a n = 0) :
    2*(mass d a n + mass d a (eta a n+1)) =
      2*(d:ℤ)*(n+eta a n:ℤ) + (d:ℤ)*(d-3:ℤ) := by
  have bal : eta a (n+2*d) = eta a n+d := by unfold slope at z; omega
  have next := h.area (n+2*d)
  rw [sum_range_add,h.area n,bal,sum_range_add,column_sum] at next
  change (eta a n:ℤ)*((n:ℤ)-1) - _ + mass d a n = _ at next
  push_cast at next
  linarith [triangular d]

theorem Run.reflection (h : Run d a) (z : slope d a n = 0) :
    energy d a n = -energy d a (eta a n+1) := by
  have area := h.reflect_mass z
  unfold energy
  rw [Nat.cast_add,Nat.cast_one]
  linarith


/-- A discrete maximum principle. A first upward escape would have to
    keep climbing. At the first flat step, reflection would require an
    earlier escape below the opposite barrier. -/
theorem no_escape {F v : ℕ → ℤ} {C : ℤ}
    (nonneg : 0 ≤ C) (start : F 1 ≤ C)
    (move : ∀ n, F (n+1) = F n + 12*v n)
    (cont : ∀ n, v n - 1 ≤ v (n+1))
    (turn : ∀ n, 1 ≤ n → 0 < v n → ∃ k, n ≤ k ∧ v k ≤ 0)
    (mirror : ∀ n, 1 ≤ n → v n = 0 → ∃ j, 1 ≤ j ∧ j ≤ n ∧ F n = -F j)
    (pos : 1 ≤ n) (past : ∀ j, j < n → 1 ≤ j → -C ≤ F j ∧ F j ≤ C) :
    F n ≤ C := by
  by_contra fail
  have large : 2 ≤ n := by
    by_contra le
    rw [show n=1 by omega] at fail
    omega
  have prev := (past (n-1) (by omega) (by omega)).2
  have up := move (n-1)
  rw [Nat.sub_add_cancel pos] at up
  have v₀ := cont (n-1)
  rw [Nat.sub_add_cancel pos] at v₀
  have positive (k : ℕ) (nk : n ≤ k) (high : C < F k) (lower : ∀ j, 1 ≤ j → j < k → -C ≤ F j)
      (zero : 0 ≤ v k) : 0 < v k := by
    by_contra bad
    obtain ⟨j,jp,le,eq⟩ := mirror k (by omega) (by omega)
    by_cases e : j = k
    · subst j; omega
    have := lower j jp (by omega)
    omega
  have grow (k : ℕ) (nk : n ≤ k) :
      C < F k ∧ 0 < v k ∧ ∀ j, 1 ≤ j → j < k → -C ≤ F j := by
    induction nk with
    | refl =>
      have b : ∀ j, 1 ≤ j → j < n → -C ≤ F j := fun j jp lt => (past j lt jp).1
      exact ⟨by omega,positive n le_rfl (by omega) b (by omega),b⟩
    | @step k nk ih =>
      have eq := move k
      have step := cont k
      have high : C < F (k+1) := by omega
      have lower : ∀ j, 1 ≤ j → j < k+1 → -C ≤ F j := by
        intro j jp lt
        by_cases e : j = k
        · subst j; omega
        exact ih.2.2 j jp (by omega)
      exact ⟨high,positive (k+1) (Nat.le_succ_of_le nk) high lower (by omega),lower⟩
  obtain ⟨k,nk,down⟩ := turn n pos (grow n le_rfl).2.1
  exact (not_lt.mpr down) (grow k nk).2.1

theorem Run.maximum (h : Run d a) (pos : 1 ≤ n) :
    -|energy d a 1| ≤ energy d a n ∧ energy d a n ≤ |energy d a 1| := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have past (j : ℕ) (lt : j < n) (jp : 1 ≤ j) := ih j lt jp
    have back (i : ℕ) : i ≤ B d a i := by unfold B; omega
    have mirror (i : ℕ) (ip : 1 ≤ i) (v : slope d a i = 0) :
        ∃ j, 1 ≤ j ∧ j ≤ i ∧ energy d a i = -energy d a j :=
      ⟨eta a i+1,by omega,h.before ip,h.reflection v⟩
    constructor
    · apply neg_le.mp
      apply no_escape (F := fun k => -energy d a k) (v := fun k => -slope d a k)
        (abs_nonneg _) (neg_le_abs _) _ _ _ _ pos
      · intro j lt jp
        have := past j lt jp
        omega
      · intro k; have := energy_step d a k; omega
      · intro k; have := h.slope_step k; omega
      · intro k kp up
        have := (h.reverse_slope kp).2 (by omega)
        exact ⟨B d a k,back k,by omega⟩
      · intro k kp z
        obtain ⟨j,jp,le,e⟩ := mirror k kp (by omega)
        exact ⟨j,jp,le,by omega⟩
    · exact no_escape (abs_nonneg _) (le_abs_self _) (energy_step d a)
        (fun k => (h.slope_step k).1)
        (fun k kp up => ⟨B d a k,back k,(h.reverse_slope kp).1 up⟩)
        mirror pos past


/-- In the first window only the last d terms contribute. -/
theorem Run.first_lower (h : Run d a) (pos : 1 ≤ t) (le : t ≤ d) :
    t/2 ≤ eta a (t+d) := by
  by_cases e : 1 ≤ t/2
  · apply (h.inverse e _).mpr
    have l := h.initial (show t/2 ≤ d+1 by omega)
    have r := h.shift_bound e
    unfold B
    omega
  · omega

theorem Run.first_upper (h : Run d a) (pos : 1 ≤ t) (le : t ≤ d) :
    3*eta a (t+d) ≤ 2*t-1 := by
  by_cases e : 1 ≤ eta a (t+d)
  · have large := (h.inverse e (t+d)).mp le_rfl
    unfold B at large
    have := h.first_lower e (by omega)
    omega
  · omega

theorem Run.first_mass (h : Run d a) :
    0 ≤ energy d a 1 ∧ energy d a 1 < (d:ℤ)*d + 3*d := by
  have cut : mass d a 1 = ∑ j ∈ range d, (eta a (1+j+d):ℤ) := by
    rw [split_mass]
    have z : (∑ j ∈ range d, (eta a (1+j):ℤ)) = 0 := by
      apply sum_eq_zero
      intro j hj
      have := mem_range.mp hj
      rw [h.initial (by omega),Nat.cast_zero]
    rw [z,zero_add]
  have low : (∑ j ∈ range d, (j:ℤ)) ≤ 2*mass d a 1 := by
    rw [cut,Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    have := mem_range.mp hj
    have lower := h.first_lower (by omega : 1 ≤ 1+j) (by omega)
    omega
  have high : 3*mass d a 1 < ∑ j ∈ range d, (2*(j:ℤ)+1) := by
    rw [cut,Finset.mul_sum]
    apply sum_lt_sum
    · intro j hj
      have := mem_range.mp hj
      have upper := h.first_upper (by omega : 1 ≤ 1+j) (by omega)
      omega
    · refine ⟨0,mem_range.mpr h.hd,?_⟩
      rw [h.initial (show 1+0+d ≤ d+1 by omega)]
      norm_num
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at high
  unfold energy
  rw [Nat.cast_one]
  constructor <;> linarith [triangular d]

/-- A convenient strict form of the reflected bound. -/
theorem Run.mass_bound (h : Run d a) (pos : 1 ≤ n) :
    3 * mass d a n < 3*(d:ℤ)*((n:ℤ)-1)+(d:ℤ)*d := by
  obtain ⟨l,r⟩ := h.first_mass
  have t := (h.maximum pos).2
  rw [abs_of_nonneg l] at t
  have := t.trans_lt r
  unfold energy at this
  linarith

/-- Consecutive values of B differ by at most three. -/
theorem Run.width (h : Run d a) (i t : ℕ) : B d a (i+t) ≤ B d a i+3*t := by
  have l := h.eta_lip i t
  have r := h.eta_lip (i+d) t
  unfold B
  rw [show i+t+d=i+d+t by omega]
  omega

theorem Run.local_growth (h : Run d a) (pos : 1 ≤ eta a n) (t : ℕ) :
    eta a n+t/3 ≤ eta a (n+t) := by
  have l := (h.inverse pos n).mp le_rfl
  have r := h.width (eta a n) (t/3)
  exact (h.inverse (by omega : 1 ≤ eta a n+t/3) _).mpr (by omega)

/-- Complete triples remove the rounding loss. -/
theorem thirds (d : ℕ) :
    (d:ℤ)*((d:ℤ)-3) ≤ 6 * ∑ t ∈ range d, ((t/3:ℕ):ℤ) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases big : 3 ≤ d
    · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le big
      have smaller := ih k (by omega)
      rw [show d=k+3 by omega,sum_range_succ,sum_range_succ,sum_range_succ]
      have t : ((k/3:ℕ):ℤ) + (((k+1)/3:ℕ):ℤ) + (((k+2)/3:ℕ):ℤ) = k := by omega
      rw [show ((k+3:ℕ):ℤ)=(k:ℤ)+3 by omega]
      linarith
    · have pos : 0 ≤ ∑ t ∈ range d, ((t/3:ℕ):ℤ) := sum_nonneg (fun _ _ => by omega)
      have low : (d:ℤ)-3 ≤ 0 := by omega
      exact (mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (d:ℤ)) low).trans (by omega)

/-- Compare the two halves with their left endpoints. -/
theorem Run.mass_lower (h : Run d a) (pos : 1 ≤ eta a k) :
    (d:ℤ)*((eta a k:ℤ)+eta a (k+d)) + 2 * (∑ t ∈ range d, ((t/3:ℕ):ℤ)) ≤
      mass d a k := by
  have pos' := pos.trans (h.eta_mono (show k ≤ k+d by omega))
  rw [split_mass,← sum_add_distrib,← show
    (∑ _j ∈ range d, ((eta a k:ℤ)+eta a (k+d))) =
    (d:ℤ)*((eta a k:ℤ)+eta a (k+d)) by rw [sum_const,card_range,nsmul_eq_mul],
    Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have l := h.local_growth pos j
  have r := h.local_growth pos' j
  rw [show k+j+d=k+d+j by omega]
  omega


theorem Run.sum_lt (h : Run d a) (pos : 1 ≤ k) :
    eta a k + eta a (k+d) < k := by
  by_cases hit : 1 ≤ eta a k
  · have up := h.mass_bound pos
    have low := h.mass_lower hit
    have floorBound := thirds d
    by_contra bad
    have cmp : (d:ℤ)*k ≤ (d:ℤ)*((eta a k:ℤ)+eta a (k+d)) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  · have := h.shift_bound pos
    omega

theorem Run.eta_lower (h : Run d a) (n : ℕ) : n ≤ 2*eta a n+d+1 := by
  have right := h.inverse (by omega : 1 ≤ eta a n+1) n
  have t := h.sum_lt (by omega : 1 ≤ eta a n+1)
  unfold B at right
  omega

/-- Bounds on the signed error of the k-th forbidden value. -/
def deviation (d : ℕ) (a : Stream) (k : ℕ) : ℤ := (hole d a k:ℤ) - 3*k

theorem Run.hole_bounds (h : Run d a) (pos : 1 ≤ k) :
    (((d-1)/2:ℕ):ℤ) ≤ deviation d a k ∧ deviation d a k ≤ (d:ℤ)-1 := by
  have hd := h.hd
  have le := h.sum_lt pos
  have l := h.eta_lower k
  have r := h.eta_lower (k+d)
  rw [deviation,h.hole_eq,B]
  omega

theorem Run.eta_upper (h : Run d a) (pos : 1 ≤ n) : 2*eta a n ≤ n-1 := by
  by_cases hit : 1 ≤ eta a n
  · have t := (h.inverse hit n).mp le_rfl
    have l := (h.hole_bounds hit).1
    rw [deviation,h.hole_eq] at l
    omega
  · omega

theorem Run.error (h : Run d a) (pos : 1 ≤ n) :
    a n + delta a n = (3*n-1)/2 ∧ delta a n ≤ d/2 := by
  have low := h.eta_lower n
  have high := h.eta_upper pos
  have eq := h.split n
  unfold delta
  omega

theorem Run.attained (h : Run d a) : delta a (d+1) = d/2 := by
  have t := h.initial (show d+1 ≤ d+1 from le_rfl)
  have e := h.split (d+1)
  unfold delta
  omega

/-- A single statement in terms of the actual generated sequence:
    both error bounds for all positive indices and sharpness for delta. -/
theorem all_lags (d : ℕ) (hd : 1 ≤ d) :
    let a := (rule d hd).generate
    (∀ k : ℕ, 1 ≤ k →
       (((d-1)/2:ℕ):ℤ) ≤ (a k:ℤ) + a (k+d) - 3*k ∧
       (a k:ℤ) + a (k+d) - 3*k ≤ (d:ℤ)-1) ∧
    (∀ n : ℕ, 1 ≤ n → a n + delta a n = (3*n-1)/2 ∧ delta a n ≤ d/2) ∧
      delta a (d+1) = d/2 := by
  have h := infinite d hd
  refine ⟨?_,fun _ pos => h.error pos,h.attained⟩
  intro k pos
  simpa only [deviation,hole,Nat.cast_add] using h.hole_bounds pos

end Lag

#print axioms Lag.infinite
#print axioms Lag.Run.inverse
#print axioms Lag.Run.reflection
#print axioms Lag.Run.maximum
#print axioms Lag.Run.mass_bound
#print axioms Lag.Run.hole_bounds
#print axioms Lag.Run.error
#print axioms Lag.Run.attained
#print axioms Lag.all_lags

end
end Gaps
