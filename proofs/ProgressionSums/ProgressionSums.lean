/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Arithmetic progressions of positions in a greedy sum.
  S = s+1 is at least three. No coprimality of S and d is assumed.
  This gives a counterexample to part (b) of the conjecture on the
  boundedness of Lambda in Greedy sequences avoiding linear expressions,
  v2.1, Chapter 2, Question 6.
-/
module
public import LagBalance

@[expose] public section
namespace Gaps
open Finset Form
noncomputable section
namespace AP
open Lag (eta)

variable {s d i j k m n t x : ℕ} {a : Stream}

def weight (s d i : ℕ) : ℤ :=
  ∑ j ∈ range s, if i = (s-j)*d-1 then (1:ℤ) else 0

theorem support (hd : 1 ≤ d) (lt : j < s) :
    0 < (s-j)*d ∧ (s-j)*d-1 < s*d := by
  have := Nat.mul_le_mul_right d (Nat.sub_le s j)
  have := Nat.mul_pos (show 0 < s-j by omega) hd
  omega

theorem weighted (s d : ℕ) (hd : 1 ≤ d) (f : ℕ → ℤ) :
    (∑ i ∈ range (s*d), weight s d i * f i) =
      ∑ j ∈ range s, f ((s-j)*d-1) := by
  simp only [weight,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have := (support hd (mem_range.mp hj)).2
  simp [ite_mul,Finset.sum_ite_eq',this]

theorem total (s d : ℕ) (hd : 1 ≤ d) :
    (∑ i ∈ range (s*d), weight s d i) = (s:ℤ) := by
  simpa using weighted s d hd (fun _ => 1)

def rule (s d : ℕ) (hs : 2 ≤ s) (hd : 1 ≤ d) : Form where
  r := s*d
  t := 1
  w := weight s d
  active := by omega
  expanding := by rw [total _ _ hd]; omega

structure Run (s d : ℕ) (a : Stream) : Prop where
  hs : 2 ≤ s
  hd : 1 ≤ d
  good : (rule s d hs hd).Greedy a

def hole (s d : ℕ) (a : Stream) (i : ℕ) := ∑ j ∈ range (s+1), a (i+j*d)
def P (s d : ℕ) := ∑ j ∈ range (s+1), j*d
def row (s d : ℕ) (a : Stream) (i : ℕ) := ∑ j ∈ range (s+1), eta a (i+j*d)
def B (s d : ℕ) (a : Stream) (i : ℕ) := P s d + s*i + row s d a i

theorem rule_sum (hs : 2 ≤ s) (hd : 1 ≤ d) : (rule s d hs hd).S = (s:ℤ)+1 := by
  simp [rule,S,total _ _ hd,add_comm]

theorem offset_eq (hs : 2 ≤ s) (hd : 1 ≤ d) (a : Stream) (n : ℕ) :
    (rule s d hs hd).offset a n =
      ∑ j ∈ range s, (a (n-((s-j)*d-1)):ℤ) :=
  weighted s d hd (fun i => (a (n-i):ℤ))

theorem positive (hs : 2 ≤ s) (hd : 1 ≤ d) (nr : s*d ≤ n)
    (lo : ∀ i, i ≤ n → i ≤ a i) : 0 < (rule s d hs hd).offset a n := by
  rw [offset_eq]
  have sd := Nat.mul_pos (show 0 < s by omega) hd
  have lower := lo (n-(s*d-1)) (by omega)
  have h0 : (0:ℕ) ∈ range s := mem_range.mpr (by omega)
  have incl := single_le_sum (f := fun j => (a (n-((s-j)*d-1)):ℤ))
    (fun j _ => Int.natCast_nonneg _) h0
  simp only [Nat.sub_zero] at incl
  omega

theorem old_eq (hs : 2 ≤ s) (hd : 1 ≤ d) (a : Stream) (i : ℕ) :
    (rule s d hs hd).old a (i+s*d) = (hole s d a i:ℤ) := by
  change 1 * (a (i+s*d):ℤ) + (rule s d hs hd).offset a (i+s*d-1) = _
  rw [one_mul,offset_eq,hole,sum_range_succ,Nat.cast_add,Nat.cast_sum,add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have pos := (support hd hj').1
  rw [Nat.sub_mul] at pos ⊢
  have := Nat.mul_le_mul_right d hj'.le
  rw [show i+s*d-1-(s*d-j*d-1)=i+j*d by omega]

/-- A positive offset makes extension possible at every stage. -/
theorem infinite (s d : ℕ) (hs : 2 ≤ s) (hd : 1 ≤ d) :
    Run s d (rule s d hs hd).generate := by
  classical
  let c := rule s d hs hd
  have init (n : ℕ) (le : n ≤ c.r) : c.generate n = n := by
    cases n with
    | zero => rw [generate]
    | succ n => rw [generate,ite_eq_left (by omega : n < c.r)]
  have ok (n : ℕ) (active : c.r ≤ n) (lo : ∀ i, i ≤ n → i ≤ c.generate i) :
      ∃ x, c.Allowed (past c.generate n) n x := by
    apply (c.can_extend _ _).mpr
    right
    exact ne_of_gt (positive hs hd active (fun i hi => by
      rw [past,ite_eq_left hi]
      exact lo i hi))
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
  refine ⟨hs,hd,init,?_,?_⟩
  · intro n nr
    change c.Allowed c.generate n (c.generate (n+1))
    rw [c.generate_next nr,← past_allowed,pick,dite_eq_left (ok n nr (low n))]
    exact Nat.find_spec _
  · intro n x nr allowed
    change c.generate (n+1) ≤ x
    rw [c.generate_next nr,pick,dite_eq_left (ok n nr (low n))]
    exact Nat.find_min' _ ((past_allowed _ _ _ _).mpr allowed)

theorem Run.zero (h : Run s d a) : a 0 = 0 := h.good.start 0 (Nat.zero_le _)
theorem Run.inc (h : Run s d a) : StrictMono a := h.good.inc
theorem Run.le (h : Run s d a) (n : ℕ) : n ≤ a n := h.good.index_le _
theorem Run.split (h : Run s d a) (n : ℕ) : a n = n + eta a n := by
  have := h.le n
  unfold eta
  omega

theorem Run.last_lt (h : Run s d a) (pos : 1 ≤ i) : a (i+s*d) < hole s d a i := by
  have hs := h.hs
  have l := h.le i
  have lo := single_le_sum (f := fun j => a (i+j*d)) (fun _ _ => Nat.zero_le _)
    (show (0:ℕ) ∈ range s from mem_range.mpr (by omega))
  simp only [zero_mul,add_zero] at lo
  rw [hole,sum_range_succ]
  omega

theorem Run.spacing (h : Run s d a) (lt : i < j) : hole s d a i + 2 ≤ hole s d a j := by
  have hs := h.hs
  have bound : (∑ u ∈ range (s+1), (a (i+u*d) + 1)) ≤ hole s d a j :=
    sum_le_sum (fun u _ => h.inc (show i+u*d < j+u*d by omega))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_one] at bound
  change hole s d a i + (s+1) ≤ _ at bound
  omega

theorem Run.hole_mono (h : Run s d a) : Monotone (hole s d a) := by
  intro i j le
  exact sum_le_sum (fun _ _ => h.inc.monotone (Nat.add_le_add_right le _))

theorem Run.disjoint (h : Run s d a) (pos : 1 ≤ i) (n : ℕ) :
    hole s d a i ≠ a n := by
  intro e
  have l := h.last_lt pos
  have big : i+s*d < n := by
    by_contra fail
    have := h.inc.monotone (show n ≤ i+s*d by omega)
    omega
  have nr : (rule s d h.hs h.hd).r ≤ n-1 := show s*d ≤ n-1 by omega
  apply (h.good.accepts (n-1) nr).2.1
  refine ⟨i+s*d,show s*d+1 ≤ i+s*d by omega,by omega,?_⟩
  rw [old_eq,e,Nat.sub_add_cancel (by omega : 1 ≤ n)]

theorem Run.skip (h : Run s d a) (lo : a n < x) (hi : x < a (n+1)) :
    ∃ i, 1 ≤ i ∧ hole s d a i = x := by
  have nr : s*d ≤ n := by
    by_contra fail
    have t := h.good.start (n+1) (show n+1 ≤ s*d by omega)
    have := h.le n
    omega
  by_contra miss
  apply not_le.mpr hi
  apply h.good.least n x nr
  have above : (x:ℤ) < (rule s d h.hs h.hd).value a n x := by
    change (x:ℤ) < 1 * (x:ℤ) + (rule s d h.hs h.hd).offset a n
    have := positive h.hs h.hd nr (fun i _ => h.le i)
    omega
  refine ⟨lo,?_,ne_of_gt above,?_⟩
  · rintro ⟨j,l,_,e⟩
    change s*d+1 ≤ j at l
    have t := old_eq h.hs h.hd a (j-s*d)
    rw [Nat.sub_add_cancel (by omega : s*d ≤ j),e] at t
    exact miss ⟨j-s*d,by omega,by exact_mod_cast t.symm⟩
  · intro i _ e
    have := h.inc.monotone e
    omega

theorem Run.step (h : Run s d a) (n : ℕ) : a (n+1) ≤ a n + 2 := by
  by_contra wide
  obtain ⟨i,_,l⟩ := h.skip (n := n) (x := a n+1) (by omega) (by omega)
  obtain ⟨j,_,r⟩ := h.skip (n := n) (x := a n+2) (by omega) (by omega)
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have := h.spacing lt; omega
  · subst j; omega
  · have := h.spacing gt; omega

theorem Run.eta_step (h : Run s d a) (n : ℕ) :
    eta a n ≤ eta a (n+1) ∧ eta a (n+1) ≤ eta a n+1 := by
  have := h.step n
  have lo := h.inc (show n < n+1 by omega)
  unfold eta
  omega

theorem Run.eta_mono (h : Run s d a) : Monotone (eta a) :=
  monotone_nat_of_le_succ (fun n => (h.eta_step n).1)

/-- Positive holes form the exact increasing complement. -/
theorem Run.sandwich (h : Run s d a) (n : ℕ) :
    (1 ≤ eta a n → hole s d a (eta a n) < a n) ∧ a n < hole s d a (eta a n+1) := by
  induction n with
  | zero =>
    have z : eta a 0 = 0 := by rw [eta,h.zero]
    rw [z,h.zero,zero_add]
    have := h.last_lt (by omega : 1 ≤ (1:ℕ))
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
          have inc := h.hole_mono (show j ≤ eta a n by omega)
          omega
        · exact eq
        · have := h.spacing gt
          omega
      rw [show eta a (n+1) = j by omega]
      have := h.spacing (show j < j+1 by omega)
      exact ⟨fun _ => by omega,by omega⟩

theorem Run.hole_eq (h : Run s d a) (i : ℕ) : hole s d a i = B s d a i+i := by
  have term (j : ℕ) : a (i+j*d) = (i+j*d) + eta a (i+j*d) := h.split _
  unfold hole B P row
  simp_rw [term]
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  ring

theorem Run.B_inc (h : Run s d a) : StrictMono (B s d a) := by
  intro i j lt
  have hs := h.hs
  have m : row s d a i ≤ row s d a j :=
    sum_le_sum (fun _ _ => h.eta_mono (Nat.add_le_add_right lt.le _))
  have := Nat.mul_lt_mul_of_pos_left lt (show 0 < s by omega)
  unfold B
  omega

theorem Run.B_le (h : Run s d a) (i : ℕ) : P s d + i ≤ B s d a i := by
  have hs := h.hs
  have := Nat.mul_le_mul_right i (show 1 ≤ s by omega)
  rw [one_mul] at this
  unfold B
  omega

/-- B i is the last index with fewer than i holes below its term. -/
theorem Run.inverse (h : Run s d a) (pos : 1 ≤ i) (n : ℕ) :
    i ≤ eta a n ↔ B s d a i < n := by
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

theorem Run.B_index (h : Run s d a) (pos : 1 ≤ i) : eta a (B s d a i)+1 = i := by
  have hi : ¬ i ≤ eta a (B s d a i) := fun e => (lt_irrefl _) ((h.inverse pos _).mp e)
  by_cases e : 1 ≤ i-1
  · have l := (h.inverse e (B s d a i)).mpr (h.B_inc (by omega))
    omega
  · omega

theorem Run.before (h : Run s d a) (pos : 1 ≤ n) : eta a n+1 ≤ n := by
  by_cases lo : 1 ≤ eta a n
  · have := (h.inverse lo n).mp le_rfl
    have le := h.B_le (eta a n)
    omega
  · omega

theorem Run.initial (h : Run s d a) (le : n ≤ P s d) : eta a n = 0 := by
  by_contra fail
  have := (h.inverse (by omega : 1 ≤ eta a n) n).mp le_rfl
  have bound := h.B_le (eta a n)
  omega


/-- The block has S*d entries. 12 is the common integral scale used
    by the maximum principle. -/
def slope (s d : ℕ) (a : Stream) (n : ℕ) : ℤ :=
  (eta a (n+(s+1)*d):ℤ) - eta a n - d

def mass (s d : ℕ) (a : Stream) (n : ℕ) : ℤ :=
  ∑ j ∈ range ((s+1)*d), (eta a (n+j):ℤ)

def energy (s d : ℕ) (a : Stream) (n : ℕ) : ℤ :=
  12 * (mass s d a n - (d:ℤ)*(n-1:ℤ)) +
    6 * (d:ℤ) * ((P s d:ℤ)-((s+1)*d:ℤ)) + 3*(s:ℤ)*d*(d+1:ℤ)

theorem energy_step (s d : ℕ) (a : Stream) (n : ℕ) :
    energy s d a (n+1) = energy s d a n + 12*slope s d a n := by
  have t := Lag.shift_sum (fun x => (eta a x:ℤ)) n ((s+1)*d)
  change mass s d a (n+1) + (eta a n:ℤ) = mass s d a n + eta a (n+(s+1)*d) at t
  unfold energy slope
  rw [Nat.cast_add,Nat.cast_one]
  linarith

theorem Run.slope_step (h : Run s d a) (n : ℕ) :
    slope s d a n-1 ≤ slope s d a (n+1) ∧ slope s d a (n+1) ≤ slope s d a n+1 := by
  have := h.eta_step (n+(s+1)*d)
  have l := h.eta_step n
  unfold slope
  rw [show n+1+(s+1)*d=n+(s+1)*d+1 by omega]
  omega

theorem row_shift (s d : ℕ) (a : Stream) (i : ℕ) :
    row s d a (i+d) + eta a i = row s d a i + eta a (i+(s+1)*d) := by
  let f := fun j : ℕ => eta a (i+j*d)
  have e := (sum_range_succ' f (s+1)).symm.trans (sum_range_succ f (s+1))
  have ef (j : ℕ) : f (j+1) = eta a (i+d+j*d) := by
    unfold f
    rw [show i+(j+1)*d=i+d+j*d by ring]
  simp_rw [ef] at e
  unfold row
  rw [show i+(s+1)*d=i+d+s*d by ring]
  simpa only [f,zero_mul,add_zero] using e

theorem B_shift (s d : ℕ) (a : Stream) (i : ℕ) :
    (B s d a (i+d):ℤ) = (B s d a i:ℤ) + ↑((s+1)*d) + slope s d a i := by
  have e := row_shift s d a i
  unfold B slope
  rw [Nat.mul_add,Nat.add_mul s 1,one_mul]
  rw [Nat.add_mul s 1 d,one_mul] at e
  omega

/-- Moving to B i reverses the sign of every nonzero slope,
    allowing equality on the positive branch. -/
theorem Run.reverse_slope (h : Run s d a) (pos : 1 ≤ i) :
    (0 < slope s d a i → slope s d a (B s d a i) ≤ 0) ∧
    (slope s d a i < 0 → 0 ≤ slope s d a (B s d a i)) := by
  have inverse := h.inverse (show 1 ≤ i+d by omega) (B s d a i + (s+1)*d)
  have base := h.B_index pos
  have shift := B_shift s d a i
  unfold slope at *
  omega


/-- Count a staircase by rows and by columns. A new column opens
    exactly at an index B i. -/
theorem Run.area (h : Run s d a) (n : ℕ) :
    (∑ j ∈ range n, (eta a j:ℤ)) =
      (eta a n:ℤ)*((n:ℤ)-1) - ∑ j ∈ range (eta a n), (B s d a (1+j):ℤ) := by
  induction n with
  | zero =>
    have z := h.initial (Nat.zero_le _)
    simp [z]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    have step := h.eta_step n
    by_cases e : eta a (n+1) = eta a n
    · rw [e]; ring
    · have e' : eta a (n+1) = eta a n + 1 := by omega
      have at_n := h.inverse (by omega : 1 ≤ 1+eta a n) n
      have at_next := h.inverse (by omega : 1 ≤ 1+eta a n) (n+1)
      have eq : B s d a (1+eta a n) = n := by omega
      rw [e',sum_range_succ,eq,Nat.cast_add,Nat.cast_one]
      ring



/-- Split a single block into consecutive subblocks of length d. -/
theorem blocks (f : ℕ → ℤ) (t d n : ℕ) :
    (∑ u ∈ range t, ∑ j ∈ range d, f (n+j+u*d)) =
      ∑ j ∈ range (t*d), f (n+j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih,Nat.succ_mul,sum_range_add]
    congr 1
    exact sum_congr rfl (fun j _ => by rw [show n+j+t*d=n+(t*d+j) by omega])

theorem row_sum (s d : ℕ) (a : Stream) (n : ℕ) :
    (∑ j ∈ range d, (row s d a (n+j):ℤ)) = mass s d a n := by
  simp only [row,Nat.cast_sum]
  rw [sum_comm]
  exact blocks (fun j => (eta a j:ℤ)) (s+1) d n

theorem column_sum (s d : ℕ) (a : Stream) (i : ℕ) :
    (∑ j ∈ range d, (B s d a (1+(i+j)):ℤ)) =
      (d:ℤ)*((P s d:ℤ)+s*(i+1:ℤ)) + (s:ℤ)*(∑ j ∈ range d, (j:ℤ)) +
        mass s d a (i+1) := by
  have term (j : ℕ) : (B s d a (1+(i+j)):ℤ) =
      ((P s d:ℤ)+s*(i+1:ℤ)) + (s:ℤ)*j + row s d a (i+1+j) := by
    rw [B,show 1+(i+j)=i+1+j by omega]
    push_cast
    ring
  simp_rw [term]
  simp only [sum_add_distrib,row_sum,sum_const,card_range,nsmul_eq_mul,mul_sum,mul_add]

/-- At zero slope the d new columns reassemble into one shorter-index
    window. This is where arithmetic spacing of positions enters. -/
theorem Run.reflection (h : Run s d a) (z : slope s d a n = 0) :
    energy s d a n = -energy s d a (eta a n+1) := by
  have bal : eta a (n+(s+1)*d) = eta a n+d := by unfold slope at z; omega
  have next := h.area (n+(s+1)*d)
  rw [sum_range_add,h.area n,bal,sum_range_add,column_sum] at next
  change (eta a n:ℤ)*((n:ℤ)-1) - _ + mass s d a n = _ at next
  unfold energy
  push_cast at next ⊢
  have tr := congrArg (fun z : ℤ => (s:ℤ) * z) (Lag.triangular d)
  linarith

theorem Run.maximum (h : Run s d a) (pos : 1 ≤ n) :
    -|energy s d a 1| ≤ energy s d a n ∧ energy s d a n ≤ |energy s d a 1| := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have past (j : ℕ) (lt : j < n) (jp : 1 ≤ j) := ih j lt jp
    have back (i : ℕ) : i ≤ B s d a i := by have := h.B_le i; omega
    have mirror (i : ℕ) (ip : 1 ≤ i) (v : slope s d a i = 0) :
        ∃ j, 1 ≤ j ∧ j ≤ i ∧ energy s d a i = -energy s d a j :=
      ⟨eta a i+1,by omega,h.before ip,h.reflection v⟩
    constructor
    · apply neg_le.mp
      apply Lag.no_escape (F := fun k => -energy s d a k) (v := fun k => -slope s d a k)
        (abs_nonneg _) (neg_le_abs _) _ _ _ _ pos
      · intro j lt jp
        have := past j lt jp
        omega
      · intro k; have := energy_step s d a k; omega
      · intro k; have := h.slope_step k; omega
      · intro k kp up
        have := (h.reverse_slope kp).2 (by omega)
        exact ⟨B s d a k,back k,by omega⟩
      · intro k kp z
        obtain ⟨j,jp,le,e⟩ := mirror k kp (by omega)
        exact ⟨j,jp,le,by omega⟩
    · exact Lag.no_escape (abs_nonneg _) (le_abs_self _) (energy_step s d a)
        (fun k => (h.slope_step k).1)
        (fun k kp up => ⟨B s d a k,back k,(h.reverse_slope kp).1 up⟩)
        mirror pos past


theorem P_eq (s d : ℕ) : 2*(P s d:ℤ) = (s+1:ℤ)*s*d := by
  have tr := Lag.triangular (s+1)
  rw [P,← Finset.sum_mul]
  push_cast at tr ⊢
  have t := congrArg (fun z : ℤ => z * d) tr
  linarith

theorem P_large (hs : 2 ≤ s) (d : ℕ) : (s+1)*d ≤ P s d := by
  have ht : (2:ℤ) ≤ s := by omega
  have step := mul_le_mul_of_nonneg_left ht (show 0 ≤ (s+1:ℤ)*d by positivity)
  have v : (s+1:ℤ)*d ≤ P s d := by linarith [P_eq s d]
  exact_mod_cast v

theorem Run.first_mass (h : Run s d a) : mass s d a 1 = 0 := by
  apply sum_eq_zero
  intro j hj
  have lt := mem_range.mp hj
  have := P_large h.hs d
  rw [h.initial (by omega : 1+j ≤ P s d),Nat.cast_zero]

theorem Run.mass_bound (h : Run s d a) (pos : 1 ≤ n) :
    mass s d a n ≤ (d:ℤ)*(n-1:ℤ) := by
  have le := P_large h.hs d
  have lg : 0 ≤ (P s d:ℤ) - (s+1:ℤ)*d := sub_nonneg.mpr (by exact_mod_cast le)
  have start : 0 ≤ energy s d a 1 := by
    rw [energy,h.first_mass,Nat.cast_one,sub_self,mul_zero,sub_zero,mul_zero,zero_add]
    positivity
  have max := (h.maximum pos).2
  rw [abs_of_nonneg start,energy,energy,h.first_mass,Nat.cast_one] at max
  linarith

theorem Run.row_mono (h : Run s d a) : Monotone (row s d a) := by
  intro i j le
  exact sum_le_sum (fun _ _ => h.eta_mono (Nat.add_le_add_right le _))

/-- The left endpoints of the d-blocks never exceed the block average. -/
theorem Run.row_lt (h : Run s d a) (pos : 1 ≤ k) : row s d a k < k := by
  have comp : (∑ _j ∈ range d, (row s d a k:ℤ)) ≤ mass s d a k := by
    rw [← row_sum]
    exact sum_le_sum (fun j _ => Int.ofNat_le.mpr (h.row_mono (Nat.le_add_right _ _)))
  rw [sum_const,card_range,nsmul_eq_mul] at comp
  have hd : (0:ℤ) < d := by have := h.hd; omega
  have le := le_of_mul_le_mul_left (comp.trans (h.mass_bound pos)) hd
  omega

theorem Run.index_bound (h : Run s d a) (n : ℕ) :
    n+1 ≤ (s+1)*eta a n + (s+1) + P s d := by
  have upper := h.row_lt (by omega : 1 ≤ eta a n+1)
  have inv := h.inverse (by omega : 1 ≤ eta a n+1) n
  unfold B at inv
  rw [Nat.mul_add,mul_one] at inv
  rw [Nat.add_mul,one_mul]
  omega


def deviation (s d : ℕ) (a : Stream) (k : ℕ) : ℤ := (hole s d a k:ℤ)-(s+2:ℤ)*k

theorem Run.dev_eq (h : Run s d a) (k : ℕ) :
    deviation s d a k = (P s d:ℤ) + row s d a k - k := by
  rw [deviation,h.hole_eq,B]
  push_cast
  ring

theorem Run.dev_bounds (h : Run s d a) (pos : 1 ≤ k) :
    (s:ℤ)*(d-2:ℤ) ≤ 2*deviation s d a k ∧ deviation s d a k ≤ (P s d:ℤ)-1 := by
  rw [h.dev_eq]
  constructor
  · have sum : (∑ j ∈ range (s+1), (k+j*d+1)) ≤
        ∑ j ∈ range (s+1), ((s+1)*eta a (k+j*d) + (s+1) + P s d) :=
      sum_le_sum (fun _ _ => h.index_bound _)
    have ineq : (s+1)*k + P s d + (s+1) ≤
        (s+1)*row s d a k + (s+1)*(s+1) + (s+1)*P s d := by
      simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,
        mul_one,← Finset.mul_sum] at sum
      exact sum
    have eq : ((s:ℤ)+1)*k + P s d + (s+1:ℤ) ≤
        (s+1:ℤ)*row s d a k+(s+1:ℤ)*(s+1:ℤ)+(s+1:ℤ)*P s d := by exact_mod_cast ineq
    apply le_of_mul_le_mul_left _ (show 0 < (s+1:ℤ) by positivity)
    linarith [P_eq s d]
  · have := h.row_lt pos
    omega

theorem Run.sharp_upper (h : Run s d a) :
    deviation s d a 1 = (P s d:ℤ)-1 := by
  have := h.row_lt (by omega : 1 ≤ (1:ℕ))
  rw [h.dev_eq]
  omega


theorem floor_stair (s t : ℕ) :
    (∑ j ∈ range (s+1), (t+j)/(s+1)) = t := by
  induction t with
  | zero =>
    apply sum_eq_zero
    intro j hj
    rw [zero_add,Nat.div_eq_of_lt (mem_range.mp hj)]
  | succ t ih =>
    have e := Lag.shift_sum (fun x => ((x/(s+1):ℕ):ℤ)) t (s+1)
    have next : (t+(s+1))/(s+1) = t/(s+1)+1 := Nat.add_div_right _ (by omega)
    have eq : (∑ j ∈ range (s+1), (t+1+j)/(s+1)) + t/(s+1) =
        (∑ j ∈ range (s+1), (t+j)/(s+1)) + (t+(s+1))/(s+1) := by exact_mod_cast e
    rw [ih,next] at eq
    omega

theorem Run.div_lower (h : Run s d a) (n : ℕ) :
    (n-P s d)/(s+1) ≤ eta a n := by
  have := h.index_bound n
  rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < s+1)]
  omega

theorem Run.nonneg (h : Run s d a) (k : ℕ) : 0 ≤ deviation s d a k := by
  rw [h.dev_eq]
  by_cases le : k ≤ P s d
  · omega
  have lower : k-P s d ≤ row s d a k := by
    rw [← floor_stair s (k-P s d)]
    apply sum_le_sum
    intro j _
    have jd := Nat.mul_le_mul_left j h.hd
    rw [mul_one] at jd
    exact (Nat.div_le_div_right (by omega : k-P s d+j ≤ k+j*d-P s d)).trans
      (h.div_lower (k+j*d))
  omega

def benchmark (s n : ℕ) := n + (n-1)/(s+1)

theorem Run.term_bounds (h : Run s d a) (pos : 1 ≤ n) :
    n + (n-P s d)/(s+1) ≤ a n ∧ a n ≤ benchmark s n := by
  have upper : (s+1)*eta a n < n := by
    by_cases q : 1 ≤ eta a n
    · have lt := (h.inverse q n).mp le_rfl
      have non := h.nonneg (eta a n)
      rw [h.dev_eq] at non
      unfold B at lt
      rw [Nat.add_mul,one_mul]
      omega
    · rw [show eta a n = 0 by omega,mul_zero]; exact pos
  rw [h.split,benchmark]
  exact ⟨Nat.add_le_add_left (h.div_lower n) n,
    Nat.add_le_add_left ((Nat.le_div_iff_mul_le (by omega : 0 < s+1)).mpr
      (by rw [Nat.mul_comm]; omega)) n⟩


/-- Every rule here admits an infinite greedy run, and the bounds hold
    for any run. Neither statement needs a residue hypothesis. -/
theorem all_progressions (s d : ℕ) (hs : 2 ≤ s) (hd : 1 ≤ d) :
    (∃ a, Run s d a) ∧
    ∀ a, Run s d a → ∀ k, 1 ≤ k →
      (0 ≤ deviation s d a k ∧ (s:ℤ)*(d-2:ℤ) ≤ 2*deviation s d a k ∧
        deviation s d a k ≤ (P s d:ℤ)-1) ∧
      (k+(k-P s d)/(s+1) ≤ a k ∧ a k ≤ benchmark s k) := by
  exact ⟨⟨_,infinite s d hs hd⟩,fun _ h k hk =>
    ⟨⟨h.nonneg k,h.dev_bounds hk⟩,h.term_bounds hk⟩⟩

def Complete (s d : ℕ) : Prop :=
  ∀ r, r < s+1 → ∃ j, j < s+1 ∧ j*d % (s+1) = r

theorem incomplete (s : ℕ) (hs : 2 ≤ s) : ¬Complete s (s+1) := by
  intro h
  obtain ⟨j,_,ne⟩ := h 1 (by omega)
  simp at ne

/-- Offsets 0, 3, 6 are all zero modulo 3, yet the error is bounded
    at every positive index of the infinite sequence. -/
theorem counterexample :
    ¬Complete 2 3 ∧ ∃ a, Run 2 3 a ∧ ∀ k, 1 ≤ k →
      1 ≤ (a k:ℤ) + a (k+3) + a (k+6) - 4*k ∧
      (a k:ℤ) + a (k+3) + a (k+6) - 4*k ≤ 8 := by
  have run := infinite 2 3 (by omega) (by omega)
  refine ⟨incomplete 2 (by omega),_,run,?_⟩
  intro k pos
  have b := run.dev_bounds pos
  norm_num [deviation,hole,P,sum_range_succ] at b
  omega

end AP

#print axioms AP.infinite
#print axioms AP.old_eq
#print axioms AP.Run.inverse
#print axioms AP.Run.reflection
#print axioms AP.Run.maximum
#print axioms AP.Run.dev_bounds
#print axioms AP.Run.sharp_upper
#print axioms AP.all_progressions
#print axioms AP.incomplete
#print axioms AP.counterexample

end
end Gaps
