/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The signed pair (p+1,-p), p positive. Every greedy gap word is
  periodic from the start, and the largest gap is exactly p+1.
  The proof uses a reversible transformation on compositions of p.
  The sequence starts at index zero, with a 0 = 1.
-/
module
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Backward
noncomputable section
abbrev Stream := ℕ → ℕ
variable {a : Stream} {p d i j n m k q s t : ℕ}

def gap (a : Stream) (i : ℕ) := a (i+1)-a i

/-- Form evaluated on the old last term x and a trial y. -/
def form (p x y : ℕ) : ℤ := ((p:ℤ)+1)*x - (p:ℤ)*y

def Allowed (p : ℕ) (a : Stream) (n d : ℕ) : Prop :=
  0 < d ∧ (∀ j, j < n → form p (a j) (a (j+1)) ≠ (a n:ℤ)+d) ∧
    form p (a n) (a n+d) ≠ (a n:ℤ)+d ∧
    ∀ i, i ≤ n → form p (a n) (a n+d) ≠ (a i:ℤ)

def Free (p : ℕ) (a : Stream) (n d : ℕ) :=
  0 < d ∧ ∀ i, i ≤ n → a i + p*d ≠ a n

structure Run (p : ℕ) (a : Stream) : Prop where
  hp : 0 < p
  start : a 0 = 1
  inc : StrictMono a
  clear : ∀ n, Free p a n (gap a n)
  first : ∀ n d, Free p a n d → gap a n ≤ d

theorem form_eq (p x d : ℕ) : form p x (x+d) = (x:ℤ) - ↑(p*d) := by
  unfold form
  push_cast
  ring

theorem allowed_iff (hp : 0 < p) (inc : StrictMono a) (n d : ℕ) :
    Allowed p a n d ↔ Free p a n d := by
  unfold Allowed Free
  rw [form_eq]
  constructor
  · rintro ⟨hd,_,_,test⟩
    exact ⟨hd,fun i le => by have := test i le; omega⟩
  · rintro ⟨hd,test⟩
    refine ⟨hd,?_,by omega,fun i le => by have := test i le; omega⟩
    intro j lt
    have incj := inc (show j < j+1 by omega)
    have below := inc lt
    have product := Nat.mul_pos hp (show 0 < a (j+1)-a j by omega)
    have eq := form_eq p (a j) (a (j+1)-a j)
    rw [Nat.add_sub_of_le incj.le] at eq
    omega

theorem can (hp : 0 < p) (a : Stream) (n : ℕ) : ∃ d, Free p a n d := by
  refine ⟨a n+1,by omega,?_⟩
  have := Nat.mul_le_mul_right (a n+1) (show 1 ≤ p from hp)
  rw [one_mul] at this
  intro i _
  omega

open Classical in
def chooseGap (hp : 0 < p) (a : Stream) (n : ℕ) := Nat.find (can hp a n)

def build (hp : 0 < p) (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | n+1 => build hp n + chooseGap hp (fun i => if _hi : i ≤ n then build hp i else 0) n
termination_by k

theorem infinite (hp : 0 < p) : Run p (build hp) := by
  classical
  let past (n i : ℕ) := if i ≤ n then build hp i else 0
  have past_eq (n d : ℕ) : Free p (past n) n d ↔ Free p (build hp) n d := by
    unfold Free
    constructor <;> rintro ⟨hd,ok⟩ <;> refine ⟨hd,?_⟩ <;>
      intro i hi <;> simpa [past,hi] using ok i hi
  have step (n : ℕ) : build hp (n+1) = build hp n + chooseGap hp (past n) n := by
    rw [build]
    rfl
  have delta (n : ℕ) : gap (build hp) n = chooseGap hp (past n) n := by
    rw [gap,step,Nat.add_sub_cancel_left]
  have ok (n : ℕ) : Free p (build hp) n (gap (build hp) n) := by
    rw [delta,← past_eq,chooseGap]
    exact Nat.find_spec _
  refine ⟨hp,by rw [build],?_,ok,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    have := (ok n).1
    unfold gap at this
    omega
  · intro n d free
    rw [delta,chooseGap]
    exact Nat.find_min' _ ((past_eq n d).mpr free)

theorem Run.add (h : Run p a) (n : ℕ) : a n + gap a n = a (n+1) :=
  Nat.add_sub_of_le (h.inc (Nat.lt_succ_self _)).le

theorem Run.blocked (h : Run p a) (pos : 0 < d) (sm : d < gap a n) :
    ∃ i, i ≤ n ∧ a i+p*d = a n := by
  by_contra ne
  exact not_le.mpr sm (h.first _ _ ⟨pos,fun i hi e => ne ⟨i,hi,e⟩⟩)

theorem Run.off (h : Run p a) (miss : ∀ i, a i + p ≠ a n) : gap a n = 1 := by
  have le := h.first n 1 ⟨by omega,fun i _ => by simpa using miss i⟩
  have := (h.clear n).1
  omega

/-- A single test at distance p retrieves a complete past gap. -/
theorem Run.link (h : Run p a) (hit : a i + p = a n) :
    gap a n = gap a i + 1 := by
  have hp := h.hp
  have lt : i < n := h.inc.lt_iff_lt.mp (by omega)
  have hi := (h.clear n).1
  have gt : 1 < gap a n := by
    have ne := (h.clear n).2 i lt.le
    by_contra fail
    rw [show gap a n=1 by omega,mul_one] at ne
    exact ne hit
  apply le_antisymm
  · by_contra fail
    obtain ⟨j,_,eq⟩ := h.blocked (by omega : 0 < gap a i+1) (by omega : gap a i+1 < gap a n)
    rw [Nat.mul_add,mul_one] at eq
    have le : j ≤ i := h.inc.le_iff_le.mp (by omega)
    exact (h.clear i).2 j le (by omega)
  · by_contra fail
    obtain ⟨j,le,eq⟩ := h.blocked (by omega : 0 < gap a n-1)
      (by omega : gap a n-1 < gap a i)
    rw [Nat.mul_sub,mul_one] at eq
    have ge := Nat.mul_le_mul_left p (show 1 ≤ gap a n by omega)
    rw [mul_one] at ge
    exact (h.clear n).2 j (le.trans lt.le) (by omega)

theorem Run.bound (h : Run p a) (n : ℕ) : gap a n ≤ p+1 := by
  by_cases first : 1 < gap a n
  · obtain ⟨i,_,e⟩ := h.blocked (by omega) first
    rw [mul_one] at e
    have hp := h.hp
    have lt : i < n := h.inc.lt_iff_lt.mp (by omega)
    have le := h.inc.monotone (show i+1 ≤ n by omega)
    have := h.add i
    rw [h.link e]
    omega
  · omega


/-- Read a consecutive word of gaps starting at i. -/
def Reads (a : Stream) (i : ℕ) : List ℕ → Prop
  | [] => True
  | d :: w => gap a i = d ∧ Reads a (i+1) w

variable {w u v : List ℕ} {x y r b : ℕ}

theorem Reads.join (l : Reads a i u) (r : Reads a (i+u.length) v) :
    Reads a i (u ++ v) := by
  induction u generalizing i with
  | nil => simpa using r
  | cons x u ih =>
    rw [Reads] at l
    rw [List.cons_append,Reads]
    refine ⟨l.1,ih l.2 ?_⟩
    rw [List.length_cons,show i+(u.length+1)=i+1+u.length by omega] at r
    exact r

theorem Reads.span (h : Run p a) (l : Reads a i w) :
    a (i+w.length) = a i+w.sum := by
  induction w generalizing i with
  | nil => simp
  | cons x w ih =>
    rw [Reads] at l
    rw [List.length_cons,List.sum_cons,show i+(w.length+1)=i+1+w.length by omega,
      ih l.2,← h.add i,l.1,Nat.add_assoc]

/-- On a stretch without a predecessor at distance p every step is one. -/
theorem Run.ones (h : Run p a) (free : ∀ t < r, ∀ j, a j+p ≠ a i+t) :
    Reads a i (List.replicate r 1) := by
  induction r generalizing i with
  | zero => simp [Reads]
  | succ r ih =>
    have g : gap a i = 1 := h.off (by simpa using free 0 (by omega))
    rw [List.replicate_succ,Reads]
    refine ⟨g,ih ?_⟩
    intro t lt j
    have := free (t+1) (by omega) j
    rw [← h.add i,g]
    omega

theorem Run.initial (h : Run p a) : Reads a 0 (List.replicate p 1) := by
  apply h.ones
  intro t lt j
  have := h.inc.monotone (Nat.zero_le j)
  omega

/-- A gap of length b between earlier terms forces b-1 unit gaps
    just after the translate of its left endpoint. -/
theorem Run.between (h : Run p a) (e : a n = a i+p+1)
    (g : gap a i = b) : Reads a n (List.replicate (b-1) 1) := by
  apply h.ones
  intro t lt j
  have := h.add i
  by_cases hi : j ≤ i
  · have le := h.inc.monotone hi
    omega
  · have le := h.inc.monotone (show i+1 ≤ j by omega)
    omega

def Positive (w : List ℕ) := ∀ x ∈ w, 0 < x
def states (p : ℕ) (a : Stream) : Set (List ℕ) :=
  {w | Positive w ∧ w.sum = p ∧ ∃ i, Reads a i w}

def turn (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | [_] => List.replicate p 1
  | x :: y :: tail => tail ++ ((x+1) :: List.replicate (y-1) 1)

theorem ones_sum (n : ℕ) : (List.replicate n (1:ℕ)).sum = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,add_comm]

theorem Run.start_mem (h : Run p a) : List.replicate p 1 ∈ states p a := by
  refine ⟨?_,ones_sum _,0,h.initial⟩
  intro d hd
  have := (List.mem_replicate.mp hd).2
  omega


/-- Finiteness follows from removing a positive first part. -/
theorem parts_finite (p : ℕ) : {w : List ℕ | Positive w ∧ w.sum ≤ p}.Finite := by
  induction p with
  | zero =>
    apply (Set.finite_singleton ([] : List ℕ)).subset
    rintro (_ | ⟨x,u⟩) ⟨pos,le⟩
    · exact rfl
    · have := pos x (by simp)
      rw [List.sum_cons] at le
      omega
  | succ p ih =>
    let A := {w : List ℕ | Positive w ∧ w.sum ≤ p}
    let I := (Finset.range (p+2) : Set ℕ)
    have finI : I.Finite := Finset.finite_toSet _
    have fin : (⋃ x ∈ I, (List.cons x) '' A).Finite :=
      finI.biUnion (fun x _ => ih.image (List.cons x))
    apply (fin.insert []).subset
    rintro (_ | ⟨x,u⟩) ⟨pos,le⟩
    · exact Set.mem_insert _ _
    · have := pos x (by simp)
      rw [List.sum_cons] at le
      apply Set.mem_insert_of_mem
      apply Set.mem_biUnion (show x ∈ I by exact Finset.mem_range.mpr (by omega))
      exact ⟨u,⟨fun z hz => pos z (by simp [hz]),by omega⟩,rfl⟩

theorem states_finite (p : ℕ) (a : Stream) : (states p a).Finite :=
  (parts_finite p).subset (fun _ e => ⟨e.1,e.2.1.le⟩)

/-- Rotate a composition at a full window. The next window starts
    two gaps later, with b-1 ones appended after the new gap x+1. -/
theorem Run.rotate (h : Run p a) (at_i : Reads a i (x :: y :: w))
    (full : (x :: y :: w).sum = p) : Reads a (i+2) (turn p (x :: y :: w)) := by
  let n := i+2+w.length
  have en := at_i.span h
  rw [full,List.length_cons,List.length_cons,
    show i+(w.length+1+1)=n by unfold n; omega] at en
  rw [Reads,Reads] at at_i
  have g : gap a n = x+1 := by rw [h.link en.symm,at_i.1]
  have atnext : a (n+1) = a (i+1)+p+1 := by
    rw [← h.add n,g,en,← h.add i,at_i.1]
    omega
  rw [turn]
  apply Reads.join at_i.2.2
  rw [Reads]
  exact ⟨g,h.between atnext at_i.2.1⟩

theorem Run.closed (h : Run p a) : Set.MapsTo (turn p) (states p a) (states p a) := by
  rintro (_ | ⟨x,_ | ⟨y,w⟩⟩) ⟨pos,eq,i,at_i⟩
  · have := h.hp
    simp at eq
    omega
  · exact h.start_mem
  · have py := pos y (by simp)
    refine ⟨?_,?_,i+2,h.rotate at_i eq⟩
    · intro d hd
      rw [turn,List.mem_append,List.mem_cons] at hd
      rcases hd with old | now | one
      · exact pos d (by simp [old])
      · omega
      · have := (List.mem_replicate.mp one).2
        omega
    · rw [turn,List.sum_append,List.sum_cons,ones_sum]
      rw [List.sum_cons,List.sum_cons] at eq
      omega


/-- Scan the image from the right. Its trailing ones and final part
    greater than one recover the two parts removed by the turn. -/
def decode (z : ℕ) : List ℕ → List ℕ
  | [] => [z]
  | x :: tail => if x = 1 then decode (z+1) tail else (x-1) :: (z+1) :: tail.reverse

theorem decode_strip (z t : ℕ) (w : List ℕ) :
    decode z (List.replicate t 1 ++ w) = decode (z+t) w := by
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ,List.cons_append,decode,ite_eq_left rfl,ih]
    rw [show z+1+t=z+(t+1) by omega]

theorem all_ones (p : ℕ) : decode 0 (List.replicate p 1) = [p] := by
  simpa only [List.append_nil,zero_add,decode] using decode_strip 0 p []

theorem recover (hp : 0 < p) (e : w ∈ states p a) :
    decode 0 (turn p w).reverse = w := by
  obtain ⟨pos,eq,_⟩ := e
  match w with
  | [] => simp at eq; omega
  | [x] =>
    simp at eq
    rw [turn,List.reverse_replicate,all_ones,eq]
  | x :: y :: tail =>
    have hx := pos x (by simp)
    have hy := pos y (by simp)
    rw [turn,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc,
      decode_strip,List.singleton_append,decode,ite_eq_right (by omega : x+1 ≠ 1),
      List.reverse_reverse,show x+1-1=x by omega,show 0+(y-1)+1=y by omega]

theorem Run.bijective (h : Run p a) :
    Set.BijOn (turn p) (states p a) (states p a) := by
  apply ((states_finite p a).injOn_iff_bijOn_of_mapsTo h.closed).mp
  intro u hu v hv e
  rw [← recover h.hp hu,← recover h.hp hv,e]

theorem Run.attained (h : Run p a) : ∃ n, gap a n = p+1 := by
  obtain ⟨w,hw,eq⟩ := h.bijective.surjOn h.start_mem
  have recov := recover h.hp hw
  rw [eq,List.reverse_replicate,all_ones] at recov
  rw [← recov] at hw
  obtain ⟨i,at_i⟩ := hw.2.2
  rw [Reads] at at_i
  have hit : a i + p = a (i+1) := by rw [← h.add i,at_i.1]
  exact ⟨i+1,by rw [h.link hit,at_i.1]⟩


/-- A gap p+1 clears the memory: even the newest old term is now
    too far back to block the first trial, and the link rule restarts. -/
theorem Run.restart (h : Run p a) (last : gap a j = p+1) :
    ∀ n, gap a (j+1+n) = gap a n := by
  have sep : a (j+1) = a j+p+1 := by rw [← h.add j,last,add_assoc]
  have fresh (k : ℕ) (hk : k < j+1) : a k+p < a (j+1) := by
    have := h.inc.monotone (show k ≤ j by omega)
    omega
  have both (n : ℕ) :
      a (j+1+n)+1 = a (j+1)+a n ∧ gap a (j+1+n) = gap a n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have pos : a (j+1+n)+1 = a (j+1)+a n := by
        cases n with
        | zero => rw [add_zero,h.start]
        | succ n =>
          have hp := ih n (by omega)
          have g := h.add n
          have g' := h.add (j+1+n)
          rw [show j+1+n.succ=j+1+n+1 by omega]
          omega
      refine ⟨pos,?_⟩
      have hp := h.hp
      by_cases old : ∃ i, a i+p = a n
      · obtain ⟨i,eq⟩ := old
        have prev := ih i (h.inc.lt_iff_lt.mp (by omega))
        have hit : a (j+1+i)+p = a (j+1+n) := by omega
        rw [h.link hit,h.link eq,prev.2]
      · have off : ∀ i, a i+p ≠ a n := fun i e => old ⟨i,e⟩
        rw [h.off off]
        apply h.off
        intro i hit
        have lt : i < j+1+n := h.inc.lt_iff_lt.mp (by omega)
        by_cases low : i < j+1
        · have := fresh i low
          have le := h.inc.monotone (show j+1 ≤ j+1+n by omega)
          omega
        · let k := i-(j+1)
          have rt : j+1+k=i := by unfold k; omega
          have eq := (ih k (by omega)).1
          rw [rt] at eq
          exact off k (by omega)
  exact fun n => (both n).2

def Period (a : Stream) (q : ℕ) := ∀ n, gap a (q+n) = gap a n

theorem Run.translate (h : Run p a) (per : Period a q) (n : ℕ) :
    a (n+q) = a n + (a q-1) := by
  induction n with
  | zero =>
    have := h.inc.monotone (Nat.zero_le q)
    rw [zero_add]
    have := h.start
    omega
  | succ n ih =>
    rw [show n.succ+q=n+q+1 by omega,← h.add (n+q),add_comm n q,per,add_comm q n]
    rw [show a n.succ = a n + gap a n from (h.add n).symm]
    omega


/-- Every positive period ends exactly with a maximal gap. -/
theorem Run.period_iff_max (h : Run p a) (j : ℕ) :
    Period a (j+1) ↔ gap a j = p+1 := by
  refine ⟨?_,h.restart⟩
  intro per
  obtain ⟨i,eq⟩ := h.attained
  rw [← h.restart eq j,show i+1+j=j+1+i by omega,per i,eq]

def orbit (p : ℕ) : ℕ → List ℕ
  | 0 => List.replicate p 1
  | n+1 => turn p (orbit p n)

def weight (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 2*p+1
  | x :: y :: _ => x+y

def distance (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => distance p n + weight p (orbit p n)

theorem Run.single (h : Run p a) (g : gap a i = p) : gap a (i+1) = p+1 := by
  rw [h.link (show a i + p = a (i+1) by rw [← h.add i,g]),g]

theorem Run.next_read (h : Run p a) (l : Reads a i w) (full : w.sum = p) :
    Reads a (i+2) (turn p w) := by
  match w with
  | [] =>
    have := h.hp
    simp at full
    omega
  | [x] =>
    simp at full
    rw [Reads,full] at l
    have g := h.single l.1
    have eq : a (i+2) = a (i+1)+p+1 := by rw [← h.add (i+1),g,add_assoc]
    exact h.between eq g
  | _ :: _ :: _ => exact h.rotate l full

theorem Run.aligned (h : Run p a) (k : ℕ) :
    orbit p k ∈ states p a ∧ Reads a (2*k) (orbit p k) := by
  induction k with
  | zero => exact ⟨h.start_mem,h.initial⟩
  | succ k ih =>
    rw [orbit,Nat.mul_succ]
    exact ⟨h.closed ih.1,h.next_read ih.2 ih.1.2.1⟩

theorem Run.pair (h : Run p a) (k : ℕ) :
    gap a (2*k) ≤ p ∧ (gap a (2*k+1) = p+1 ↔ orbit p k = [p]) ∧
    gap a (2*k)+gap a (2*k+1) = weight p (orbit p k) := by
  obtain ⟨mem,read⟩ := h.aligned k
  have eq := mem.2.1
  have hp := h.hp
  match e : orbit p k with
  | [] => rw [e] at eq; simp at eq; omega
  | [x] =>
    rw [e] at eq read
    simp at eq
    rw [Reads,eq] at read
    rw [eq,weight,h.single read.1,read.1]
    exact ⟨le_rfl,iff_of_true rfl rfl,by omega⟩
  | x :: y :: u =>
    rw [e] at eq read
    rw [List.sum_cons,List.sum_cons] at eq
    rw [Reads,Reads] at read
    rw [weight,read.1,read.2.1]
    exact ⟨by omega,iff_of_false (by omega) (by simp),rfl⟩


theorem Run.travel (h : Run p a) (k : ℕ) : a (2*k) = 1 + distance p k := by
  induction k with
  | zero => exact h.start
  | succ k ih =>
    have first := h.add (2*k)
    have second := h.add (2*k+1)
    rw [show 2*k+1+1=2*k+2 by omega] at second
    rw [distance,Nat.mul_succ,← (h.pair k).2.2]
    omega

theorem Run.back (h : Run p a) (k : ℕ) :
    orbit p (k+1) = List.replicate p 1 ↔ orbit p k = [p] := by
  constructor
  · intro eq
    have recov := recover h.hp (h.aligned k).1
    rw [orbit] at eq
    rw [eq,List.reverse_replicate,all_ones] at recov
    exact recov.symm
  · intro eq
    rw [orbit,eq,turn]

theorem Run.period_formula (h : Run p a) (t : ℕ) :
    Period a t ↔ ∃ k, t = 2*k ∧ orbit p k = List.replicate p 1 := by
  cases t with
  | zero =>
    exact iff_of_true (fun n => by rw [zero_add]) ⟨0,rfl,rfl⟩
  | succ j =>
    rw [h.period_iff_max]
    constructor
    · intro last
      let k := j/2
      have g := h.pair k
      have e : j = 2*k+1 := by
        by_contra fail
        have same : j=2*k := by unfold k at *; omega
        rw [same] at last
        omega
      rw [e] at last
      exact ⟨k+1,by omega,(h.back k).mpr (g.2.1.mp last)⟩
    · rintro ⟨_ | k,e,eq⟩
      · omega
      · rw [show j=2*k+1 by omega]
        exact (h.pair k).2.1.mpr ((h.back k).mp eq)

theorem Run.returns (h : Run p a) :
    ∃ k, 0 < k ∧ orbit p k = List.replicate p 1 := by
  obtain ⟨j,eq⟩ := h.attained
  obtain ⟨k,ke,ret⟩ := (h.period_formula (j+1)).mp (h.restart eq)
  exact ⟨k,by omega,ret⟩

open Classical in
def cycle (p : ℕ) (hp : 0 < p) : ℕ :=
  Nat.find ((infinite hp).returns)

/-- The primitive gap period is twice the return time. The translation
    of the terms is the weight summed on that single orbit. -/
theorem Run.primitive (h : Run p a) :
    let r := cycle p h.hp
    0 < r ∧ orbit p r = List.replicate p 1 ∧ Period a (2*r) ∧
    (∀ n, a (n+2*r) = a n + distance p r) ∧
    ∀ t, 0 < t → Period a t → 2*r ≤ t := by
  classical
  let r := cycle p h.hp
  have spec : 0 < r ∧ orbit p r = List.replicate p 1 :=
    Nat.find_spec (infinite h.hp).returns
  have per := (h.period_formula (2*r)).mpr ⟨r,rfl,spec.2⟩
  refine ⟨spec.1,spec.2,per,?_,?_⟩
  · intro n
    have eq := h.translate per n
    rw [h.travel] at eq
    change a (n+2*r) = a n+distance p r
    omega
  · intro t pos per'
    obtain ⟨k,e,ret⟩ := (h.period_formula t).mp per'
    have le : r ≤ k := Nat.find_min' (infinite h.hp).returns ⟨by omega,ret⟩
    change 2*r ≤ t
    omega


/-- Original greedy rules, using increments d rather than absolute trials. -/
def Greedy (p : ℕ) (a : Stream) : Prop :=
  a 0 = 1 ∧ StrictMono a ∧ (∀ n, Allowed p a n (gap a n)) ∧
    ∀ n d, Allowed p a n d → gap a n ≤ d

theorem greedy_iff (hp : 0 < p) : Greedy p a ↔ Run p a := by
  constructor
  · rintro ⟨start,inc,ok,first⟩
    exact ⟨hp,start,inc,fun n => (allowed_iff hp inc n _).mp (ok n),
      fun n d u => first n d ((allowed_iff hp inc n d).mpr u)⟩
  · intro h
    exact ⟨h.start,h.inc,fun n => (allowed_iff hp h.inc n _).mpr (h.clear n),
      fun n d u => h.first n d ((allowed_iff hp h.inc n d).mp u)⟩

theorem backward_pairs (p : ℕ) (hp : 0 < p) :
    (∃ a, Greedy p a) ∧ ∀ a, Greedy p a →
      (∀ n, gap a n ≤ p+1) ∧ (∃ n, gap a n = p+1) ∧
      0 < cycle p hp ∧ Period a (2*cycle p hp) ∧
      (∀ n, a (n+2*cycle p hp) = a n + distance p (cycle p hp)) ∧
      ∀ t, 0 < t → Period a t → 2*cycle p hp ≤ t := by
  refine ⟨⟨_,(greedy_iff hp).mpr (infinite hp)⟩,?_⟩
  intro a g
  have h := (greedy_iff hp).mp g
  exact ⟨h.bound,h.attained,h.primitive.1,h.primitive.2.2⟩

#print axioms allowed_iff
#print axioms infinite
#print axioms Run.link
#print axioms Run.bound
#print axioms Run.rotate
#print axioms Run.bijective
#print axioms Run.attained
#print axioms Run.restart
#print axioms Run.period_formula
#print axioms Run.primitive
#print axioms backward_pairs

end
end Backward
