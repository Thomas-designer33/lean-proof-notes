/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The order of first appearances in the rarest-value process.
  A324078, A324080, A324081 and the permutation A080782.
-/
module
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

@[expose] public section
namespace RarestPairs

abbrev Counts := ℕ → ℕ
variable {c : Counts} {x y v n t k m r L i j : ℕ}

def addPair (c : Counts) (v j : ℕ) (x : ℕ) : ℕ :=
  c x + (if x = v then 1 else 0) + (if x = j then 1 else 0)

noncomputable def multiplicity (c : Counts) : ℕ :=
  sInf {k | 0 < k ∧ ∃ v, c v = k}

noncomputable def rarest (c : Counts) : ℕ := sInf {v | c v = multiplicity c}

noncomputable def state : ℕ → Counts
  | 0 => fun x => if x = 1 then 1 else 0
  | n+1 => addPair (state n) (rarest (state n)) (multiplicity (state n))

noncomputable def left (n : ℕ) := rarest (state n)
noncomputable def right (n : ℕ) := multiplicity (state n)

theorem update (n : ℕ) : state (n+1) = addPair (state n) (left n) (right n) := by
  rw [state]; rfl

theorem pick (h : 0 < c v)
    (low : ∀ x, 0 < c x → c v ≤ c x)
    (tie : ∀ x, c x = c v → v ≤ x) :
    rarest c = v ∧ multiplicity c = c v := by
  have hm : multiplicity c = c v := by
    apply IsLeast.csInf_eq
    refine ⟨⟨h,v,rfl⟩,?_⟩
    rintro _ ⟨hi,y,rfl⟩
    exact low y hi
  refine ⟨?_,hm⟩
  rw [rarest,hm]
  exact IsLeast.csInf_eq ⟨rfl,fun x hx => tie x hx⟩

theorem output (hc : state n = c) (h : c v = j) (hp : 0 < j)
    (low : ∀ x, 0 < c x → j ≤ c x) (tie : ∀ x, c x = j → v ≤ x) :
    left n = v ∧ right n = j := by
  subst j
  rw [left,right,hc]
  exact pick hp low tie

theorem mono (h : i ≤ n) (x : ℕ) : state i x ≤ state n x := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [update,addPair]; omega

theorem value_pos (n : ℕ) : 0 < right n ∧ state n (left n) = right n := by
  have h1 := mono (Nat.zero_le n) 1
  change 1 ≤ state n 1 at h1
  have he : {k | 0 < k ∧ ∃ v, state n v = k}.Nonempty :=
    ⟨state n 1,by omega,1,rfl⟩
  have hm : 0 < right n ∧ ∃ v, state n v = right n := Nat.sInf_mem he
  have hf : {v | state n v = right n}.Nonempty := hm.2
  exact ⟨hm.1,Nat.sInf_mem hf⟩

/-- Increment one preferred value k times while emitting the counts 1,...,k. -/
def batch (c : Counts) (v k : ℕ) (x : ℕ) :=
  c x + (if x = v then k else 0) + (if 1 ≤ x ∧ x ≤ k then 1 else 0)

theorem batch_succ : addPair (batch c v k) v (k+1) = batch c v (k+1) := by
  funext x
  unfold addPair batch
  split_ifs <;> omega


/-- One rare value is chosen L times in succession. No old competitor
can catch up, and no new value is created before the last pair. -/
def Run (c : Counts) (v L : ℕ) : Prop :=
  0 < L ∧ L ≤ v ∧ c v = 1 ∧
  (∀ x, 1 ≤ x → x < L → 0 < c x) ∧
  (∀ x, x ≠ v → 0 < c x → L < c x)

theorem Run.pair (h : Run c v L) (hk : k < L) (hc : state n = batch c v k) :
    left n = v ∧ right n = k+1 := by
  obtain ⟨_,hv,h1,hfull,hother⟩ := h
  have unique : ∀ x, x ≠ v → 0 < batch c v k x → k+1 < batch c v k x := by
    intro x hne hx
    have hh := hother x hne
    have ha := hfull x
    unfold batch at *
    split_ifs at * <;> omega
  apply output hc _ (by omega)
  · intro x hp
    by_cases he : x = v
    · subst x; unfold batch; split_ifs <;> omega
    exact (unique x he hp).le
  · intro x he
    by_contra! hn
    have := unique x (by omega) (by omega)
    omega
  unfold batch
  split_ifs <;> omega

theorem Run.finish (h : Run c v L) (hc : state n = c) (hk : k ≤ L) :
    state (n+k) = batch c v k := by
  induction k with
  | zero =>
    rw [Nat.add_zero,hc]
    funext x
    simp [batch]; omega
  | succ k ih =>
    have he := ih (by omega)
    obtain ⟨hl,hr⟩ := h.pair (by omega) he
    rw [← Nat.add_assoc,update,hl,hr,he,batch_succ]

theorem Run.first (h : Run c v L) (hc : state n = c) : left n = v ∧ right n = 1 := by
  exact h.pair h.1 (h.finish hc (Nat.zero_le _))

/-- Values below r are one ahead of the common count on [r,m]. -/
def shelf (r m j : ℕ) (x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x ≤ m then if x < r then j+1 else j else 0

def start (r m x : ℕ) :=
  if x = m then 1 else shelf r (m-1) (m+1) x

def high (r m x : ℕ) :=
  if x = m+2 then 1 else shelf (r+1) m (m+2) x

def low (r m x : ℕ) :=
  if x = m+1 then 1 else if x = m+2 then m+2 else shelf (r+1) m (m+3) x

def doublet (r m x : ℕ) :=
  if x = m+2 then m+2 else if x = m+1 then m+3 else shelf (r+1) m (m+4) x

def last (r m x : ℕ) :=
  if x = m+1 then m+3 else shelf (r+1) (m+2) (m+4) x

theorem start_run (hr : 1 ≤ r) (hm : r ≤ m) : Run (start r m) m m := by
  refine ⟨by omega,le_rfl,by simp [start],?_,?_⟩
  · intro x hx hl; unfold start shelf; split_ifs <;> omega
  · intro x hx hy; unfold start shelf at *; split_ifs at * <;> omega

theorem high_run (m r : ℕ) : Run (high r m) (m+2) (m+1) := by
  refine ⟨by omega,by omega,by simp [high],?_,?_⟩
  · intro x hx hl; unfold high shelf; split_ifs <;> omega
  · intro x hx hy; unfold high shelf at *; split_ifs at * <;> omega

theorem low_run (m r : ℕ) : Run (low r m) (m+1) (m+1) := by
  refine ⟨by omega,le_rfl,by simp [low],?_,?_⟩
  · intro x hx hl; unfold low shelf; split_ifs <;> omega
  · intro x hx hy; unfold low shelf at *; split_ifs at * <;> omega


theorem intro_first (hr : 1 ≤ r) (hm : r ≤ m) (hs : state n = start r m) :
    state (n+m) = shelf r m (m+2) := by
  rw [(start_run hr hm).finish hs le_rfl]
  funext x
  unfold batch start shelf
  split_ifs <;> omega

theorem pivot (hr : 1 ≤ r) (hm : r ≤ m) (hs : state n = shelf r m (m+2)) :
    left n = r ∧ right n = m+2 := by
  apply output hs _ (by omega)
  · intro x hx; unfold shelf at *; split_ifs at * <;> omega
  · intro x hx; unfold shelf at *; split_ifs at * <;> omega
  unfold shelf; split_ifs <;> omega

theorem intro_high (hr : 1 ≤ r) (hm : r ≤ m) (hs : state n = shelf r m (m+2)) :
    state (n+1) = high r m := by
  obtain ⟨hl,hj⟩ := pivot hr hm hs
  rw [update,hl,hj,hs]
  funext x
  unfold addPair high shelf
  split_ifs <;> omega

theorem intro_low (hs : state n = high r m) :
    state (n+(m+1)) = low r m := by
  rw [(high_run m r).finish hs le_rfl]
  funext x
  unfold batch high low shelf
  split_ifs <;> omega

theorem intro_double (hs : state n = low r m) :
    state (n+(m+1)) = doublet r m := by
  rw [(low_run m r).finish hs le_rfl]
  funext x
  unfold batch low doublet shelf
  split_ifs <;> omega

theorem intro_last (hm : r ≤ m) (hs : state n = doublet r m) :
    state (n+1) = last r m := by
  have ht : left n = m+2 ∧ right n = m+2 := by
    apply output hs _ (by omega)
    · intro x hx; unfold doublet shelf at *; split_ifs at * <;> omega
    · intro x hx; unfold doublet shelf at *; split_ifs at * <;> omega
    simp [doublet]
  rw [update,ht.1,ht.2,hs]
  funext x
  unfold addPair last doublet shelf
  split_ifs <;> omega

theorem close (hm : r ≤ m) (hs : state n = last r m) :
    right n = m+3 ∧ state (n+1) = start (r+1) (m+3) := by
  have ht : left n = m+1 ∧ right n = m+3 := by
    apply output hs _ (by omega)
    · intro x hx; unfold last shelf at *; split_ifs at * <;> omega
    · intro x hx; unfold last shelf at *; split_ifs at * <;> omega
    simp [last]
  refine ⟨ht.2,?_⟩
  rw [update,ht.1,ht.2,hs]
  funext x
  unfold addPair last start shelf
  split_ifs <;> omega

theorem first_zero (h : state n v = 0) (hi : i ≤ n) : left i ≠ v := by
  intro he
  obtain ⟨hp,hv⟩ := value_pos i
  rw [he] at hv
  have := mono hi v
  omega

theorem count_zero (h : state n v = 0) (hi : i < n) : right i ≠ v := by
  intro he
  have := mono (show i+1 ≤ n by omega) v
  rw [update,he,addPair] at this
  split_ifs at this <;> omega

def Debut (a : ℕ → ℕ) (n v : ℕ) :=
  a n = v ∧ ∀ i, i < n → a i ≠ v

def Both (n v : ℕ) := Debut left n v ∧ Debut right (n-1) v

theorem from_zero (h : state n v = 0) (hc : right n = v) (hv : left (n+1) = v) :
    Both (n+1) v := by
  rw [Both,Nat.add_sub_cancel]
  exact ⟨⟨hv,fun _ hi => first_zero h (by omega)⟩,⟨hc,fun _ hi => count_zero h hi⟩⟩

/-- A block reads out three new values in the order m, m+2, m+1.
The right coordinate leads the left coordinate by one pair, after the seed. -/
theorem cycle (hr : 1 ≤ r) (hm : r ≤ m) (hs : state n = start r m) :
    Both (n+m+1) (m+2) ∧ Both (n+2*m+2) (m+1) ∧
    Both (n+3*m+5) (m+3) ∧ state (n+3*m+5) = start (r+1) (m+3) := by
  have ha := intro_first hr hm hs
  have hb := intro_high hr hm ha
  have hc := intro_low hb
  rw [show n+m+1+(m+1) = n+2*m+2 by omega] at hc
  have hd := intro_double hc
  rw [show n+2*m+2+(m+1) = n+3*m+3 by omega] at hd
  have he := intro_last hm hd
  obtain ⟨hf,hg⟩ := close hm he
  refine ⟨?_,?_,?_,hg⟩
  · apply from_zero _ (pivot hr hm ha).2 ((high_run m r).first hb).1
    rw [ha]; unfold shelf; split_ifs <;> omega
  · have hp := (high_run m r).finish hb (show m ≤ m+1 by omega)
    have ht := ((high_run m r).pair (show m < m+1 by omega) hp).2
    rw [show n+2*m+2 = n+m+1+m+1 by omega] at hc ⊢
    apply from_zero _ ht ((low_run m r).first hc).1
    rw [hp]; unfold batch high shelf; split_ifs <;> omega
  · apply from_zero (n := n+3*m+4) _ hf
      ((start_run (by omega : 1 ≤ r+1) (by omega : r+1 ≤ m+3)).first hg).1
    rw [he]; unfold last shelf; split_ifs <;> omega

def base : ℕ → ℕ
  | 0 => 0
  | t+1 => base t + 9*t+8

theorem start_state (t : ℕ) :
    Both (base t) (3*t+1) ∧ state (base t) = start (t+1) (3*t+1) := by
  induction t with
  | zero =>
    have hz : state 0 = start 1 1 := by
      funext x
      rw [state]
      dsimp only [start,shelf]
      split_ifs <;> omega
    have he := (start_run le_rfl le_rfl).first hz
    exact ⟨⟨⟨he.1,fun _ hi => by rw [base] at hi; omega⟩,
      ⟨he.2,fun _ hi => by rw [base] at hi; omega⟩⟩,hz⟩
  | succ t ih =>
    have hc := (cycle (by omega : 1 ≤ t+1) (by omega : t+1 ≤ 3*t+1) ih.2).2.2
    rw [base,show base t + 9*t+8 = base t + 3*(3*t+1)+5 by omega,
      show 3*(t+1)+1 = 3*t+1+3 by omega]
    exact hc

/-- Zero-based ranks, positive values. -/
def order (k : ℕ) := if k%3 = 0 then k+1 else if k%3 = 1 then k+2 else k

def birth (k : ℕ) := base (k/3) + k%3*(3*(k/3)+2)

theorem order_blocks (t : ℕ) :
    order (3*t) = 3*t+1 ∧ order (3*t+1) = 3*t+3 ∧ order (3*t+2) = 3*t+2 := by
  unfold order
  split_ifs <;> omega

theorem births (t : ℕ) :
    birth (3*t) = base t ∧ birth (3*t+1) = base t+(3*t+2) ∧
    birth (3*t+2) = base t+2*(3*t+2) := by
  unfold birth
  rw [show 3*t/3 = t by omega,show (3*t+1)/3 = t by omega,show (3*t+2)/3 = t by omega,
    show 3*t%3 = 0 by omega,show (3*t+1)%3 = 1 by omega,show (3*t+2)%3 = 2 by omega]
  simp

theorem first_pairs (k : ℕ) : Both (birth k) (order k) := by
  let t := k/3
  obtain ⟨h,hs⟩ := start_state t
  obtain ⟨ha,hb,_⟩ := cycle (by omega : 1 ≤ t+1) (by omega : t+1 ≤ 3*t+1) hs
  obtain ⟨e0,e1,e2⟩ := order_blocks t
  obtain ⟨a0,a1,a2⟩ := births t
  rcases (show k = 3*t ∨ k = 3*t+1 ∨ k = 3*t+2 by unfold t; omega) with he|he|he
  · rw [he,a0,e0]; exact h
  · rw [he,a1,e1,show base t+(3*t+2) = base t+(3*t+1)+1 by omega]; exact ha
  rw [he,a2,e2,show base t+2*(3*t+2) = base t+2*(3*t+1)+2 by omega]; exact hb

theorem birth_step (k : ℕ) : birth k < birth (k+1) ∧ 2 ≤ birth (k+1) := by
  let t := k/3
  obtain ⟨a0,a1,a2⟩ := births t
  have a3 := (births (t+1)).1
  rw [base] at a3
  rcases (show k = 3*t ∨ k = 3*t+1 ∨ k = 3*t+2 by unfold t; omega) with he|he|he
  · rw [he,a0,a1]; omega
  · rw [he,a1,a2]; omega
  rw [he,a2,show 3*t+2+1 = 3*(t+1) by omega,a3]
  omega

theorem all_positive (n : ℕ) : state n 0 = 0 ∧ 0 < left n ∧ 0 < right n := by
  have hz : state n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨hp,hv⟩ := value_pos n
      have hl : 0 ≠ left n := by
        intro he
        rw [← he] at hv
        omega
      rw [update,addPair,ih]
      split_ifs <;> omega
  obtain ⟨hp,hv⟩ := value_pos n
  refine ⟨hz,?_,hp⟩
  by_contra! he
  rw [show left n = 0 by omega] at hv
  omega

theorem covers (hx : 0 < x) : ∃ k, order k = x := by
  refine ⟨if x%3 = 1 then x-1 else if x%3 = 2 then x else x-2,?_⟩
  unfold order
  split_ifs <;> omega

/-- At rank k, the next positive index (one based) is k+2.
This is the original rule defining A080782. -/
theorem A080782 : order 0 = 1 ∧ ∀ k : ℕ,
    ((∃ i, i ≤ k ∧ order i = k+2) → order (k+1) = order k-1) ∧
    (¬(∃ i, i ≤ k ∧ order i = k+2) → order (k+1) = order k+2) := by
  refine ⟨rfl,?_⟩
  intro k
  constructor
  · rintro ⟨i,hi,he⟩
    unfold order at *
    split_ifs at * <;> omega
  intro h
  have hn : order k ≠ k+2 := fun he => h ⟨k,le_rfl,he⟩
  unfold order at hn ⊢
  split_ifs at hn ⊢ <;> omega

/-- Strictly increasing first-occurrence times covering every value of the stream. -/
def FirstOrder (a p : ℕ → ℕ) : Prop :=
  ∃ time : ℕ → ℕ, StrictMono time ∧ (∀ k, Debut a (time k) (p k)) ∧
    ∀ i, ∃ k, p k = a i

theorem A324080 : FirstOrder left order := by
  refine ⟨birth,strictMono_nat_of_lt_succ (fun k => (birth_step k).1),
    fun k => (first_pairs k).1,fun i => covers (all_positive i).2.1⟩

theorem A324081 : FirstOrder right order := by
  refine ⟨fun k => birth k-1,strictMono_nat_of_lt_succ ?_,
    fun k => (first_pairs k).2,fun i => covers (all_positive i).2.2⟩
  intro k
  have := birth_step k
  omega

theorem base_formula (t : ℕ) : 2*base t = t*(9*t+7) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [base,mul_add,mul_add,ih]
    ring

theorem counts (n x : ℕ) :
    state n x = (if x = 1 then 1 else 0) +
      ∑ i ∈ Finset.range n, ((if x = left i then 1 else 0) + (if x = right i then 1 else 0)) := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [update,addPair,ih,Finset.sum_range_succ]
    omega

#print axioms counts
#print axioms value_pos
#print axioms cycle
#print axioms base_formula
#print axioms first_pairs
#print axioms A080782
#print axioms A324080
#print axioms A324081

end RarestPairs
end
