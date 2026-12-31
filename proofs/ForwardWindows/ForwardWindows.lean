/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Greedy sequences with coefficient sum one and nonpositive proper
  prefix sums. We use b_i = -(c_0 + ... + c_i). A completed window
  forbids its last term plus the weighted sum of its internal gaps.
  Start numbering terms at zero, with a 0 = 1.
-/
module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Forward
open Finset
noncomputable section

abbrev Stream := ℕ → ℕ
def gap (a : Stream) (i : ℕ) := a (i+1) - a i

structure Rule where
  r : ℕ
  b : ℕ → ℕ
  hr : 0 < r
  active : 0 < ∑ i ∈ range r, b i

namespace Rule
variable {c : Rule} {a : Stream} {d i j k m n x y t : ℕ}

def B (c : Rule) := ∑ i ∈ range c.r, c.b i
def G (c : Rule) := 2*c.B*(c.B+c.r)

def charge (c : Rule) (a : Stream) (j : ℕ) :=
  ∑ i ∈ range c.r, c.b i * gap a (j+i)

def mark (c : Rule) (a : Stream) (j : ℕ) := a (j+c.r) + c.charge a j

def Hit (c : Rule) (a : Stream) (n x : ℕ) : Prop :=
  ∃ j, j+c.r ≤ n ∧ c.mark a j = x

def Allowed (c : Rule) (a : Stream) (n x : ℕ) :=
  a n < x ∧ ¬c.Hit a n x

structure Run (c : Rule) (a : Stream) : Prop where
  start : a 0 = 1
  accepts : ∀ n, c.Allowed a n (a (n+1))
  least : ∀ n x, c.Allowed a n x → a (n+1) ≤ x

theorem B_pos (c : Rule) : 0 < c.B := c.active
theorem G_pos (c : Rule) : 0 < c.G := by
  have := c.B_pos
  unfold G
  positivity

theorem Run.inc (h : c.Run a) : StrictMono a :=
  strictMono_nat_of_lt_succ fun n => (h.accepts n).1

theorem Run.add (h : c.Run a) (i : ℕ) : a i + gap a i = a (i+1) :=
  Nat.add_sub_of_le (h.accepts i).1.le

theorem Run.pos (h : c.Run a) (i : ℕ) : 0 < gap a i :=
  Nat.sub_pos_of_lt (h.accepts i).1

theorem Run.skip (h : c.Run a) (lo : a n < x) (hi : x < a (n+1)) : c.Hit a n x := by
  by_contra fail
  exact not_le.mpr hi (h.least _ _ ⟨lo,fail⟩)

theorem can (c : Rule) (a : Stream) (n : ℕ) : ∃ x, c.Allowed a n x := by
  let s := (range (n+1)).image (c.mark a)
  refine ⟨a n + (∑ j ∈ s, j) + 1,by omega,?_⟩
  rintro ⟨j,le,eq⟩
  have hj : c.mark a j ∈ s := mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
  have bound := single_le_sum (f := fun k => k) (fun _ _ => Nat.zero_le _) hj
  omega

def past (a : Stream) (n i : ℕ) := if i ≤ n then a i else 0

theorem past_allowed (c : Rule) (a : Stream) (n x : ℕ) :
    c.Allowed (past a n) n x ↔ c.Allowed a n x := by
  have eq (j : ℕ) (le : j+c.r ≤ n) : c.mark (past a n) j = c.mark a j := by
    have e : past a n (j+c.r) = a (j+c.r) := by simp [past,le]
    rw [mark,mark,e,charge,charge]
    congr 1
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    simp [gap,past,show j+i ≤ n by omega,show j+i+1 ≤ n by omega]
  have iff : c.Hit (past a n) n x ↔ c.Hit a n x := by
    constructor <;> rintro ⟨j,le,q⟩ <;> exact ⟨j,le,by simpa only [eq j le] using q⟩
  rw [Allowed,Allowed,iff]
  simp [past]

open Classical in
def choose (c : Rule) (a : Stream) (n : ℕ) := Nat.find (c.can a n)

def build (c : Rule) (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | n+1 => c.choose (fun i => if _h : i ≤ n then c.build i else 0) n
termination_by k

theorem infinite (c : Rule) : c.Run c.build := by
  classical
  have step (n : ℕ) : c.build (n+1) = c.choose (past c.build n) n := by
    rw [build]
    rfl
  constructor
  · rw [build]
  · intro n
    rw [step,← past_allowed,choose]
    exact Nat.find_spec _
  · intro n x free
    rw [step,choose]
    exact Nat.find_min' _ ((past_allowed _ _ _ _).mpr free)

/-- A first excessive gap would need the same bounded supply of recent
    differences to pay for every missing distance 1 through G. -/
def pending (c : Rule) (a : Stream) (n : ℕ) :=
  (range (n+1)).filter fun j => j+c.r ≤ n ∧ a n < c.mark a j

theorem mem_pending :
    j ∈ c.pending a n ↔ j+c.r ≤ n ∧ a n < c.mark a j := by
  rw [pending,mem_filter,mem_range]
  omega

theorem Run.travel (h : c.Run a) (i t : ℕ) :
    a i + (∑ k ∈ range t, gap a (i+k)) = a (i+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,← add_assoc,ih,h.add,add_assoc]

theorem charge_cap (past : ∀ i < n, gap a i ≤ c.G) (le : j+c.r ≤ n) :
    c.charge a j ≤ c.B * c.G := by
  rw [charge,B,sum_mul]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (past (j+i) (by
    have := mem_range.mp hi
    omega))

theorem Run.recent (h : c.Run a) (past : ∀ i < n, gap a i ≤ c.G)
    (hj : j ∈ c.pending a n) : a n ≤ a j+(c.B+c.r)*c.G := by
  obtain ⟨le,up⟩ := mem_pending.mp hj
  have e := charge_cap past le
  have lim : (∑ k ∈ range c.r, gap a (j+k)) ≤ (∑ _k ∈ range c.r, c.G) :=
    sum_le_sum (fun k hk => past (j+k) (by have := mem_range.mp hk; omega))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at lim
  have tr := h.travel j c.r
  rw [mark] at up
  rw [Nat.add_mul]
  omega

/-- At a fixed offset i, the gap occurrences charged by all pending
    windows are distinct and lie in a single short interval. -/
theorem Run.at_offset (h : c.Run a) (past : ∀ j < n, gap a j ≤ c.G)
    (hi : i < c.r) : (∑ j ∈ c.pending a n, gap a (j+i)) ≤ (c.B+c.r)*c.G := by
  let T := c.pending a n
  by_cases ne : T.Nonempty
  · let m := T.min' ne
    have hm : m ∈ c.pending a n := T.min'_mem ne
    have le := (mem_pending.mp hm).1
    have recent := h.recent past hm
    have inside (j : ℕ) (hj : j ∈ T) : m ≤ j ∧ j+i < n :=
      ⟨T.min'_le j hj,by have := (mem_pending.mp hj).1; omega⟩
    let f (j : ℕ) := j+i-m
    have inj : Set.InjOn f T := by
      intro j hj k hk eq
      have := inside j hj
      have := inside k hk
      unfold f at eq
      omega
    have sub : T.image f ⊆ range (n-m) := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have := inside k hk
      rw [mem_range]
      unfold f
      omega
    have whole : (∑ j ∈ T, gap a (j+i)) ≤ ∑ j ∈ range (n-m), gap a (m+j) := by
      apply sum_le_sum_of_injOn f inj sub
      · intro j hj
        have := inside j hj
        rw [show m+f j=j+i by unfold f; omega]
      · exact fun _ _ _ => Nat.zero_le _
    have all := h.travel m (n-m)
    rw [Nat.add_sub_of_le (show m ≤ n by omega)] at all
    exact whole.trans (by omega)
  · rw [show c.pending a n = ∅ from not_nonempty_iff_eq_empty.mp ne]
    simp

theorem Run.supply (h : c.Run a) (past : ∀ i < n, gap a i ≤ c.G) :
    (∑ j ∈ c.pending a n, c.charge a j) ≤ c.B*((c.B+c.r)*c.G) := by
  unfold charge
  rw [sum_comm,show c.B*((c.B+c.r)*c.G) =
    ∑ i ∈ range c.r, c.b i * ((c.B+c.r)*c.G) by rw [← sum_mul]; rfl]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (h.at_offset past (mem_range.mp hi))


theorem Run.demand (h : c.Run a) (large : c.G < gap a n) :
    (∑ x ∈ range c.G, (x+1)) ≤ ∑ j ∈ c.pending a n, c.charge a j := by
  have hit (x : ℕ) (hx : x < c.G) :
      ∃ j, j ∈ c.pending a n ∧ c.mark a j = a n + (x+1) := by
    have := h.add n
    obtain ⟨j,le,eq⟩ := h.skip (n := n) (x := a n+(x+1)) (by omega) (by omega)
    exact ⟨j,mem_pending.mpr ⟨le,by omega⟩,eq⟩
  let f (j : ℕ) := c.mark a j - a n
  have sub : (range c.G).image (fun x => x+1) ⊆ (c.pending a n).image f := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,eq⟩ := hit k (mem_range.mp hk)
    exact mem_image.mpr ⟨j,hj,by unfold f; omega⟩
  calc
    _ = ∑ x ∈ (range c.G).image (fun t => t+1), x := by
      rw [sum_image (by intro x _ y _ eq; exact Nat.add_right_cancel eq : Set.InjOn (fun t : ℕ => t+1) (range c.G))]
    _ ≤ ∑ x ∈ (c.pending a n).image f, x := sum_le_sum_of_subset sub
    _ ≤ ∑ j ∈ c.pending a n, f j := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have := h.inc.monotone (mem_pending.mp hj).1
      unfold f mark
      omega

theorem triangle (g : ℕ) : 2*(∑ x ∈ range g, (x+1)) = g*g+g := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

theorem Run.bounded (h : c.Run a) (n : ℕ) : gap a n ≤ c.G := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_contra fail
    have total := Nat.mul_le_mul_left 2 ((h.demand (by omega : c.G < gap a n)).trans (h.supply ih))
    rw [triangle,show 2*(c.B*((c.B+c.r)*c.G))=c.G*c.G by unfold G; ring] at total
    have := c.G_pos
    omega


/-- Only boundedly many future integer positions and r past gaps
    are relevant. Equal states have identical continuations. -/
def Matches (c : Rule) (a : Stream) (n m : ℕ) : Prop :=
  (∀ d, c.Hit a n (a n+d) ↔ c.Hit a m (a m+d)) ∧
    ∀ i < c.r, gap a (n-c.r+i) = gap a (m-c.r+i)

theorem Run.pending_cap (h : c.Run a) (hit : c.Hit a n (a n+d)) :
    d ≤ c.B*c.G := by
  obtain ⟨j,le,eq⟩ := hit
  rw [mark] at eq
  have := charge_cap (fun i _ => h.bounded i) le
  have := h.inc.monotone le
  omega

theorem Run.step_le (h : c.Run a) (e : c.Matches a n m) : gap a n ≤ gap a m := by
  have pos := h.pos m
  have free : ¬c.Hit a n (a n+gap a m) := by
    rw [e.1 (gap a m),h.add]
    exact (h.accepts m).2
  have le := h.least _ _ ⟨show a n < a n+gap a m by omega,free⟩
  have := h.add n
  omega

theorem Run.same_gap (h : c.Run a) (e : c.Matches a n m) : gap a n = gap a m :=
  le_antisymm (h.step_le e) (h.step_le ⟨fun d => (e.1 d).symm,fun i hi => (e.2 i hi).symm⟩)

theorem Run.advance (h : c.Run a) (nr : c.r ≤ n) (d : ℕ) :
    c.Hit a (n+1) (a (n+1)+d) ↔
      c.Hit a n (a n+(gap a n+d)) ∨ c.charge a (n+1-c.r) = d := by
  have shift : a n + (gap a n+d) = a (n+1)+d := by rw [← add_assoc,h.add]
  rw [shift]
  constructor
  · rintro ⟨j,le,eq⟩
    by_cases old : j+c.r ≤ n
    · exact Or.inl ⟨j,old,eq⟩
    · rw [mark,show j+c.r=n+1 by omega] at eq
      right
      rw [show n+1-c.r=j by omega]
      omega
  · rintro (⟨j,le,eq⟩ | eq)
    · exact ⟨j,by omega,eq⟩
    · exact ⟨n+1-c.r,by omega,by rw [mark,show n+1-c.r+c.r=n+1 by omega,eq]⟩

theorem Run.next (h : c.Run a) (nr : c.r ≤ n) (mr : c.r ≤ m)
    (e : c.Matches a n m) : c.Matches a (n+1) (m+1) := by
  have g := h.same_gap e
  have history (i : ℕ) (hi : i < c.r) :
      gap a (n+1-c.r+i) = gap a (m+1-c.r+i) := by
    by_cases last : i+1 = c.r
    · rw [show n+1-c.r+i=n by omega,show m+1-c.r+i=m by omega,g]
    · rw [show n+1-c.r+i=n-c.r+(i+1) by omega,show m+1-c.r+i=m-c.r+(i+1) by omega]
      exact e.2 _ (by omega)
  have eq : c.charge a (n+1-c.r) = c.charge a (m+1-c.r) :=
    sum_congr rfl (fun i hi => by rw [history i (mem_range.mp hi)])
  refine ⟨?_,history⟩
  intro d
  rw [h.advance nr,h.advance mr,eq,g,e.1]


abbrev State (c : Rule) :=
  (Fin (c.B*c.G+1) → Bool) × (Fin c.r → Fin (c.G+1))

open Classical in
def Run.code (h : c.Run a) (n : ℕ) : c.State :=
  (fun d => decide (c.Hit a n (a n+d.val)),fun i =>
    ⟨gap a (n-c.r+i.val),Nat.lt_succ_of_le (h.bounded _)⟩)

theorem Run.read_code (h : c.Run a) (eq : h.code n = h.code m) : c.Matches a n m := by
  classical
  constructor
  · intro d
    by_cases le : d ≤ c.B*c.G
    · have e := congrFun (congrArg Prod.fst eq) (⟨d,by omega⟩ : Fin (c.B*c.G+1))
      simpa only [Run.code,decide_eq_decide] using e
    · exact iff_of_false (fun e => le (h.pending_cap e)) (fun e => le (h.pending_cap e))
  · intro i hi
    exact congrArg Fin.val (congrFun (congrArg Prod.snd eq) (⟨i,hi⟩ : Fin c.r))

theorem Run.repeat_state (h : c.Run a) :
    ∃ n m : ℕ, c.r ≤ n ∧ n < m ∧ c.Matches a n m := by
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => h.code (c.r+k))
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨c.r+i,c.r+j,by omega,by omega,h.read_code eq⟩
  · exact ⟨c.r+j,c.r+i,by omega,by omega,h.read_code eq.symm⟩

def Periodic (a : Stream) : Prop :=
  ∃ N P S : ℕ, 0 < P ∧ 0 < S ∧ ∀ n, N ≤ n →
    gap a (n+P) = gap a n ∧ a (n+P) = a n + S

theorem Run.periodic (h : c.Run a) : Periodic a := by
  obtain ⟨n,m,nr,lt,e⟩ := h.repeat_state
  have greater := h.inc lt
  have all (k : ℕ) : c.Matches a (n+k) (m+k) ∧ a (m+k) = a (n+k)+(a m-a n) := by
    induction k with
    | zero => rw [add_zero,add_zero]; exact ⟨e,by omega⟩
    | succ k ih =>
      rw [← Nat.add_assoc n k 1,← Nat.add_assoc m k 1]
      refine ⟨h.next (by omega) (by omega) ih.1,?_⟩
      have := h.add (n+k)
      have := h.add (m+k)
      have := h.same_gap ih.1
      omega
  refine ⟨n,m-n,a m-a n,by omega,by omega,?_⟩
  intro i hi
  obtain ⟨eq,tr⟩ := all (i-n)
  rw [show n+(i-n)=i by omega,show m+(i-n)=i+(m-n) by omega] at eq tr
  exact ⟨(h.same_gap eq).symm,tr⟩

theorem forward_windows (c : Rule) :
    (∃ a, c.Run a) ∧ ∀ a, c.Run a → (∀ n, gap a n ≤ c.G) ∧ Periodic a :=
  ⟨⟨_,c.infinite⟩,fun _ h => ⟨h.bounded,h.periodic⟩⟩

end Rule


/-- The coefficient level. No restriction on individual signs apart
    from that implied by the prefix and total sums. -/
def partialSum (f : ℕ → ℤ) (i : ℕ) := ∑ j ∈ range (i+1), f j

structure Signed where
  r : ℕ
  f : ℕ → ℤ
  total : partialSum f r = 1
  prefixes : ∀ i < r, partialSum f i ≤ 0
  nontrivial : ∃ i < r, partialSum f i < 0

theorem by_parts (f u : ℕ → ℤ) (r : ℕ) :
    (∑ i ∈ range (r+1), f i * u i) +
    (∑ i ∈ range r, partialSum f i * (u (i+1)-u i)) = partialSum f r * u r := by
  induction r with
  | zero => simp [partialSum]
  | succ r ih =>
    rw [sum_range_succ,sum_range_succ (fun i => partialSum f i * (u (i+1)-u i)),
      show partialSum f (r+1) = partialSum f r + f (r+1) by
        rw [partialSum,sum_range_succ]; rfl]
    linarith

namespace Signed
variable {c : Signed} {a : Stream} {i j n x : ℕ}

def rule (c : Signed) : Rule where
  r := c.r
  b := fun i => (-partialSum c.f i).toNat
  hr := by obtain ⟨i,hi,_⟩ := c.nontrivial; omega
  active := by
    obtain ⟨i,hi,neg⟩ := c.nontrivial
    have lower := single_le_sum (f := fun k => (-partialSum c.f k).toNat)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    omega

def value (c : Signed) (a : Stream) (j : ℕ) :=
  ∑ i ∈ range (c.r+1), c.f i * (a (j+i):ℤ)

theorem value_eq (c : Signed) (inc : StrictMono a) (j : ℕ) :
    c.value a j = (c.rule.mark a j:ℤ) := by
  have e := by_parts c.f (fun i => (a (j+i):ℤ)) c.r
  have eq : (∑ i ∈ range c.r, partialSum c.f i * ((a (j+(i+1)):ℤ)-a (j+i))) =
      -(c.rule.charge a j:ℤ) := by
    rw [Rule.charge,Nat.cast_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have neg := c.prefixes i (mem_range.mp hi)
    have weight : (c.rule.b i:ℤ) = -partialSum c.f i :=
      Int.toNat_of_nonneg (by omega)
    have le := inc.monotone (show j+i ≤ j+i+1 by omega)
    rw [Nat.cast_mul,weight,gap,Nat.cast_sub le,Nat.add_assoc,neg_mul,neg_neg]
  rw [eq,c.total,one_mul] at e
  rw [value,Rule.mark,Nat.cast_add]
  change (∑ i ∈ range (c.r+1), c.f i * (a (j+i):ℤ)) =
    (a (j+c.r):ℤ) + c.rule.charge a j
  omega

theorem above (c : Signed) (inc : StrictMono a) (j : ℕ) :
    (a (j+c.r):ℤ) < c.value a j := by
  have le : c.rule.B ≤ c.rule.charge a j := by
    apply sum_le_sum
    intro i _
    have hi : 0 < gap a (j+i) := Nat.sub_pos_of_lt (inc (Nat.lt_succ_self _))
    exact Nat.le_mul_of_pos_right _ hi
  have pos := c.rule.B_pos
  rw [c.value_eq inc,Rule.mark]
  change (a (j+c.r):ℤ) < ↑(a (j+c.r)+c.rule.charge a j)
  omega

/-- Only the prefix ending at n+1 is used when checking a fresh value. -/
def trial (a : Stream) (n x i : ℕ) :=
  if i ≤ n then a i else x + (i-(n+1))

theorem trial_mono (inc : StrictMono a) (lt : a n < x) : StrictMono (trial a n x) := by
  intro i j le
  by_cases top : j ≤ n
  · simp only [trial,ite_eq_left top,ite_eq_left (show i ≤ n by omega)]
    exact inc le
  · rw [trial,trial,ite_eq_right top]
    split
    · next low => have := inc.monotone low; omega
    · omega


def Legal (c : Signed) (a : Stream) (n x : ℕ) : Prop :=
  a n < x ∧
    (∀ j, j+c.r ≤ n → c.value a j ≠ (x:ℤ)) ∧
    (c.r ≤ n+1 → let z := c.value (trial a n x) (n+1-c.r)
                 z ≠ (x:ℤ) ∧ ∀ i, i ≤ n → z ≠ (a i:ℤ))

def Greedy (c : Signed) (a : Stream) : Prop :=
  a 0 = 1 ∧ StrictMono a ∧ (∀ n, c.Legal a n (a (n+1))) ∧
    ∀ n x, c.Legal a n x → a (n+1) ≤ x

theorem legal_iff (c : Signed) (inc : StrictMono a) (n x : ℕ) :
    c.Legal a n x ↔ c.rule.Allowed a n x := by
  constructor
  · rintro ⟨lt,old,_⟩
    refine ⟨lt,?_⟩
    rintro ⟨j,le,eq⟩
    exact old j le (by rw [c.value_eq inc,eq])
  · rintro ⟨lt,old⟩
    refine ⟨lt,?_,?_⟩
    · intro j le eq
      rw [c.value_eq inc] at eq
      exact old ⟨j,le,by exact_mod_cast eq⟩
    · intro le
      have hi := c.above (trial_mono inc lt) (n+1-c.r)
      rw [Nat.sub_add_cancel le,show trial a n x (n+1) = x by simp [trial]] at hi
      dsimp only
      exact ⟨ne_of_gt hi,fun i low => by have := inc.monotone low; omega⟩

theorem greedy_iff (c : Signed) : c.Greedy a ↔ c.rule.Run a := by
  constructor
  · rintro ⟨first,inc,ok,minimal⟩
    exact ⟨first,fun n => (c.legal_iff inc _ _).mp (ok n),
      fun n x u => minimal _ _ ((c.legal_iff inc _ _).mpr u)⟩
  · intro h
    exact ⟨h.start,h.inc,fun n => (c.legal_iff h.inc _ _).mpr (h.accepts n),
      fun n x u => h.least _ _ ((c.legal_iff h.inc _ _).mp u)⟩

theorem sum_one (c : Signed) :
    (∃ a, c.Greedy a) ∧ ∀ a, c.Greedy a →
      (∀ n, gap a n ≤ 2*c.rule.B*(c.rule.B+c.r)) ∧ Rule.Periodic a := by
  refine ⟨⟨_,c.greedy_iff.mpr c.rule.infinite⟩,?_⟩
  intro a g
  have h := c.greedy_iff.mp g
  exact ⟨h.bounded,h.periodic⟩

end Signed

#print axioms Rule.infinite
#print axioms Rule.Run.supply
#print axioms Rule.Run.demand
#print axioms Rule.Run.bounded
#print axioms Rule.Run.periodic
#print axioms by_parts
#print axioms Signed.value_eq
#print axioms Signed.greedy_iff
#print axioms Signed.sum_one

end
end Forward
