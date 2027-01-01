/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A319736 and A319737. A delayed prefix sum can prescribe the future
  location of a missing value. A second, independent argument gives
  the least permutation in lexicographic order for every shift.
-/
module
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.PiLex
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ReservedSums
open Finset

abbrev SeqN := ℕ → ℕ

/-- Index zero is a sentinel. The terms are indexed by positive integers. -/
def pref (a : SeqN) (n : ℕ) := ∑ i ∈ range n, a (i+1)

def Solution (d : ℕ) (a : SeqN) : Prop :=
  a 0 = 0 ∧ Function.Bijective a ∧ ∀ i, 0 < i → i ∣ pref a (a i + d)

def Least (d : ℕ) (a : SeqN) : Prop :=
  Solution d a ∧ ∀ b, Solution d b → toLex a ≤ toLex b

theorem pref_step (a : SeqN) (n : ℕ) :
    pref a (n+1) = pref a n + a (n+1) := sum_range_succ _ _

theorem pref_congr {a b : SeqN} {m : ℕ} (h : ∀ j < m, a j = b j)
    {k : ℕ} (hk : k < m) : pref a k = pref b k :=
  sum_congr rfl (fun i hi => h _ (by rw [mem_range] at hi; omega))

theorem pref_strict {a : SeqN} (h : ∀ i, 0 < i → 0 < a i) : StrictMono (pref a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [pref_step]
  exact Nat.lt_add_of_pos_right (h _ (by omega))

/-- Both constructions use the same principle of recursion on prefixes. -/
theorem history (F : ℕ → SeqN → ℕ)
    (locality : ∀ n a b, (∀ j < n, a j = b j) → F n a = F n b) :
    ∃ a : SeqN, ∀ n, a n = F n a := by
  let step := fun (n : ℕ) (g : ∀ m : ℕ, m < n → ℕ) =>
    F n (fun j => if h : j < n then g j h else 0)
  let a : SeqN := WellFounded.fix (C := fun _ => ℕ) Nat.lt_wfRel.wf step
  refine ⟨a,fun n => ?_⟩
  have h : a n = step n (fun j _ => a j) := WellFounded.fix_eq _ _ _
  exact h.trans (locality _ _ _ (by intro j hj; simp [hj]))

/-- A finite-prefix limit of solutions is a solution.
For surjectivity, a preimage of y is bounded by the sum through y+d. -/
theorem closed {d : ℕ} {a : SeqN}
    (h : ∀ n, ∃ b, Solution d b ∧ ∀ j < n, a j = b j) : Solution d a := by
  have hz : a 0 = 0 := by
    obtain ⟨b,hb,e⟩ := h 1
    exact (e 0 (by omega)).trans hb.1
  have hi : Function.Injective a := by
    intro i j he
    obtain ⟨b,hb,e⟩ := h (i+j+1)
    exact hb.2.1.1 ((e i (by omega)).symm.trans (he.trans (e j (by omega))))
  have pos (i : ℕ) (h : 0 < i) : 0 < a i := by
    by_contra! he
    exact h.ne' (hi (by omega : a i = a 0))
  refine ⟨hz,⟨hi,?_⟩,?_⟩
  · intro y
    by_cases hy : y = 0
    · exact ⟨0,hz.trans hy.symm⟩
    let m := y+d
    obtain ⟨b,hb,e⟩ := h (m+pref a m+1)
    obtain ⟨i,hi'⟩ := hb.2.1.2 y
    have hp : 0 < i := Nat.pos_of_ne_zero (by intro he; subst i; exact hy (hi'.symm.trans hb.1))
    have hd := hb.2.2 i hp
    rw [hi',← pref_congr e (k := y+d) (by unfold m; omega)] at hd
    have hs : 0 < pref a m := lt_of_le_of_lt (Nat.zero_le _) (pref_strict pos (show 0 < m by
      unfold m; omega))
    have hu : i ≤ pref a m := Nat.le_of_dvd hs hd
    exact ⟨i,(e i (by omega)).trans hi'⟩
  · intro i hip
    obtain ⟨b,hb,e⟩ := h (i+a i+d+1)
    have he := e i (by omega)
    rw [pref_congr e (k := a i+d) (by omega),he]
    exact hb.2.2 i hip

def choices (d n : ℕ) (a : SeqN) : Set ℕ :=
  {v | ∃ b, Solution d b ∧ (∀ j < n, a j = b j) ∧ b n = v}

/-- Choosing the smallest extendible value never loses surjectivity. -/
theorem least_of_exists {d : ℕ} (hex : ∃ a, Solution d a) : ∃! a, Least d a := by
  obtain ⟨a,ha⟩ := history (fun n b => sInf (choices d n b)) (by
    intro n b c h
    congr 1
    ext v
    simp only [choices,Set.mem_ofPred_eq]
    exact ⟨fun ⟨t,ht,e,q⟩ => ⟨t,ht,fun j hj => (h j hj).symm.trans (e j hj),q⟩,
      fun ⟨t,ht,e,q⟩ => ⟨t,ht,fun j hj => (h j hj).trans (e j hj),q⟩⟩)
  have sol : Solution d a := by
    apply closed
    intro n
    induction n with
    | zero =>
      obtain ⟨b,hb⟩ := hex
      exact ⟨b,hb,by intro j hj; omega⟩
    | succ n ih =>
      obtain ⟨b,hb,e⟩ := ih
      have hn : (choices d n a).Nonempty := ⟨b n,b,hb,e,rfl⟩
      obtain ⟨c,hc,ec,q⟩ := Nat.sInf_mem hn
      refine ⟨c,hc,fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact ec _ lt
      · exact (ha _).trans q.symm
  have low : ∀ b, Solution d b → toLex a ≤ toLex b := by
    intro b hb
    apply le_of_not_gt
    rintro ⟨n,e,lt⟩
    have hm : b n ∈ choices d n a := ⟨b,hb,fun j hj => (e j hj).symm,rfl⟩
    exact (not_lt_of_ge ((ha n).trans_le (Nat.sInf_le hm))) lt
  refine ⟨a,⟨sol,low⟩,fun b hb => ?_⟩
  exact congrArg ofLex (le_antisymm (hb.2 a sol) (low b hb.1))

/-- A missing value v reserves slot S(v+d) when its deadline v+d has passed. -/
def due (d t : ℕ) (a : SeqN) : Set ℕ :=
  {v | 0 < v ∧ v+d < t ∧ pref a (v+d) = t ∧ ∀ i ≤ v+d, a i ≠ v}

def fresh (t s : ℕ) := 2*(s+1)*t.factorial - s

theorem fresh_spec (t s : ℕ) :
    s < fresh t s ∧ ∀ i, 0 < i → i ≤ t → i ∣ s + fresh t s := by
  have hp := Nat.factorial_pos t
  have h : 2*(s+1) ≤ 2*(s+1)*t.factorial := Nat.le_mul_of_pos_right _ hp
  unfold fresh
  refine ⟨by omega,?_⟩
  intro i hi hit
  rw [Nat.add_sub_of_le (by omega : s ≤ 2*(s+1)*t.factorial)]
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial hi hit) _

structure Built (d : ℕ) (a : SeqN) : Prop where
  zero : a 0 = 0
  first : a 1 = d+1
  step : ∀ t, 2 ≤ t →
    a t ∈ due d t a ∨ (¬(due d t a).Nonempty ∧ a t = fresh t (pref a (t-1)))

theorem construction (d : ℕ) : ∃ a, Built d a := by
  classical
  let F := fun t a => if t = 0 then 0 else if t = 1 then d+1 else
    if (due d t a).Nonempty then sInf (due d t a) else fresh t (pref a (t-1))
  have hl : ∀ n a b, (∀ j < n, a j = b j) → F n a = F n b := by
    intro n a b e
    by_cases h0 : n = 0
    · simp [F,h0]
    have he : due d n a = due d n b := by
      ext v
      simp only [due,Set.mem_ofPred_eq]
      refine ⟨fun ⟨hv,ht,hp,h⟩ => ⟨hv,ht,(pref_congr e ht).symm.trans hp,?_⟩,
        fun ⟨hv,ht,hp,h⟩ => ⟨hv,ht,(pref_congr e ht).trans hp,?_⟩⟩
      · intro i hi
        rw [← e i (by omega)]
        exact h i hi
      · intro i hi
        rw [e i (by omega)]
        exact h i hi
    simp only [F,he,pref_congr e (k := n-1) (by omega)]
  obtain ⟨a,ha⟩ := history F hl
  refine ⟨a,by rw [ha]; simp [F],by rw [ha]; simp [F],?_⟩
  intro t ht
  have hh : a t = if (due d t a).Nonempty then sInf (due d t a) else
      fresh t (pref a (t-1)) := by
    rw [ha t]
    simp [F,show t ≠ 0 by omega,show t ≠ 1 by omega]
  split at hh
  · next h => exact Or.inl (hh.symm ▸ Nat.sInf_mem h)
  · next h => exact Or.inr ⟨h,hh⟩

namespace Built

variable {d : ℕ} {a : SeqN}
variable (ha : Built d a)
include ha

theorem pos (t : ℕ) (ht : 0 < t) : 0 < a t := by
  by_cases h : t = 1
  · rw [h,ha.first]; omega
  rcases ha.step t (by omega) with hb|⟨_,hf⟩
  · exact hb.1
  rw [hf]
  exact lt_of_le_of_lt (Nat.zero_le _) (fresh_spec _ _).1

theorem strict : StrictMono (pref a) := pref_strict ha.pos

theorem first_sum : pref a 1 = d+1 := by simp [pref,ha.first]

theorem fresh_or_due {t : ℕ} (ht : 2 ≤ t) :
    a t ∈ due d t a ∨
      (pref a (t-1) < a t ∧ ∀ i, 0 < i → i ≤ t → i ∣ pref a t) := by
  rcases ha.step t ht with hb|⟨_,hf⟩
  · exact Or.inl hb
  have hs := fresh_spec t (pref a (t-1))
  have e : pref a t = pref a (t-1) + a t := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ t)] using pref_step a (t-1)
  exact Or.inr ⟨hf.symm ▸ hs.1,fun i hi hit => by rw [e,hf]; exact hs.2 i hi hit⟩

/-- A value filled after its deadline uses exactly the reserved position. -/
theorem late {t : ℕ} (ht : a t + d < t) : a t ∈ due d t a := by
  have h2 : 2 ≤ t := by
    by_contra! h
    have h1 : t = 1 := by omega
    rw [h1,ha.first] at ht
    omega
  rcases ha.fresh_or_due h2 with hb|⟨hf,_⟩
  · exact hb
  have hsum : t-1 ≤ pref a (t-1) := ha.strict.id_le (t-1)
  omega

theorem inj : Function.Injective a := by
  suffices ∀ i j : ℕ, i < j → a i ≠ a j by
    intro i j h
    exact le_antisymm (le_of_not_gt fun h' => this _ _ h' h.symm)
      (le_of_not_gt fun h' => this _ _ h' h)
  intro i j hij e
  by_cases hi : i = 0
  · have hp := ha.pos j (by omega)
    rw [hi,ha.zero] at e
    omega
  rcases ha.fresh_or_due (show 2 ≤ j by omega) with hb|⟨hf,_⟩
  · by_cases early : i ≤ a j+d
    · exact hb.2.2.2 i early e
    have he := (ha.late (t := i) (by omega)).2.2.1
    rw [e,hb.2.2.1] at he
    omega
  have h : a i ≤ pref a i := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [pref_step]
    exact Nat.le_add_left _ _
  have := ha.strict.monotone (show i ≤ j-1 by omega)
  omega

theorem excess (t : ℕ) (ht : 2 ≤ t) : t < pref a t := by
  induction t, ht using Nat.le_induction with
  | base =>
    have h1 := ha.pos 1 (by omega)
    have h2 := ha.pos 2 (by omega)
    have hne : a 1 ≠ a 2 := fun h => (by omega : 1 ≠ (2:ℕ)) (ha.inj h)
    have h : pref a 2 = a 1 + a 2 := by norm_num [pref,sum_range_succ]
    omega
  | succ n _ ih =>
    have := ha.strict (show n < n+1 by omega)
    omega

theorem onto : Function.Surjective a := by
  intro v
  by_cases hv : v = 0
  · exact ⟨0,ha.zero.trans hv.symm⟩
  by_cases seen : ∃ i ≤ v+d, a i = v
  · obtain ⟨i,_,e⟩ := seen
    exact ⟨i,e⟩
  push Not at seen
  have ht : 2 ≤ v+d := by
    by_contra! h
    have := seen 1 (by omega)
    have := ha.first
    omega
  have hb : v ∈ due d (pref a (v+d)) a := ⟨by omega,ha.excess _ ht,rfl,seen⟩
  have hs := ha.excess _ ht
  refine ⟨pref a (v+d),?_⟩
  rcases ha.step (pref a (v+d)) (by omega) with hu|⟨h,_⟩
  · exact Nat.add_right_cancel (ha.strict.injective hu.2.2.1)
  · exact (h ⟨v,hb⟩).elim

/-- A reserved slot cannot be a deadline of an earlier fresh value
with position at least two. -/
theorem divides (i : ℕ) (hi : 0 < i) : i ∣ pref a (a i+d) := by
  by_cases h1 : i = 1
  · rw [h1]; exact one_dvd _
  by_cases hl : a i+d < i
  · rw [(ha.late hl).2.2.1]
  rcases ha.fresh_or_due (show 2 ≤ a i+d by omega) with hb|hf
  · let u := a (a i+d)+d
    have hsum : pref a u = a i+d := hb.2.2.1
    rcases ha.fresh_or_due (show 2 ≤ i by omega) with hu|⟨hg,_⟩
    · have := hu.2.1
      omega
    by_cases he : i ≤ u
    · have h := ha.strict.monotone he
      have hpre := ha.strict.monotone (show 1 ≤ i-1 by omega)
      rw [ha.first_sum] at hpre
      have hstep := pref_step a (i-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hstep
      omega
    · have := ha.strict.monotone (show u ≤ i-1 by omega)
      omega
  · exact hf.2 _ hi (by omega)

theorem solution : Solution d a := ⟨ha.zero,⟨ha.inj,ha.onto⟩,ha.divides⟩
end Built

theorem all_shifts (d : ℕ) : ∃! a, Least d a := by
  obtain ⟨a,ha⟩ := construction d
  exact least_of_exists ⟨a,ha.solution⟩

theorem A319736 : ∃! a, Least 0 a := all_shifts 0
theorem A319737 : ∃! a, Least 1 a := all_shifts 1

#print axioms closed
#print axioms least_of_exists
#print axioms construction
#print axioms Built.inj
#print axioms Built.onto
#print axioms Built.divides
#print axioms all_shifts
#print axioms A319736
#print axioms A319737

end ReservedSums
end
