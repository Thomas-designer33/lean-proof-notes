/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Predecessors for a rotation. A unimodular bracket gives two facts at
  once: a new record and a translated block. For the golden ratio this
  yields every term of A395009, including its proposed zero set.
-/
module
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace GoldenPredecessor
open scoped goldenRatio

noncomputable section

def f (x : ℝ) (n : ℕ) : ℝ := Int.fract (x*n)

@[simp] theorem f_zero (x : ℝ) : f x 0 = 0 := by simp [f]
theorem f_nonneg (x : ℝ) (i : ℕ) : 0 ≤ f x i := Int.fract_nonneg _
theorem f_lt (x : ℝ) (i : ℕ) : f x i < 1 := Int.fract_lt_one _

/-- The previous strictly smaller fractional part, as an order property. -/
def Prev (x : ℝ) (n m : ℕ) :=
  IsGreatest {i | i < n ∧ f x i < f x n} m

/-- P/L < x < Q/U, with determinant one. -/
structure Bracket (x : ℝ) (L U P Q : ℕ) : Prop where
  left : 0 < L
  right : 0 < U
  det : L*Q = U*P+1
  below : P < x*L
  above : x*U < Q

namespace Bracket
variable {x : ℝ} {L U P Q : ℕ} (h : Bracket x L U P Q)
include h

theorem unit :
    L * (Q - x*U) + U * (x*L - P) = 1 := by
  have d : (L : ℝ)*Q = U*P + (1 : ℝ) := by exact_mod_cast h.det
  linarith

theorem record {n : ℕ} (hp : 0 < n) (hn : n < L) :
    x*L-P < f x n := by
  let z : ℤ := n * (Q : ℤ) - U * ⌊x*n⌋
  have he : (z : ℝ) = n*(Q-x*U) + U * f x n := by
    unfold z f Int.fract
    push_cast
    ring
  have hz : (0 : ℝ) < z := by
    rw [he]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by exact_mod_cast hp) (sub_pos.mpr h.above))
      (mul_nonneg (Nat.cast_nonneg U) (f_nonneg x n))
  have hz' : 1 ≤ z := by
    have : (0 : ℤ) < z := by exact_mod_cast hz
    omega
  have hr : (1 : ℝ) ≤ z := by exact_mod_cast hz'
  have ht := mul_lt_mul_of_pos_right
    (show (n : ℝ) < L by exact_mod_cast hn) (sub_pos.mpr h.above)
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg U)
  linarith [h.unit]

/-- Before U no fractional part wraps past 1 when shifted by xL-P. -/
theorem nowrap {n : ℕ} (hn : n < U) : (x*L-P) + f x n < 1 := by
  let t : ℤ := ⌊x*n⌋+1
  let u : ℤ := n * (Q : ℤ) - U*t
  let v : ℤ := L*t - n*(P : ℤ)
  have hu : (u : ℝ) = n*(Q-x*U) - U*(1-f x n) := by
    unfold u t f Int.fract
    push_cast
    ring
  have hv : (v : ℝ) = n*(x*L-P) + L*(1-f x n) := by
    unfold v t f Int.fract
    push_cast
    ring
  have hd : (L : ℤ)*u + U*v = n := by
    have d : (L : ℤ)*Q = U*P + (1 : ℤ) := by exact_mod_cast h.det
    unfold u v
    linear_combination (n : ℤ)*d
  have hv' : (0 : ℝ) < v := by
    rw [hv]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr h.below).le)
      (mul_pos (by exact_mod_cast h.left) (sub_pos.mpr (f_lt x n)))
  have hv1 : (1 : ℤ) ≤ v := by
    have : (0 : ℤ) < v := by exact_mod_cast hv'
    omega
  have hum : u ≤ -1 := by
    have hv2 := mul_le_mul_of_nonneg_left hv1 (Int.natCast_nonneg U)
    have ht : (L : ℤ)*u < 0 := by omega
    have := neg_of_mul_neg_right ht (Int.natCast_nonneg L)
    omega
  have hs : (u : ℝ) ≤ -1 := by exact_mod_cast hum
  have ht := mul_pos (show 0 < (L : ℝ) by exact_mod_cast h.left) (sub_pos.mpr h.above)
  have ht' := mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr h.above).le
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg U)
  linarith [h.unit]

theorem translate {n : ℕ} (hn : n < U) : f x (L+n) = x*L-P + f x n := by
  have he : x * ((L+n : ℕ) : ℝ) = (x*L-P + f x n) + P + ⌊x*n⌋ := by
    unfold f Int.fract
    push_cast
    ring
  unfold f at *
  rw [he, Int.fract_add_intCast, Int.fract_add_natCast]
  exact Int.fract_eq_self.mpr
    ⟨add_nonneg (sub_pos.mpr h.below).le (f_nonneg x n), h.nowrap hn⟩

theorem value : f x L = x*L-P := by simpa using h.translate h.right

theorem first : Prev x L 0 := by
  refine ⟨⟨h.left, by rw [f_zero,h.value]; exact sub_pos.mpr h.below⟩, ?_⟩
  intro i hi
  by_contra! he
  exact (h.record he hi.1).not_ge (hi.2.le.trans h.value.le)

theorem copy {s m : ℕ} (hs : s < U) (hm : Prev x s m) : Prev x (L+s) (L+m) := by
  have hms := hm.1.1
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rw [h.translate (hms.trans hs), h.translate hs]
    exact add_lt_add_right hm.1.2 _
  · intro i hi
    by_cases e : i < L
    · omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
    have hj : j < s := Nat.lt_of_add_lt_add_left hi.1
    have he := hi.2
    rw [h.translate (hj.trans hs), h.translate hs] at he
    exact Nat.add_le_add_left (hm.2 ⟨hj,lt_of_add_lt_add_left he⟩) _

end Bracket

def OddF (k : ℕ) := Nat.fib (2*k+1)
def EvenF (k : ℕ) := Nat.fib (2*k+2)

@[simp] theorem OddF_zero : OddF 0 = 1 := rfl
@[simp] theorem EvenF_zero : EvenF 0 = 1 := rfl
theorem odd_pos (k : ℕ) : 0 < OddF k := Nat.fib_pos.mpr (by omega)
theorem even_pos (k : ℕ) : 0 < EvenF k := Nat.fib_pos.mpr (by omega)
theorem odd_next (k : ℕ) : OddF (k+1) = OddF k + EvenF k := by
  unfold OddF EvenF
  rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,Nat.fib_add_two]
theorem even_next (k : ℕ) : EvenF (k+1) = OddF (k+1) + EvenF k := by
  unfold OddF EvenF
  rw [show 2*(k+1)+2 = (2*k+2)+2 by omega, Nat.fib_add_two, Nat.add_comm,
    show 2*(k+1)+1 = 2*k+2+1 by omega]

theorem cassini (k : ℕ) : OddF k * OddF (k+1) = EvenF k * EvenF k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [odd_next (k+1), even_next, odd_next]
    rw [odd_next] at ih
    zify at *
    linear_combination ih

theorem bracket_phi (k : ℕ) : Bracket φ (OddF k) (EvenF k) (EvenF k) (OddF (k+1)) := by
  refine ⟨odd_pos _,even_pos _,cassini _,?_,?_⟩
  · have h := Real.fib_succ_sub_goldenRatio_mul_fib (2*k+1)
    have ht : ψ^(2*k+1) < 0 :=
      Odd.pow_neg (show Odd (2*k+1) from ⟨k,rfl⟩) Real.goldenConj_neg
    unfold OddF EvenF
    exact sub_neg.mp (h.trans_lt ht)
  · have h := Real.fib_succ_sub_goldenRatio_mul_fib (2*k+2)
    have ht : 0 < ψ^(2*k+2) := by
      rw [show 2*k+2 = 2*(k+1) by omega,pow_mul]
      exact pow_pos (sq_pos_of_ne_zero Real.goldenConj_ne_zero) _
    unfold OddF EvenF
    rw [show 2*(k+1)+1 = (2*k+2)+1 by omega]
    exact sub_pos.mp (ht.trans_eq h.symm)

theorem odd_strict : StrictMono OddF := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [odd_next]
  exact Nat.lt_add_of_pos_right (even_pos k)

theorem cover {n : ℕ} (hn : 0 < n) : ∃ k, OddF k ≤ n ∧ n < OddF (k+1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0,le_rfl,by change 1 < 2; omega⟩
  | succ n _ ih =>
    obtain ⟨k,hl,hu⟩ := ih
    by_cases he : n+1 < OddF (k+1)
    · exact ⟨k, by omega, he⟩
    have ht : OddF (k+1) < OddF (k+1+1) := odd_strict (Nat.lt_succ_self _)
    exact ⟨k+1,by omega,by omega⟩



/-- Index zero is the fixed point used to terminate iteration. -/
def a (x : ℝ) (n : ℕ) := sSup {i | i < n ∧ f x i < f x n}

@[simp] theorem a_zero (x : ℝ) : a x 0 = 0 := by simp [a]

variable {x : ℝ} {L U P Q s n : ℕ}

theorem positive (hx : Irrational x) (hn : 0 < n) : 0 < f x n :=
  Int.fract_pos.mpr ((hx.mul_natCast hn.ne').ne_int _)

theorem prev_a (hx : Irrational x) (hn : 0 < n) : Prev x n (a x n) := by
  let S : Set ℕ := {i | i < n ∧ f x i < f x n}
  have hb : BddAbove S := ⟨n, fun _ h => h.1.le⟩
  have h0 : S.Nonempty := ⟨0,hn,by rw [f_zero]; exact positive hx hn⟩
  exact ⟨Nat.sSup_mem h0 hb, fun _ hi => le_csSup hb hi⟩

theorem zero_at (h : Bracket x L U P Q) : a x L = 0 :=
  IsGreatest.csSup_eq h.first

theorem recurrence (h : Bracket x L U P Q) (hx : Irrational x)
    (hs : 0 < s) (hu : s < U) : a x (L+s) = L + a x s :=
  IsGreatest.csSup_eq (h.copy hu (prev_a hx hs))

theorem record_criterion (h : Bracket x L U P Q) (hx : Irrational x)
    (ha : L ≤ n) (hb : n < L+U) : a x n = 0 ↔ n = L := by
  rcases ha.eq_or_lt with he|hl
  · subst n
    exact iff_of_true (zero_at h) rfl
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [recurrence h hx (by omega) (by omega)]
  have := h.left
  omega

/-- Specialization to all nonzero offsets in a golden-ratio block. -/
theorem block (k : ℕ) (hs : 0 < s) (hu : s < EvenF k) :
    a φ (OddF k+s) = OddF k + a φ s :=
  recurrence (bracket_phi k) Real.goldenRatio_irrational hs hu

/-- Sigrist's zero-set conjecture, indexed from n = 1. -/
theorem sigrist (hn : 0 < n) :
    a φ n = 0 ↔ ∃ k, n = Nat.fib (2*k+1) := by
  constructor
  · obtain ⟨k,hl,hu⟩ := cover hn
    rw [odd_next] at hu
    exact fun he => ⟨k,(record_criterion (bracket_phi k) Real.goldenRatio_irrational hl hu).mp he⟩
  · rintro ⟨k,rfl⟩
    exact zero_at (bracket_phi k)

/-- Refine the bracket at its mediant. Only the sum of the denominators
    enters the stopping rule. -/
theorem refine_bracket (hx : Irrational x) (h : Bracket x L U P Q) (hn : L ≤ n) :
    ∃ l u p q, Bracket x l u p q ∧ l ≤ n ∧ n < l+u := by
  suffices ∀ t l u p q : ℕ, Bracket x l u p q → l ≤ n → n < l+u+t →
      ∃ i j r s, Bracket x i j r s ∧ i ≤ n ∧ n < i+j by
    exact this n L U P Q h hn (by have := h.left; omega)
  intro t
  induction t with
  | zero => exact fun l u p q h ha hb => ⟨l,u,p,q,h,ha,hb⟩
  | succ t ih =>
    intro l u p q h ha hb
    by_cases hs : n < l+u
    · exact ⟨l,u,p,q,h,ha,hs⟩
    have hl := h.left
    have hu := h.right
    have hm := (hx.mul_natCast (show l+u ≠ 0 by omega)).ne_nat (p+q)
    rcases hm.lt_or_gt with e|e
    · refine ih l (l+u) p (p+q) ⟨hl,by omega,?_,h.below,e⟩ ha (by omega)
      nlinarith [h.det]
    · refine ih (l+u) u (p+q) q ⟨by omega,hu,?_,e,h.above⟩ (by omega) (by omega)
      nlinarith [h.det]

theorem full_cover (hp : 0 < x) (hx : Irrational x) (hn : 0 < n) :
    ∃ l u p q, Bracket x l u p q ∧ l ≤ n ∧ n < l+u := by
  have h : Bracket x 1 1 ⌊x⌋₊ (⌊x⌋₊+1) := by
    refine ⟨by simp,by simp,by simp,?_,?_⟩
    · simpa using (Nat.floor_le hp.le).lt_of_ne (hx.ne_nat _).symm
    · simpa using Nat.lt_floor_add_one x
  exact refine_bracket hx h hn

def LastRecord (x : ℝ) (n l : ℕ) :=
  IsGreatest {j | 0 < j ∧ j ≤ n ∧ a x j = 0} l

theorem last_record (h : Bracket x L U P Q) (hx : Irrational x)
    (ha : L ≤ n) (hb : n < L+U) : LastRecord x n L := by
  refine ⟨⟨h.left,ha,zero_at h⟩,?_⟩
  rintro j ⟨_,hj,he⟩
  by_contra! hl
  exact hl.ne ((record_criterion h hx hl.le (hj.trans_lt hb)).mp he).symm


/-- Greedy decomposition into record indices.  Each initial summand is
    the largest positive index of a new low that fits the remainder. -/
inductive Greedy (x : ℝ) : ℕ → List ℕ → Prop where
  | nil : Greedy x 0 []
  | cons {l s v} : LastRecord x (l+s) l → Greedy x s v → Greedy x (l+s) (l::v)

theorem greedy_exists (hp : 0 < x) (hx : Irrational x) (n : ℕ) :
    ∃ v, Greedy x n v := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 0 < n
    · obtain ⟨l,u,p,q,h,hl,hu⟩ := full_cover hp hx hn
      have := h.left
      obtain ⟨v,hv⟩ := ih (n-l) (by omega)
      rw [← Nat.add_sub_of_le hl]
      exact ⟨_,Greedy.cons (by rw [Nat.add_sub_of_le hl]; exact last_record h hx hl hu) hv⟩
    rw [show n=0 by omega]
    exact ⟨[],.nil⟩

theorem sum_eq {v} (h : Greedy x n v) : v.sum = n := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact (List.sum_cons).trans (congrArg (_ + ·) ih)

theorem record_step (hp : 0 < x) (hx : Irrational x)
    (h : LastRecord x (L+s) L) (hs : 0 < s) :
    a x (L+s) = L + a x s := by
  have hl := h.1.1
  obtain ⟨l,u,p,q,hb,ha,hc⟩ := full_cover hp hx (show 0 < L+s by omega)
  have e : l = L := IsGreatest.unique (last_record hb hx ha hc) h
  subst l
  exact recurrence hb hx hs (by omega)

theorem pos_of_cons {v : List ℕ} (h : Greedy x n (L::v)) : 0 < n := by
  cases h with
  | cons hl _ =>
    have := hl.1.1
    omega

/-- One application deletes exactly the last summand. -/
theorem drop (hp : 0 < x) (hx : Irrational x) {v} (h : Greedy x n v) :
    Greedy x (a x n) v.dropLast := by
  induction h with
  | nil => rw [a_zero]; exact .nil
  | @cons l s v hr hv ih =>
    cases v with
    | nil =>
      have hs : s = 0 := (sum_eq hv).symm
      rw [hs, Nat.add_zero, hr.1.2.2]
      exact .nil
    | cons i v =>
      have hs := pos_of_cons hv
      rw [List.dropLast_cons_cons, record_step hp hx hr hs]
      refine .cons ?_ ih
      refine ⟨⟨hr.1.1,by omega,hr.1.2.2⟩,?_⟩
      rintro j ⟨hj,hb,he⟩
      have ha := (prev_a hx hs).1.1
      exact hr.2 ⟨hj,by omega,he⟩

theorem erase_formula (hp : 0 < x) (hx : Irrational x) {v} (h : Greedy x n v) :
    a x n = v.dropLast.sum := (sum_eq (drop hp hx h)).symm

/-- Iterating as many times as there are summands is necessary and sufficient. -/
theorem steps (hp : 0 < x) (hx : Irrational x) {v} (h : Greedy x n v) (t : ℕ) :
    (a x)^[t] n = 0 ↔ v.length ≤ t := by
  induction t generalizing n v with
  | zero =>
    rw [Function.iterate_zero_apply]
    cases h with
    | nil => simp
    | cons hl _ =>
      have := hl.1.1
      rw [List.length_cons]
      omega
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih (drop hp hx h), List.length_dropLast]
    omega

theorem odd_records {m : ℕ} :
    LastRecord φ n m ↔ IsGreatest {j | j ≤ n ∧ ∃ k, j = OddF k} m := by
  have he : {j | 0 < j ∧ j ≤ n ∧ a φ j = 0} = {j | j ≤ n ∧ ∃ k, j = OddF k} := by
    ext j
    constructor
    · rintro ⟨hj,hb,hh⟩
      exact ⟨hb,(sigrist hj).mp hh⟩
    · rintro ⟨hb,k,rfl⟩
      exact ⟨odd_pos _,hb,zero_at (bracket_phi k)⟩
  rw [LastRecord,he]

/-- Full predecessor and stopping time from the same list. -/
theorem golden_rule (hn : 0 < n) :
    ∃ v, Greedy φ n v ∧ v.sum = n ∧ Prev φ n v.dropLast.sum ∧
      ∀ t, (a φ)^[t] n = 0 ↔ v.length ≤ t := by
  have hp := Real.goldenRatio_pos
  have hx := Real.goldenRatio_irrational
  obtain ⟨v,hv⟩ := greedy_exists hp hx n
  refine ⟨v,hv,sum_eq hv,?_,steps hp hx hv⟩
  rw [← erase_formula hp hx hv]
  exact prev_a hx hn

#print axioms golden_rule
#print axioms Bracket.record
#print axioms Bracket.nowrap
#print axioms Bracket.copy
#print axioms block
#print axioms sigrist
#print axioms full_cover
#print axioms greedy_exists
#print axioms erase_formula
#print axioms steps
#print axioms odd_records

end
end GoldenPredecessor
end
