/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Fibonacci factors and the 1-ending words of Kimberling's induced order.
  A399022 and A344953. The two lists are computed by the same Fibonacci cuts.
-/
module
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.Rayleigh
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Hom.Set
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace FibonacciOffsets
open scoped goldenRatio symmDiff
open Finset

/-- Lengths 1, 2, 3, 5, 8, ... -/
def b (k : ℕ) := Nat.fib (k+2)
@[simp] theorem b_zero : b 0 = 1 := rfl
@[simp] theorem b_one : b 1 = 2 := rfl
theorem rec_b (k : ℕ) : b (k+2) = b (k+1) + b k := by
  unfold b
  rw [Nat.fib_add_two, Nat.add_comm]

theorem b_pos (k : ℕ) : 0 < b k := Nat.fib_pos.mpr (by omega)

theorem b_strict : StrictMono b := by
  refine strictMono_nat_of_lt_succ ?_
  rintro (_|k)
  · simp
  rw [rec_b]
  exact Nat.lt_add_of_pos_right (b_pos k)

theorem b_large (k : ℕ) : k < b k := by
  induction k with
  | zero => simp
  | succ k ih => exact (Nat.succ_le_of_lt ih).trans_lt (b_strict k.lt_succ_self)

theorem cover {n : ℕ} (h : 0 < n) : ∃ k, b k ≤ n ∧ n < b (k+1) := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨0, by simp, by simp⟩
  | succ n _ ih =>
    obtain ⟨k, hk, hl⟩ := ih
    by_cases hc : n+1 < b (k+1)
    · exact ⟨k, by omega, hc⟩
    have : b (k+1) < b (k+1+1) := b_strict (Nat.lt_succ_self (k+1))
    exact ⟨k+1, by omega, by omega⟩

/-- The finite Fibonacci words, with the letter zero encoded as false. -/
def w : ℕ → List Bool
  | 0 => [false]
  | 1 => [false, true]
  | k+2 => w (k+1) ++ w k

@[simp] theorem w_len (k : ℕ) : (w k).length = b k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih ih' => rw [w, List.length_append, ih', ih, rec_b]

theorem grows (k : ℕ) : ∃ t, w (k+1) = w k ++ t := by
  cases k with
  | zero => exact ⟨[true], rfl⟩
  | succ k => exact ⟨w k, by rw [w]⟩

theorem stable {i k l : ℕ} (hi : i < b k) (hk : k ≤ l) :
    (w l)[i]? = (w k)[i]? := by
  induction l, hk using Nat.le_induction with
  | base => rfl
  | succ l h ih =>
    obtain ⟨t, ht⟩ := grows l
    rw [ht, List.getElem?_append_left (by simpa using hi.trans_le (b_strict.monotone h)), ih]

def digit (i : ℕ) := (w i)[i]?.getD false

theorem read_at {i k : ℕ} (hi : i < b k) : digit i = (w k)[i]?.getD false := by
  unfold digit
  rcases le_total k i with h|h
  · rw [stable hi h]
  · rw [stable (b_large i) h]

theorem exchange (k : ℕ) :
    ∃ p : List Bool, ∃ x y : Bool, x ≠ y ∧
      w k ++ w (k+1) = p ++ [x,y] ∧ w (k+1) ++ w k = p ++ [y,x] := by
  induction k with
  | zero => exact ⟨[false], false, true, Bool.false_ne_true, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨p,x,y,hx,h1,h2⟩ := ih
    exact ⟨w (k+1) ++ p, y, x, hx.symm,
      by rw [show w (k+2) = w (k+1) ++ w k from rfl, List.append_assoc, h2],
      by rw [show w (k+2) = w (k+1) ++ w k from rfl, List.append_assoc, h1, List.append_assoc]⟩


/-- Exact agreement with the shift by b k.  The last comparison fails. -/
theorem shift {k i : ℕ} (hi : i+2 ≤ b (k+1)) :
    digit i = digit (b k + i) ↔ i+2 < b (k+1) := by
  obtain ⟨p,x,y,hx,h1,h2⟩ := exchange k
  have hl := congrArg List.length h1
  simp only [List.length_append, List.length_cons, List.length_nil, w_len] at hl
  have e : digit i = (w k ++ w (k+1))[b k + i]?.getD false := by
    rw [List.getElem?_append_right (by simp), w_len, Nat.add_sub_cancel_left]
    exact read_at (by omega)
  have f : digit (b k+i) = (w (k+1) ++ w k)[b k+i]?.getD false := by
    rw [read_at (k := k+2) (by rw [rec_b]; omega), w]
  rw [e, f, h1, h2]
  rcases lt_or_eq_of_le hi with h|h
  · have hp : b k+i < p.length := by omega
    rw [List.getElem?_append_left hp, List.getElem?_append_left hp]
    exact iff_of_true rfl h
  · have hp : b k+i = p.length := by omega
    rw [List.getElem?_append_right hp.ge, List.getElem?_append_right hp.ge, hp, Nat.sub_self]
    exact iff_of_false hx (by omega)

/-- Two equal length-n words followed by different letters. -/
theorem split_pair (n : ℕ) :
    ∃ a c, (∀ t < n, digit (a+t) = digit (c+t)) ∧ digit (a+n) ≠ digit (c+n) := by
  have hl := b_large (n+1)
  let a := b (n+1) - 2 - n
  have ha : a+n+2 = b (n+1) := by unfold a; omega
  refine ⟨a,b n + a, ?_, ?_⟩
  · intro t ht
    rw [Nat.add_assoc (b n)]
    exact (shift (by omega)).mpr (by omega)
  · rw [Nat.add_assoc (b n)]
    exact mt (shift (by omega)).mp (by omega)

def Same (n i j : ℕ) := ∀ t < n, digit (i+t) = digit (j+t)
def First (n i : ℕ) := ∀ j < i, ¬ Same n i j

theorem earliest (n i : ℕ) : ∃ j, First n j ∧ Same n i j := by
  classical
  have ex : ∃ j, Same n i j := ⟨i, fun _ _ => rfl⟩
  have h := Nat.find_spec ex
  exact ⟨_, fun j hj h' => Nat.find_min ex hj
    (fun t ht => (h t ht).trans (h' t ht)), h⟩

theorem grows_first {n i : ℕ} (h : First n i) : First (n+1) i :=
  fun j hj e => h j hj (fun t ht => e t (by omega))

theorem new_start (n : ℕ) : ∃ i, First (n+1) i ∧ ¬First n i := by
  obtain ⟨a,c,h,h'⟩ := split_pair n
  obtain ⟨i,hi,ei⟩ := earliest (n+1) a
  obtain ⟨j,hj,ej⟩ := earliest (n+1) c
  have ne : i ≠ j := by
    rintro rfl
    exact h' ((ei n (by omega)).trans (ej n (by omega)).symm)
  have s : Same n i j := fun t ht =>
    (ei t (by omega)).symm.trans ((h t ht).trans (ej t (by omega)))
  rcases ne.lt_or_gt with hl|hl
  · exact ⟨j,hj,fun g => g i hl (fun t ht => (s t ht).symm)⟩
  · exact ⟨i,hi,fun g => g j hl s⟩

theorem enough (n : ℕ) :
    ∃ s : Finset ℕ, s.card = n+1 ∧ ∀ i ∈ s, First n i := by
  induction n with
  | zero =>
    refine ⟨{0}, by simp, fun i hi j hj => ?_⟩
    simp only [mem_singleton] at hi
    omega
  | succ n ih =>
    obtain ⟨s,hs,hf⟩ := ih
    obtain ⟨i,hi,hn⟩ := new_start n
    have hx : i ∉ s := fun h => hn (hf i h)
    refine ⟨insert i s, by rw [card_insert_of_notMem hx, hs], ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact hi
    · exact grows_first (hf j h)



/-- Repetition of the prefix rules out all starts in a single interval. -/
theorem repeat_gap {k i n : ℕ} (lo : b k ≤ i) (hi : i+n+2 ≤ b (k+2)) :
    ¬ First n i := by
  have := b_pos k
  intro h
  apply h (i-b k) (by omega)
  intro t ht
  have h' : (i-b k+t)+2 < b (k+1) := by rw [rec_b] at hi; omega
  have e := (shift h'.le).mpr h'
  rw [show b k+(i-b k+t) = i+t by omega] at e
  exact e.symm

def Row (k n : ℕ) : Finset ℕ :=
  range (b k) ∪ Ico (b (k+2)-n-1) (b (k+1))

variable {k n i : ℕ}
theorem first_subset (hi : n < b (k+1)) (h : First n i) :
    i ∈ Row k n := by
  have hu : i < b (k+1) := by
    by_contra! he
    obtain ⟨l,hl,hr⟩ := cover ((b_pos _).trans_le he)
    have lt : b (k+1) ≤ b l := by
      exact b_strict.monotone (by
        by_contra! h'
        have := b_strict.monotone (show l+1 ≤ k+1 by omega)
        omega)
    exact repeat_gap hl (by rw [rec_b]; omega) h
  simp only [Row, mem_union, mem_range, mem_Ico]
  by_cases h' : b k ≤ i
  · have := mt (repeat_gap (n := n) h') (not_not.mpr h)
    omega
  · omega

theorem row_size (lo : b k ≤ n) (hi : n < b (k+1)) : (Row k n).card = n+1 := by
  have := rec_b k
  have hd : Disjoint (range (b k)) (Ico (b (k+2)-n-1) (b (k+1))) := by
    refine disjoint_left.mpr ?_
    simp only [mem_range, mem_Ico]
    omega
  rw [Row, card_union_of_disjoint hd, card_range, Nat.card_Ico]
  omega

/-- The whole nth row as a disjoint union of two consecutive runs. -/
theorem row_formula (lo : b k ≤ n) (hi : n < b (k+1)) :
    First n i ↔ i ∈ Row k n := by
  obtain ⟨s,hs,hf⟩ := enough n
  have sub : s ⊆ Row k n := fun _ h => first_subset hi (hf _ h)
  have e := eq_of_subset_of_card_le sub (by rw [row_size lo hi,hs])
  exact ⟨first_subset hi, fun h => hf _ (e.symm ▸ h)⟩

/-- The last new factor starts at b(k+1)-1. -/
theorem last_start (lo : b k ≤ n) (hi : n < b (k+1)) :
    IsGreatest {i | First n i} (b (k+1)-1) := by
  have := rec_b k
  constructor
  · change First n _
    rw [row_formula lo hi]
    simp only [Row, mem_union, mem_range, mem_Ico]
    omega
  · intro i h
    have hm := first_subset hi h
    simp only [Row, mem_union, mem_range, mem_Ico] at hm
    omega

noncomputable section

/-- An error estimate shared by the two Beatty maps. -/
theorem phi_bounds : 8/5 < φ ∧ φ < 13/8 := by
  have h := Real.goldenRatio_sq
  have h' := Real.one_lt_goldenRatio
  constructor
  · by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ φ + 3/5 by linarith)]
  · by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ φ + 5/8 by linarith)]

theorem approx (k : ℕ) :
    -(2/5 : ℝ) < b k * φ - b (k+1) ∧ b k * φ - b (k+1) < (1/4 : ℝ) := by
  obtain ⟨hp,hq⟩ := phi_bounds
  induction k with
  | zero =>
    simp only [Nat.zero_add,b_zero,b_one,Nat.cast_one,Nat.cast_ofNat]
    constructor <;> linarith
  | succ k ih =>
    have e : b (k+1) * φ - b (k+2) = - (b k * φ - b (k+1)) * (φ-1) := by
      rw [rec_b, Nat.cast_add]
      linear_combination (b k : ℝ) * Real.goldenRatio_sq
    rw [show k+1+1 = k+2 from rfl, e]
    constructor
    · nlinarith [mul_pos (sub_pos.mpr ih.2) (sub_pos.mpr Real.one_lt_goldenRatio)]
    · nlinarith [mul_pos (sub_pos.mpr ih.1) (sub_pos.mpr Real.one_lt_goldenRatio)]


/-- Prepending a letter sends the parent at position m to this Beatty position. -/
def child (r : ℝ) (m : ℕ) : ℕ := ⌊((m+1 : ℕ) : ℝ) * r⌋₊

theorem cut_rule {r : ℝ} {x y m : ℕ} (hr : 1 < r)
    (hl : -1 ≤ x*r - y) (hu : x*r - y < r-1) :
    y ≤ child r m + 1 ↔ x ≤ m+1 := by
  have hp : 0 ≤ ((m+1 : ℕ) : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h1 : (child r m : ℝ) ≤ ((m+1 : ℕ) : ℝ)*r := Nat.floor_le hp
  have h2 : ((m+1 : ℕ) : ℝ)*r < (child r m : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · intro hy
    by_contra! hx
    have h : ((m+1 : ℕ) : ℝ) + 1 ≤ x := by exact_mod_cast hx
    have h' : (y : ℝ) ≤ child r m + (1:ℝ) := by exact_mod_cast hy
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ r by linarith)]
  · intro hx
    by_contra! hy
    have h : (x : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast hx
    have h' : (child r m : ℝ) + 1 + 1 ≤ y := by exact_mod_cast hy
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ r by linarith)]

def Scale (r : ℝ) (d : ℕ) := (r = φ ∧ d = 1) ∨ (r = φ+1 ∧ d = 2)

theorem cuts {r : ℝ} {d : ℕ} (h : Scale r d) (k m : ℕ) :
    (b (k+d) ≤ child r m + 1 ↔ b k ≤ m+1) ∧
    (2*b (k+d) ≤ child r m + 1 ↔ 2*b k ≤ m+1) := by
  have e : b k * r - b (k+d) = b k * φ - b (k+1) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · rw [rec_b, Nat.cast_add]; ring
  have hr : 8/5 < r := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith [phi_bounds.1]
  obtain ⟨hl,hu⟩ := approx k
  constructor
  · apply cut_rule <;> linarith
  · apply cut_rule <;> push_cast <;> linarith

/-- Positions are one-based. In coordinates m+1 the marked intervals are
    [b(k+1),2*b(k)), with the k=0 interval empty. -/
def Marked (m : ℕ) := ∃ k, b (k+1) ≤ m+1 ∧ m+1 < 2*b k

theorem on_band {m : ℕ} (ha : b (k+1) ≤ m+1) (hb : m+1 < b (k+2)) :
    Marked m ↔ m+1 < 2*b k := by
  refine ⟨?_, fun h => ⟨k,ha,h⟩⟩
  rintro ⟨l,hl,hr⟩
  have h : l ≤ k := by
    by_contra! h
    have := b_strict.monotone (show k+2 ≤ l+1 by omega)
    omega
  have := b_strict.monotone h
  omega

theorem on_child {r : ℝ} {d m : ℕ} (h : Scale r d) (hm : 0 < m) :
    Marked (child r m) ↔ Marked m := by
  obtain ⟨k,hk,hl⟩ := cover (show 0 < m+1 by omega)
  cases k with
  | zero => simp at hl; omega
  | succ k =>
    have ha : b (k+1) ≤ m+1 := hk
    have hb : m+1 < b (k+2) := hl
    have ha' : b (k+d+1) ≤ child r m + 1 := by
      rw [show k+d+1=k+1+d by omega]
      exact (cuts h (k+1) m).1.mpr ha
    have hb' : child r m + 1 < b (k+d+2) := by
      rw [show k+d+2=k+2+d by omega, ← not_le, (cuts h (k+2) m).1]
      exact not_le.mpr hb
    rw [on_band ha' hb', on_band ha hb, ← not_le, (cuts h k m).2, not_le]

theorem at_one : ¬Marked 1 := by
  rw [on_band (k := 0) (by rfl) (by change 2 < 3; omega)]
  simp

theorem at_two : Marked 2 := ⟨1, by rfl, by change 3 < 4; omega⟩


theorem holder : Real.HolderConjugate φ (φ+1) := by
  refine Real.holderConjugate_iff.mpr ⟨Real.one_lt_goldenRatio, ?_⟩
  rw [← Real.goldenRatio_sq, ← inv_pow, Real.inv_goldenRatio]
  nlinarith [Real.goldenConj_sq]

theorem grows_child {r : ℝ} (hr : 1 < r) (p : ℕ) : p < child r p := by
  show p+1 ≤ ⌊((p+1 : ℕ) : ℝ) * r⌋₊
  apply Nat.le_floor
  exact le_mul_of_one_le_right (by positivity) hr.le

theorem from_beatty {r : ℝ} {m : ℕ} (hm : 2 < m) (hl : 1 < r) (hu : r < 3)
    (h : (m : ℤ) ∈ {beattySeq r z | z > 0}) :
    ∃ p, 0 < p ∧ p < m ∧ child r p = m := by
  obtain ⟨z,hz,he⟩ := h
  let p := z.toNat - 1
  have hp : ((p+1 : ℕ) : ℤ) = z := by unfold p; omega
  have hc : child r p = m := by
    unfold child
    have hs : 0 ≤ ((p+1 : ℕ) : ℝ) * r :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_floor_eq_floor hs]
    unfold beattySeq at he
    rw [← hp,Int.cast_natCast] at he
    exact he
  refine ⟨p,?_,(grows_child hl p).trans_eq hc,hc⟩
  by_contra! hn
  have h0 : p = 0 := by omega
  rw [child, h0, zero_add, Nat.cast_one, one_mul] at hc
  have : ⌊r⌋₊ < 3 := (Nat.floor_lt (by linarith)).mpr (by norm_num; exact hu)
  omega

/-- The two Beatty sequences cover the positive integers. -/
theorem parent {m : ℕ} (hm : 2 < m) :
    ∃ (r : ℝ) (d p : ℕ), Scale r d ∧ 0 < p ∧ p < m ∧ child r p = m := by
  have hz : (m : ℤ) ∈ {beattySeq φ z | z > 0} ∆ {beattySeq (φ+1) z | z > 0} := by
    rw [Real.goldenRatio_irrational.beattySeq_symmDiff_beattySeq_pos holder]
    change 0 < (m : ℤ)
    omega
  have hl := Real.one_lt_goldenRatio
  have hu := Real.goldenRatio_lt_two
  rcases Set.mem_symmDiff.mp hz with ⟨h,_⟩|⟨h,_⟩
  · obtain ⟨p,hp,lt,e⟩ := from_beatty hm hl (by linarith) h
    exact ⟨φ,1,p,Or.inl ⟨rfl,rfl⟩,hp,lt,e⟩
  · obtain ⟨p,hp,lt,e⟩ := from_beatty hm (by linarith) (by linarith) h
    exact ⟨φ+1,2,p,Or.inr ⟨rfl,rfl⟩,hp,lt,e⟩

/-- The induced ordering in A341258, with positions starting at one.
    The (p+1)st occurrence of a leading letter is formed by prefixing
    that letter to the word at position p. -/
inductive At : ℕ → List Bool → Prop where
  | zero : At 1 [false]
  | one : At 2 [true]
  | left {p v} : At p v → At (child φ p) (false :: v)
  | right {p v} : At p v → At (child (φ+1) p) (true :: v)

theorem exists_word {m : ℕ} (hm : 0 < m) : ∃ v, At m v := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : 2 < m
    · obtain ⟨r,d,p,hs,hp,lt,e⟩ := parent h
      obtain ⟨v,hv⟩ := ih p lt hp
      rw [← e]
      rcases hs with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact ⟨_,hv.left⟩
      · exact ⟨_,hv.right⟩
    rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
    · exact ⟨_,At.zero⟩
    · exact ⟨_,At.one⟩

theorem valid {m v} (h : At m v) : 0 < m ∧ v ≠ [] := by
  cases h with
  | zero | one => simp
  | @left p v _ => exact ⟨Nat.zero_le p |>.trans_lt (grows_child Real.one_lt_goldenRatio p), by simp⟩
  | @right p v _ =>
    exact ⟨Nat.zero_le p |>.trans_lt
      (grows_child (by linarith [Real.one_lt_goldenRatio]) p), by simp⟩

theorem last_cons {v : List Bool} (a : Bool) (hv : v ≠ []) :
    (a::v).getLast? = v.getLast? := by
  cases v with
  | nil => contradiction
  | cons x v => exact List.getLast?_cons_cons

theorem ending {m v} (h : At m v) : v.getLast? = some true ↔ Marked m := by
  induction h with
  | zero => exact iff_of_false (by simp) at_one
  | one => exact iff_of_true rfl at_two
  | left h ih =>
    rw [last_cons _ (valid h).2, ih,
      on_child (d := 1) (Or.inl ⟨rfl,rfl⟩) (valid h).1]
  | right h ih =>
    rw [last_cons _ (valid h).2, ih,
      on_child (d := 2) (Or.inr ⟨rfl,rfl⟩) (valid h).1]

def EndsOne (m : ℕ) := ∃ v, At m v ∧ v.getLast? = some true

theorem ends_iff (m : ℕ) : EndsOne m ↔ Marked m := by
  constructor
  · rintro ⟨v,hv,e⟩
    exact (ending hv).mp e
  · intro h
    have hm : 0 < m := by
      obtain ⟨j,hj,_⟩ := h
      have := b_large (j+1)
      omega
    obtain ⟨v,hv⟩ := exists_word hm
    exact ⟨v,hv,(ending hv).mpr h⟩


/-- A399022 counts offsets from zero. A344953 numbers its terms from one. -/
def T (n j : ℕ) := Nat.nth (First n) j
def A344953 (n : ℕ) := Nat.nth EndsOne (n-1)

theorem last_T (lo : b k ≤ n) (hi : n < b (k+1)) : T n n = b (k+1)-1 := by
  have he : Set.ofPred (First n) = ↑(Row k n) := Set.ext (fun _ => row_formula lo hi)
  have hf : (Set.ofPred (First n)).Finite := he ▸ (Row k n).finite_toSet
  have ht : hf.toFinset = Row k n := by
    ext j
    rw [Set.Finite.mem_toFinset,he,mem_coe]
  have hc : hf.toFinset.card = n+1 := by rw [ht,row_size lo hi]
  have hn : n < hf.toFinset.card := by omega
  have hg := last_start lo hi
  apply le_antisymm (hg.2 (Nat.nth_mem_of_lt_card hf hn))
  obtain ⟨a,ha,ea⟩ := Nat.exists_lt_card_finite_nth_eq hf hg.1
  rw [← ea]
  exact Nat.nth_le_nth_of_lt_card hf (by omega) hn

def cut (j : ℕ) := (cover (Nat.succ_pos j)).choose

theorem cut_spec (j : ℕ) : b (cut j) ≤ j+1 ∧ j+1 < b (cut j+1) :=
  (cover (Nat.succ_pos j)).choose_spec

theorem cut_eq {j : ℕ} (lo : b k ≤ j+1) (hi : j+1 < b (k+1)) : cut j = k := by
  obtain ⟨ha,hb⟩ := cut_spec j
  have := b_strict.lt_iff_lt.mp (ha.trans_lt hi)
  have := b_strict.lt_iff_lt.mp (lo.trans_lt hb)
  omega

/-- The increasing enumeration, internally indexed from zero. -/
def pos (j : ℕ) := j + b (cut j + 1)

theorem pos_mono : StrictMono pos := by
  intro i j h
  obtain ⟨ha,_⟩ := cut_spec i
  obtain ⟨_,hb⟩ := cut_spec j
  have := b_strict.lt_iff_lt.mp (ha.trans_lt (show i+1 < b (cut j+1) by omega))
  have he := b_strict.monotone (show cut i+1 ≤ cut j+1 by omega)
  unfold pos
  omega

theorem pos_range : Set.range pos = Set.ofPred EndsOne := by
  ext m
  change (∃ j, pos j = m) ↔ EndsOne m
  rw [ends_iff]
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨h1,h2⟩ := cut_spec j
    have : b (cut j+1+1) = b (cut j+1) + b (cut j) := rec_b (cut j)
    exact ⟨cut j + 1, by unfold pos; omega, by unfold pos; omega⟩
  · rintro ⟨k,h1,h2⟩
    cases k with
    | zero => simp at h1 h2; omega
    | succ k =>
      have h3 : b (k+1) + b k ≤ m+1 := by simpa only [rec_b] using h1
      have h4 : m+1 < 2*b (k+1) := h2
      have := b_pos k
      have hk : cut (m-b (k+1)) = k := cut_eq (by omega) (by omega)
      exact ⟨m-b (k+1), by rw [pos,hk]; omega⟩

theorem list_positions : Nat.nth EndsOne = pos := by
  have hf : (Set.ofPred EndsOne).Infinite := by
    rw [← pos_range]
    exact Set.infinite_range_of_injective pos_mono.injective
  exact (Nat.nth_strictMono hf).eq_of_range_eq pos_mono
    ((Nat.range_nth_of_infinite hf).trans pos_range.symm)

theorem position_formula (lo : b k ≤ n) (hi : n < b (k+1)) :
    A344953 n = n + b (k+1) - 1 := by
  have := b_pos k
  have hk : cut (n-1) = k := cut_eq (by omega) (by omega)
  rw [A344953, list_positions, pos, hk]
  omega

/-- The empirical identity in the formula field of A399022. -/
theorem sigrist (hn : 0 < n) : T n n + n = A344953 n := by
  obtain ⟨k,lo,hi⟩ := cover hn
  rw [last_T lo hi, position_formula lo hi]
  omega

#print axioms row_formula
#print axioms row_size
#print axioms last_T
#print axioms on_child
#print axioms exists_word
#print axioms ends_iff
#print axioms position_formula
#print axioms sigrist

end
end FibonacciOffsets
end
