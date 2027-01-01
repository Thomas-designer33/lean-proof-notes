/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A380385. Mats Granvik's triangle, with the first column
  initialized separately as in the program supplied with the question.
-/
module
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace PentagonalRows
noncomputable section
open Finset PowerSeries Filter

abbrev Table := ℕ → ℕ → ℤ

/-- The k=1 initial column is prescribed for every n. In the two sums
    the index runs from one, written in Lean as i+1. -/
def Recurs (T : Table) : Prop :=
  (∀ n, T n 1 = if n = 1 then 1 else 0) ∧
  ∀ n k, T n (k+2) = if k+2 ≤ n then
    (∑ i ∈ range (k+1), T (n-(i+1)) (k+1)) -
    (∑ i ∈ range (n-1), T (n-(i+1)) (k+2)) else 0

variable {T S : Table}

theorem unique (hT : Recurs T) (hS : Recurs S) (n k : ℕ) :
    T n (k+1) = S n (k+1) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    cases k with
    | zero => rw [hT.1,hS.1]
    | succ k =>
      rw [hT.2,hS.2]
      split
      · exact congrArg₂ (· - ·)
          (sum_congr rfl (fun i _ => ih _ (by omega : n-(i+1) < n) k))
          (sum_congr rfl (fun i _ => ih _ (by omega : n-(i+1) < n) (k+1)))
      · rfl

def block (k : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range k, (1-X^(i+1))
def column (k : ℕ) : ℤ⟦X⟧ := X^(k+1) * block k
def value (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => coeff n (column k)

theorem coefficient (n k : ℕ) :
    value n (k+1) = if k+1 ≤ n then coeff (n-(k+1)) (block k) else 0 :=
  coeff_X_pow_mul' _ _ _

theorem above {n k : ℕ} (h : n < k+1) : value n (k+1) = 0 := by
  rw [coefficient,ite_eq_right (by omega)]

theorem first (n : ℕ) : value n 1 = if n = 1 then 1 else 0 := by
  change coeff n (column 0) = _
  simp [column,block,coeff_X]

theorem next_block (k : ℕ) : block (k+1) = block k * (1-X^(k+1)) := by
  unfold block
  rw [prod_range_succ]

theorem next_column (k : ℕ) :
    column (k+1) = X * column k - X^(k+2) * column k := by
  unfold column
  rw [next_block,pow_succ X (k+1)]
  ring

theorem difference (n k : ℕ) :
    value (n+1) (k+2) = value n (k+1) - value (n-(k+1)) (k+1) := by
  change coeff (n+1) (column (k+1)) = coeff n (column k) - coeff (n-(k+1)) (column k)
  have hx : coeff (n+1) (X * column k) = coeff n (column k) := by
    simp
  rw [next_column,map_sub,hx,coeff_X_pow_mul']
  split
  · rw [show n+1-(k+2) = n-(k+1) by omega]
  · rw [show n-(k+1) = 0 by omega]
    have : coeff 0 (column k) = 0 := above (n := 0) (k := k) (by omega)
    rw [this]


/-- A backwards sum, including the entry at n. -/
def window (n b k : ℕ) := ∑ i ∈ range b, value (n-i) k

theorem shift_window (n b k : ℕ) :
    window (n+1) (b+1) k = value (n+1) k + window n b k := by
  unfold window
  rw [sum_range_succ']
  simp [add_comm]

theorem grow_window (n b k : ℕ) :
    window n (b+1) k = window n b k + value (n-b) k := by
  unfold window
  rw [sum_range_succ]

/-- The running sum down a column is a sliding window in the previous one. -/
theorem balance (n k : ℕ) :
    window (n+1) (n+1) (k+2) = window n (k+1) (k+1) := by
  induction n with
  | zero =>
    rw [shift_window]
    have h0 : value 0 (k+1) = 0 := above (by omega)
    have h1 : value 1 (k+2) = 0 := above (by omega)
    simp [window,h0,h1]
  | succ n ih =>
    rw [shift_window,ih,difference,shift_window n k,
      grow_window n k, Nat.succ_sub_succ_eq_sub]
    ring

theorem satisfies : Recurs value := by
  refine ⟨first,?_⟩
  intro n k
  split
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have h := balance t k
    rw [shift_window] at h
    unfold window at h
    simp only [Nat.succ_sub_succ_eq_sub]
    exact eq_sub_of_add_eq h
  · exact above (by omega)

/-- Granvik's coefficient formula for the entire array. -/
theorem granvik_entry (hT : Recurs T) {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    T n k = coeff (n-k) (∏ i ∈ range (k-1), (1-X^(i+1) : ℤ⟦X⟧)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [unique hT satisfies,coefficient,ite_eq_left hn]
  rfl

/-- Successive columns are differences of finite Euler products. -/
theorem cut (k : ℕ) : column k = block k - block (k+1) := by
  rw [next_block]
  unfold column
  ring

theorem partial_row (hT : Recurs T) (n b : ℕ) :
    (∑ k ∈ range b, T n (k+1)) = coeff n (1 - block b) := by
  have h (k : ℕ) : T n (k+1) = coeff n (block k) - coeff n (block (k+1)) := by
    rw [unique hT satisfies,value,cut,map_sub]
  simp only [h]
  rw [sum_range_sub',map_sub]
  simp [block]

theorem stable (n b : ℕ) (hb : n ≤ b) : coeff n (block b) = coeff n (block n) := by
  induction b, hb using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    have h : value n (b+1) = 0 := above (by omega)
    rw [value,cut,map_sub,ih] at h
    exact (sub_eq_zero.mp h).symm

/-- Terms of degree n stabilize as soon as the nth factor is included.
    Mathlib's pentagonal theorem identifies the stabilized coefficient. -/
theorem stabilized (n : ℕ) :
    coeff n (block n) = coeff n (pentagonalSeries ℤ) := by
  have h := tendsto_finset_range.eventually (coeff_prod_one_sub_X_pow_eventually_eq ℤ n)
  obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop n).and h).exists
  exact (stable n k hk).symm.trans he

def row (T : Table) (n : ℕ) := ∑ k ∈ range n, T n (k+1)

/-- OEIS A380385 has row sums equal to -A010815(n) in every positive row. -/
theorem granvik_row (hT : Recurs T) {n : ℕ} (hn : 0 < n) :
    row T n = -coeff n (pentagonalSeries ℤ) := by
  unfold row
  rw [partial_row hT,map_sub,coeff_one,ite_eq_right hn.ne',zero_sub,stabilized]

theorem signed (hT : Recurs T) {k : ℤ} (hk : 0 < pentagonal k) :
    row T (pentagonal k) = -(k.negOnePow : ℤ) := by
  rw [granvik_row hT hk, coeff_pentagonalSeries_pentagonal, Int.cast_id]

theorem support (hT : Recurs T) {n : ℕ} (hn : 0 < n) :
    row T n ≠ 0 ↔ ∃ k : ℤ, pentagonal k = n := by
  rw [granvik_row hT hn,neg_ne_zero]
  exact not_iff_comm.mp (coeff_pentagonalSeries_eq_zero_iff ℤ).symm

def indexOfRoot (t : ℤ) : ℤ :=
  if t%6 = 1 then -((t+1)/6) else (t+1)/6

theorem from_square {n : ℕ} {t : ℤ} (ht : t^2 = 24*n+1) :
    pentagonal (indexOfRoot t) = n := by
  have h2 : ¬ 2 ∣ t := by
    intro h
    have := h.mul_right t
    rw [← sq,ht] at this
    omega
  have h3 : ¬ 3 ∣ t := by
    intro h
    have := h.mul_right t
    rw [← sq,ht] at this
    omega
  let u := t/2
  have hu : t = 2*u+1 := by unfold u; omega
  have hne : u%3 ≠ 1 := by
    intro h
    exact h3 ⟨2*(u/3)+1,by omega⟩
  have hex : 6*indexOfRoot t-1 = t ∨ 6*indexOfRoot t-1 = -t := by
    unfold indexOfRoot
    by_cases h : u%3 = 0
    · have he : t = 6*(u/3)+1 := by omega
      rw [ite_eq_left (by omega)]
      right; omega
    · have he : t = 6*(u/3)+5 := by omega
      rw [ite_eq_right (by omega)]
      left; omega
  have he : (6*indexOfRoot t-1)^2 = t^2 := by
    rcases hex with h|h
    · rw [h]
    · rw [h,neg_sq]
  have h : (pentagonal (indexOfRoot t) : ℤ) = n := by
    linarith only [two_mul_natCast_pentagonal (indexOfRoot t),he,ht]
  exact_mod_cast h

theorem pentagonal_square {n : ℕ} :
    (∃ k : ℤ, pentagonal k = n) ↔ ∃ t : ℤ, t^2 = 24*n+1 := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨6*k-1,by linarith only [two_mul_natCast_pentagonal k]⟩
  · rintro ⟨t,ht⟩
    exact ⟨indexOfRoot t,from_square ht⟩

theorem square_test (hT : Recurs T) {n : ℕ} (hn : 0 < n) :
    row T n ≠ 0 ↔ ∃ t : ℤ, t^2 = 24*n+1 :=
  (support hT hn).trans pentagonal_square

def fast (n : ℕ) : ℤ :=
  let s := Nat.sqrt (24*n+1)
  if s^2 = 24*n+1 then -((indexOfRoot s).negOnePow : ℤ) else 0

theorem calculator (hT : Recurs T) {n : ℕ} (hn : 0 < n) : row T n = fast n := by
  let s := Nat.sqrt (24*n+1)
  change row T n = if s^2 = 24*n+1 then -((indexOfRoot s).negOnePow : ℤ) else 0
  split
  · rename_i hs
    have hp := from_square (n := n) (t := s) (by exact_mod_cast hs)
    have he := signed hT (k := indexOfRoot s) (hp.symm ▸ hn)
    rwa [hp] at he
  · rename_i hs
    by_contra h
    obtain ⟨t,ht⟩ := (square_test hT hn).mp h
    have ha : (t.natAbs : ℤ)^2 = 24*n+1 := by
      rw [Int.natCast_natAbs,sq_abs,ht]
    have hb : t.natAbs^2 = 24*n+1 := by exact_mod_cast ha
    have he : s = t.natAbs := by unfold s; rw [← hb,Nat.sqrt_eq']
    exact hs (he.symm ▸ hb)

#print axioms unique
#print axioms satisfies
#print axioms granvik_entry
#print axioms partial_row
#print axioms granvik_row
#print axioms signed
#print axioms square_test
#print axioms calculator

end
end PentagonalRows
end
