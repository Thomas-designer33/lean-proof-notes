/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A163940. The alternating factorial tail and the row recurrence.
  We characterize the original entries by their right-column generating functions.
-/
module
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace StirlingTail
open Finset

def S (n r : ℕ) : ℤ := n.stirlingSecond r

lemma S_next (n r : ℕ) : S (n+1) (r+1) = (r+1:ℤ)*S n (r+1)+S n r := by
  simp [S, Nat.stirlingSecond_succ_succ]

lemma S_out {n r : ℕ} (h : n < r) : S n r = 0 := by
  rw [S, Nat.stirlingSecond_eq_zero_of_lt h, Nat.cast_zero]

/-- r is measured from the right. -/
def B : ℕ → ℕ → ℤ
  | 0, r => S 0 r
  | n+1, r => S (n+1) r + r * B n r

lemma B_out {n r : ℕ} (h : n < r) : B n r = 0 := by
  induction n with
  | zero => rw [B, S_out h]
  | succ n ih => rw [B, S_out h, ih (by omega), mul_zero, add_zero]

lemma B_diag (n : ℕ) : B n n = 1 := by
  cases n with
  | zero => simp [B, S]
  | succ n => rw [B, B_out (Nat.lt_succ_self n), mul_zero, add_zero, S,
                    Nat.stirlingSecond_self, Nat.cast_one]

section Columns
open PowerSeries
def column (f : ℕ → ℕ → ℤ) (r : ℕ) : PowerSeries ℤ := mk fun j => f (r+j) r
def factor (r : ℕ) : PowerSeries ℤ := 1 - C (r:ℤ) * X

lemma peel (f : ℕ → ℕ → ℤ) (r j : ℕ) :
    coeff (j+1) (factor r * column f r) =
      f (r+(j+1)) r - r * f (r+j) r := by
  rw [factor, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul]
  simp [column]

lemma drop_B (r : ℕ) : factor r * column B r = column S r := by
  ext j
  cases j with
  | zero => simp [factor, column, B_diag, S, Nat.stirlingSecond_self]
  | succ j =>
    rw [peel, ← Nat.add_assoc r j 1, B, add_sub_cancel_right]
    simp [column, Nat.add_assoc]

lemma drop_S (r : ℕ) : factor (r+1) * column S (r+1) = column S r := by
  ext j
  cases j with
  | zero => simp [factor, column, S, Nat.stirlingSecond_self]
  | succ j =>
    rw [peel, ← Nat.add_assoc (r+1) j 1, S_next, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    simp [column, Nat.add_assoc, Nat.add_comm 1 j]

lemma standardColumn (r : ℕ) : (∏ i ∈ range r, factor (i+1)) * column S r = 1 := by
  induction r with
  | zero =>
    rw [prod_range_zero, one_mul]
    ext j
    cases j <;> simp [column, S]
  | succ r ih =>
    rw [prod_range_succ, mul_assoc, drop_S, ih]

theorem rightColumn (r : ℕ) :
    ((∏ i ∈ range r, factor (i+1)) * factor r) * column B r = 1 := by
  rw [mul_assoc, drop_B, standardColumn]

end Columns

def weight (j : ℕ) : ℤ := (-1)^j * j.factorial
def tail (n r m : ℕ) : ℤ := ∑ j ∈ range m, weight j * S n (r+j+1)

/-- With no truncation assumption, only the endpoint can survive. -/
theorem telescope (n r m : ℕ) :
    tail (n+1) r m = S n r + r * tail n r m - weight m * S n (r+m) := by
  induction m with
  | zero => simp [tail, weight]
  | succ m ih =>
    have w : weight (m+1) = -(m+1:ℤ)*weight m := by
      unfold weight
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      ring
    unfold tail at *
    rw [sum_range_succ, sum_range_succ, S_next, w, ← Nat.add_assoc r m 1]
    push_cast
    linear_combination ih

lemma tail_eq (a r m : ℕ) (ha : a < r+m) : tail (a+1) r m = B a r := by
  induction a with
  | zero => rw [telescope, S_out ha, mul_zero, sub_zero, B]
            have hz : tail 0 r m = 0 := sum_eq_zero fun i _ => by rw [S_out (by omega), mul_zero]
            rw [hz, mul_zero, add_zero]
  | succ a ih =>
    rw [telescope, S_out ha, mul_zero, sub_zero, ih (by omega), B]


/-- Explicit formula in the indexing of the entry. -/
theorem bala (n k : ℕ) (hk : k ≤ n) :
    B n (n-k) = S n (n-k) + ((n-k:ℕ):ℤ) *
      ∑ j ∈ range k, (-1:ℤ)^j * j.factorial * S n (n+1+j-k) := by
  have e : B n (n-k) = S n (n-k) + ((n-k:ℕ):ℤ) * tail n (n-k) k := by
    cases n with
    | zero =>
      rw [B, Nat.zero_sub, Nat.cast_zero, zero_mul, add_zero]
    | succ n =>
      have h := tail_eq n (n+1-k) k (by omega)
      rw [B, h]
  rw [e]
  congr 2
  exact sum_congr rfl fun j _ => by rw [show n-k+j+1 = n+1+j-k by omega]; rfl

/-- Two adjacent versions of the binomial transform. -/
def T (f : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, (n.choose (i+1) : ℤ) * f i
def U (f : ℕ → ℤ) (n : ℕ) := f 0 + T (fun j => f (j+1)) n

lemma T_step (f : ℕ → ℤ) (n : ℕ) : T f (n+1) = T f n + U f n := by
  have h : ∑ i ∈ range (n+1), (n.choose (i+1) : ℤ) * f i = T f n := by
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
        zero_mul, add_zero]
    rfl
  unfold T U
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib]
  rw [h, sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul]
  unfold T
  ring

lemma U_step (f : ℕ → ℤ) (n : ℕ) :
    U f (n+1) = U f n + U (fun j => f (j+1)) n := by
  rw [U, T_step, ← add_assoc]
  rfl

lemma T_add (f g : ℕ → ℤ) (a : ℤ) (n : ℕ) :
    T (fun j => f j + a*g j) n = T f n + a*T g n := by
  simp only [T, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

lemma U_add (f g : ℕ → ℤ) (a : ℤ) (n : ℕ) :
    U (fun j => a*f j + g j) n = a*U f n + U g n := by
  simp only [U, T, mul_add, sum_add_distrib, mul_sum]
  simp only [mul_left_comm (a := a)]
  ring

lemma U_S (n r : ℕ) : U (fun i => S i r) n = S (n+1) (r+1) := by
  induction n generalizing r with
  | zero => simp [U, T, S, Nat.stirlingSecond_succ_succ]
  | succ n ih =>
    cases r with
    | zero => simp [U, T, S, Nat.stirlingSecond_one_right]
    | succ r =>
      rw [U_step, ih]
      have shift : (fun i => S (i+1) (r+1)) =
          (fun i => ((r:ℤ)+1)*S i (r+1) + S i r) := funext fun i => S_next i r
      rw [shift, U_add, ih, ih, S_next (n+1) (r+1)]
      push_cast
      ring

/-- The Pascal step for the right-indexed entries. -/
theorem transform (n r : ℕ) : B n (r+1) = T (fun i => B i r) n := by
  induction n with
  | zero => simp [B, S, T]
  | succ n ih =>
    have u : U (fun i => B i r) n =
        S (n+1) (r+1) + (r:ℤ)*T (fun i => B i r) n := by
      rw [← U_S, U, U]
      simp only [B]
      rw [T_add]
      ring
    rw [B, T_step, u, ih]
    push_cast
    ring

variable {A : Type*} [CommRing A]

def row (n : ℕ) (x : A) : A := ∑ r ∈ range (n+1), (B n r : A) * x^(n-r)

lemma row0 (x : A) : row 0 x = 1 := by simp [row, B_diag]

theorem rowRec (n : ℕ) (x : A) :
    row (n+1) x =
      ∑ k ∈ range (n+1), ((n+1).choose (k+1) : A) * x^(n-k) * row k x := by
  have hz : B (n+1) 0 = 0 := by simp [B, S]
  rw [row, sum_range_succ', hz, Int.cast_zero, zero_mul, add_zero]
  simp only [transform, T, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    sum_mul, Nat.add_sub_add_right]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [row, mul_sum]
  refine (sum_subset (range_mono (Nat.succ_le_succ hk')) ?_).symm.trans ?_
  · intro r _ hr
    rw [mem_range] at hr
    rw [B_out (by omega : k < r), Int.cast_zero, mul_zero, zero_mul]
  · apply sum_congr rfl
    intro r hr
    have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
    rw [show n-r = n-k+(k-r) by omega, pow_add]
    ring

theorem balaRow (n : ℕ) (x : A) :
    row (n+1) x = ((n+1:ℕ):A)*x^n +
      ∑ j ∈ range n, ((n+1).choose (j+2) : A) * x^(n-(j+1)) * row (j+1) x := by
  rw [rowRec, sum_range_succ', Nat.choose_one_right, Nat.sub_zero, row0, mul_one, add_comm]

/-- A polynomial refinement of the row-sum conjecture in A040027. -/
theorem weightedRow (n : ℕ) (x : A) :
    row n x = ∑ k ∈ range (n+1), (S (n+1) (k+1) : A) * x^(n-k) *
      ∑ j ∈ range (k+1), (weight j : A)*x^j := by
  let f (r j : ℕ) := ((weight j * S (n+1) (r+j+1) : ℤ) : A) * x^(n-r)
  have e : row n x = ∑ r ∈ range (n+1), ∑ j ∈ range (n+1-r), f r j := by
    apply sum_congr rfl
    intro r hr
    rw [← tail_eq n r (n+1-r) (by omega), tail, Int.cast_sum, sum_mul]
  rw [e, ← sum_range_diag_flip]
  apply sum_congr rfl
  intro k hk
  rw [← sum_range_reflect (fun r => f r (k-r)), mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hk hj
  unfold f
  rw [Nat.add_sub_cancel, show k-(k-j) = j by omega, show k-j+j = k by omega,
    show n-(k-j) = n-k+j by omega, pow_add, Int.cast_mul]
  ring

theorem yanev (n : ℕ) :
    row n (1:ℤ) = ∑ k ∈ range (n+1), (∑ j ∈ range (k+1), (-1:ℤ)^j * j.factorial) *
      S (n+1) (k+1) := by
  rw [weightedRow]
  simp only [Int.cast_id, one_pow, mul_one, weight]
  exact sum_congr rfl fun k _ => mul_comm _ _

#print axioms weightedRow
#print axioms yanev
#print axioms rightColumn
#print axioms telescope
#print axioms bala
#print axioms U_S
#print axioms transform
#print axioms balaRow
end StirlingTail
end
