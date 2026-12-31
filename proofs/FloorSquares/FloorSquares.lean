/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A037915. Distinct values of floor(i^2/n) on 0 ≤ i ≤ n.
  A monotone sequence with a single change of slope is handled first.
-/
module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace FloorSquares
open Finset

def vals (f : ℕ → ℕ) (i : ℕ) := (range (i+1)).image f

theorem append (f : ℕ → ℕ) (i : ℕ) :
    vals f (i+1) = insert (f (i+1)) (vals f i) := by
  rw [vals, range_add_one, image_insert]
  rfl

variable {f : ℕ → ℕ} {t : ℕ}

theorem initial (mono : Monotone f) (h0 : f 0 = 0)
    (slow : ∀ i < t, f (i+1) ≤ f i + 1) :
    vals f t = range (f t + 1) := by
  induction t with
  | zero => simp [vals,h0]
  | succ t ih =>
    rw [append, ih (fun i hi => slow i (by omega))]
    have a : f t ≤ f (t+1) := mono (Nat.le_succ t)
    have b := slow t (by omega)
    by_cases h : f (t+1) = f t
    · rw [h, insert_eq_of_mem (self_mem_range_succ _)]
    · rw [show f (t+1) = f t + 1 by omega, range_add_one (n:=f t+1)]

theorem pivot (mono : Monotone f) (h0 : f 0 = 0)
    (slow : ∀ i < t, f (i+1) ≤ f i + 1) (fast : ∀ i ≥ t, f i < f (i+1))
    (n : ℕ) (hn : t ≤ n) :
    (vals f n).card + t = f t + 1 + n := by
  induction n, hn using Nat.le_induction with
  | base => rw [initial mono h0 slow, card_range]
  | succ n hn ih =>
    have fresh : f (n+1) ∉ vals f n := by
      intro h
      obtain ⟨i,hi,e⟩ := mem_image.mp h
      exact (fast n hn).not_ge (e.symm.trans_le (mono (mem_range_succ_iff.mp hi)))
    rw [append, card_insert_of_notMem fresh]
    omega

def sq (n i : ℕ) := i^2 / n
def mid (n : ℕ) := (n+1)/2

theorem countAtMid (n : ℕ) (hn : 0 < n) :
    (vals (sq n) n).card + mid n = sq n (mid n) + 1 + n := by
  apply pivot
  · intro i j h
    exact Nat.div_le_div_right (Nat.pow_le_pow_left h 2)
  · simp [sq]
  · intro i hi
    unfold mid at hi
    have e : (i+1)^2 ≤ i^2+n := by nlinarith [show 2*i+1 ≤ n by omega]
    simpa only [Nat.add_div_right _ hn, sq] using (show _ / n ≤ _ / n from Nat.div_le_div_right e)
  · intro i hi
    unfold mid at hi
    have e : i^2+n ≤ (i+1)^2 := by nlinarith [show n ≤ 2*i+1 by omega]
    have t := (show _ / n ≤ _ / n from Nat.div_le_div_right e)
    rw [Nat.add_div_right _ hn] at t
    exact t
  · unfold mid; omega

theorem count (n : ℕ) (hn : 2 ≤ n) :
    (vals (sq n) n).card = (3*n+4)/4 := by
  let t := mid n
  have c := countAtMid n (by omega)
  change (vals (sq n) n).card + t = t^2/n + 1 + n at c
  have x : n ≤ 2*t := by unfold t mid; omega
  have y : 2*t ≤ n+1 := by unfold t mid; omega
  have u : 4*t^2+n^2 ≤ 4*t*n+1 := by nlinarith
  have l : 4*t*n ≤ 4*t^2+n^2 := by nlinarith [sq_nonneg ((2:ℤ)*t-n)]
  have b := Nat.div_mul_le_self (t^2) n
  have d : t^2 < t^2 / n * n + n := Nat.lt_div_mul_add (by omega)
  have a₁ : 4*(t^2/n)+n ≤ 4*t := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right n (show 4*t+1 ≤ 4*(t^2/n)+n from h)]
  have a₂ : 4*t < 4*(t^2/n)+n+4 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right n h]
  omega

theorem exception : (vals (sq 1) 1).card = 2 := by
  have h := countAtMid 1 (by omega)
  norm_num [mid,sq] at h
  exact h

#print axioms pivot
#print axioms countAtMid
#print axioms count
#print axioms exception
end FloorSquares
end
