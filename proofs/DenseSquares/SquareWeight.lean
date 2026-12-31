/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A232245. The weight of n together with the weight of its square.
  Two nearly full binary blocks give the entire image. Widely separated
  blocks produce unbounded families of odd witnesses.
-/
module
public import BitCycles
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace SquareWeight
open BitCycles

def score (n : ℕ) := ones n + ones (n^2)

@[simp] private theorem empty : ones 0 = 0 := by simp [ones]

@[simp] private theorem unit : ones 1 = 1 := by
  rw [low]
  simp

private theorem double (x : ℕ) : ones (2*x) = ones x := by
  rw [low]
  simp

theorem shift (n t : ℕ) : score (2^t*n) = score n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, ← ih]
    generalize 2^t*n = x
    unfold score
    rw [double, show (2*x)^2 = 2*(2*x^2) by ring, double, double]

private theorem positive {n : ℕ} (hn : 0 < n) : 0 < ones n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [low]
    by_cases h : 0 < n/2
    · have := ih (n/2) (by omega) h
      omega
    · omega

private theorem thick {n : ℕ} (h : 1 < n) (ho : Odd n) : 2 ≤ ones n := by
  rw [low, Nat.odd_iff.mp ho]
  have := positive (show 0 < n/2 by omega)
  omega

theorem obstruction (n : ℕ) : score n ≠ 1 ∧ score n ≠ 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · simp [h, score]
    by_cases e : n%2 = 0
    · have a := shift (n/2) 1
      rw [pow_one, show 2*(n/2)=n by omega] at a
      rw [a]
      exact ih _ (by omega)
    by_cases b : n = 1
    · simp [b, score]
    have ho : Odd n := Nat.odd_iff.mpr (by omega)
    have a := thick (show 1 < n by omega) ho
    have c := thick (show 1 < n^2 by nlinarith [show 2 ≤ n by omega]) ho.pow
    unfold score
    omega

theorem full (k : ℕ) : ones (M k) = k := by
  simpa using weight k 1 le_rfl Nat.one_le_two_pow

theorem evenFamily (k : ℕ) : score (M k) = 2*k := by
  by_cases h : k = 0
  · simp [h, M, score]
  have b := weight k (M k) (mPos _ (by omega)) (Nat.sub_le _ _)
  rw [score, full, sq, b]
  omega

def short (k : ℕ) := 2^k-3

private theorem shortWeight {k : ℕ} (hk : 2 ≤ k) : ones (short k) + 1 = k := by
  have b : 4 ≤ 2^k := Nat.pow_le_pow_right (by omega : 0 < 2) hk
  have e := complement k (short k) 2 (by unfold short; omega)
  simpa only [show ones 2 = 1 by simpa using double 1] using e

private theorem shortSquare {k : ℕ} (hk : 2 ≤ k) :
    (short (k+1))^2 = 9 + 2^(k+2) * short k := by
  have b : 4 ≤ 2^k := Nat.pow_le_pow_right (by omega : 0 < 2) hk
  have h : 2^k = short k + 3 := by unfold short; omega
  have a : short (k+1) = 2 * short k + 3 := by
    unfold short
    rw [pow_succ]
    omega
  rw [a, pow_add, h]
  ring

theorem oddFamily {k : ℕ} (hk : 3 ≤ k) :
    ones (short k) + 1 = k ∧ ones ((short k)^2) = k := by
  refine ⟨shortWeight (by omega), ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have h : 2 ≤ m := by omega
  have z : 16 ≤ 2^(m+2) := Nat.pow_le_pow_right (by omega : 0 < 2) (show 4 ≤ m+2 by omega)
  have nine : ones 9 = 2 := by
    have a := addBlock 3 1 1 (by norm_num)
    norm_num at a
    exact a
  rw [shortSquare h, addBlock _ _ _ (by omega), nine]
  have := shortWeight h
  omega

theorem image (s : ℕ) : (∃ n, score n = s) ↔ s ≠ 1 ∧ s ≠ 3 := by
  constructor
  · rintro ⟨n,rfl⟩
    exact obstruction n
  · intro h
    by_cases e : s%2 = 0
    · exact ⟨M (s/2), (evenFamily _).trans (by omega)⟩
    · let k := s/2+1
      obtain ⟨a,b⟩ := oddFamily (show 3 ≤ k by unfold k; omega)
      refine ⟨short k, ?_⟩
      rw [score, b]
      unfold k at *
      omega

#print axioms shift
#print axioms obstruction
#print axioms evenFamily
#print axioms oddFamily
#print axioms image

/-- Three disjoint blocks in a square, including its cross term. -/
theorem separated (a b t : ℕ) (h : b < 2^t) (u : b^2 < 2^t) (v : 2*a*b < 2^t) :
    score (b + 2^t*a) = score a + score b + ones (a*b) := by
  have sqr : (b + 2^t*a)^2 = b^2 + 2^t*(2*a*b + 2^t*a^2) := by ring
  rw [score, addBlock _ _ _ h, sqr, addBlock _ _ _ u, addBlock _ _ _ v,
      mul_assoc 2 a b, double, score, score]
  omega

/-- Arbitrarily large odd witnesses cannot arise just by appending zeros. -/
def abundant (s : ℕ) := ∀ B : ℕ, ∃ n > B, Odd n ∧ score n = s

theorem spread (a b : ℕ) (ha : 0 < a) (hb : Odd b) :
    abundant (score a + score b + ones (a*b)) := by
  intro B
  let t := B + b + b^2 + 2*a*b
  have large : B + b + b^2 + 2*a*b < 2^(t+1) := by
    have e := Nat.lt_two_pow_self (n := t+1)
    unfold t at *
    omega
  refine ⟨b + 2^(t+1)*a, ?_, ?_, separated _ _ _ (by omega) (by omega) (by omega)⟩
  · have z := Nat.mul_le_mul_left (2^(t+1)) (show 1 ≤ a from ha)
    rw [mul_one] at z
    omega
  · rw [Nat.odd_iff, pow_succ', mul_assoc]
    have := Nat.odd_iff.mp hb
    omega

private theorem oddBlock {l : ℕ} (hl : 0 < l) : Odd (M l) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [M, pow_succ', Nat.odd_iff]
  have : 1 ≤ 2^m := Nat.one_le_two_pow
  omega

theorem twoRuns {k l : ℕ} (hl : 0 < l) (h : l ≤ k) : abundant (3*k+2*l) := by
  have z := spread (M k) (M l) (mPos _ (hl.trans_le h)) (oddBlock hl)
  have b : M l ≤ 2^k := (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) h)
  rw [evenFamily, evenFamily, weight k (M l) (mPos l hl) b,
      show 2*k+2*l+k = 3*k+2*l by omega] at z
  exact z

theorem missingBit {k : ℕ} (h : 3 ≤ k) : abundant (3*k) := by
  obtain ⟨a,b⟩ := oddFamily h
  have h8 : 8 ≤ 2^k := Nat.pow_le_pow_right (by omega : 0 < 2) h
  have p : 0 < short k := by unfold short; omega
  have z := spread (short k) 1 p odd_one
  rw [score, score, mul_one, one_pow, unit, b] at z
  rwa [show 3*k = ones (short k)+k+(1+1)+ones (short k) by omega]

theorem oddWitnesses (s : ℕ) (hs : s = 5 ∨ 8 ≤ s) : abundant s := by
  by_cases e : 3 ∣ s
  · obtain ⟨k,rfl⟩ := e
    exact missingBit (by omega)
  let l := 3 - s%3
  let k := (s - 2*l)/3
  have a : 0 < l := by unfold l; omega
  have b : l ≤ k := by unfold k l; omega
  have c : s = 3*k + 2*l := by unfold k l; omega
  exact c.symm ▸ twoRuns a b

#print axioms separated
#print axioms spread
#print axioms twoRuns
#print axioms missingBit
#print axioms oddWitnesses

end SquareWeight
end
end
