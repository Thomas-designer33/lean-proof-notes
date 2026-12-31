/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A281357. A nonempty bag is determined by its positive size.
  Each box is a partition, and equal-weight boxes form a symmetric square.
-/
module
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Data.Sym.Card
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section
noncomputable section
namespace TwinBoxes
open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

/-- Put the lighter box first if possible. On a tie take an unordered pair,
    including pairs with the same multiset of bags on both sides. -/
def Pair (i j : ℕ) : Type :=
  if i < j then Nat.Partition i × Nat.Partition j
  else if i = j then Sym2 (Nat.Partition i) else Empty

instance (i j : ℕ) : Fintype (Pair i j) := by
  unfold Pair
  split
  · infer_instance
  · split <;> infer_instance

abbrev Config (n : ℕ) := Σ q : ↥(antidiagonal n), Pair q.val.1 q.val.2

def p (n : ℕ) := Fintype.card (Nat.Partition n)
def c (q : ℕ × ℕ) := Nat.card (Pair q.1 q.2)
def fixed (q : ℕ × ℕ) := if q.1 = q.2 then p q.1 else 0

theorem more {i j : ℕ} (h : i < j) : c (i,j) = p i * p j := by
  simp [c, Pair, h, p, Nat.card_eq_fintype_card]

theorem less {i j : ℕ} (h : i < j) : c (j,i) = 0 := by
  simp [c, Pair, h.not_gt, h.ne', Nat.card_eq_fintype_card]

theorem tie (i : ℕ) : c (i,i) = (p i + 1).choose 2 := by
  simp [c, Pair, p, Nat.card_eq_fintype_card, Sym2.card]

theorem swap (q : ℕ × ℕ) : c q + c q.swap = p q.1 * p q.2 + fixed q := by
  obtain ⟨i,j⟩ := q
  change c (i,j) + c (j,i) = p i * p j + (if i = j then p i else 0)
  rcases lt_trichotomy i j with h|h|h
  · simp [more h, less h, h.ne]
  · subst j
    rw [tie, ← two_mul, Nat.two_mul_choose_two]
    simp [add_mul]
  · simp [more h, less h, h.ne', mul_comm]

theorem fixed_total (n : ℕ) : ∑ q ∈ antidiagonal n, fixed q =
    if 2 ∣ n then p (n/2) else 0 := by
  by_cases h : 2 ∣ n
  · rw [sum_eq_single_of_mem (n/2,n/2) (by rw [mem_antidiagonal]; dsimp; omega)]
    · simp [fixed,h]
    · rintro ⟨i,j⟩ hij hn
      rw [mem_antidiagonal] at hij
      have neq : i ≠ j := by
        intro e
        apply hn
        dsimp at hij
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      simp [fixed,neq]
  · rw [sum_eq_zero, show (if 2 ∣ n then p (n/2) else 0) = 0 by simp [h]]
    intro q hq
    rw [mem_antidiagonal] at hq
    have e : q.1 ≠ q.2 := by omega
    simp [fixed,e]

theorem unordered (n : ℕ) :
    2 * Fintype.card (Config n) =
      (∑ q ∈ antidiagonal n, p q.1 * p q.2) + if 2 ∣ n then p (n/2) else 0 := by
  have a : Fintype.card (Config n) = ∑ q ∈ antidiagonal n, c q := by
    rw [Fintype.card_sigma, ← sum_coe_sort _ c]
    exact sum_congr rfl fun _ _ => (Nat.card_eq_fintype_card).symm
  have t := sum_congr (s₁:=antidiagonal n) rfl (fun q _ => swap q)
  rw [sum_add_distrib, Finset.Nat.sum_antidiagonal_swap, ← two_mul, ← a,
    sum_add_distrib, fixed_total] at t
  exact t

def P : ℤ⟦X⟧ := Nat.Partition.genFun (fun _ _ => (1:ℤ))
def A : ℤ⟦X⟧ := PowerSeries.mk fun n => (Fintype.card (Config n) : ℤ)

theorem coeff_P (n : ℕ) : coeff n P = (p n : ℤ) := by
  simp [P, p, Finsupp.prod]

theorem euler :
    P = ∏' i : ℕ, (1 + ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i+1)*(j+1))) := by
  rw [P, Nat.Partition.genFun_eq_tprod]
  apply tprod_congr
  intro i
  apply congrArg (fun z : ℤ⟦X⟧ => 1 + z)
  apply tsum_congr
  intro j
  rw [PowerSeries.smul_eq_C_mul, map_one, one_mul]

theorem series : 2 * A = P ^ 2 + expand 2 (by omega) P := by
  ext n
  rw [coeff_ofNat_mul, A, coeff_mk, map_add, pow_two, coeff_mul, coeff_expand]
  simp only [coeff_P]
  have h := congrArg (fun x : ℕ => (x : ℤ)) (unordered n)
  push_cast at h
  exact h

#print axioms swap
#print axioms fixed_total
#print axioms unordered
#print axioms coeff_P
#print axioms euler
#print axioms series
end TwinBoxes
end
