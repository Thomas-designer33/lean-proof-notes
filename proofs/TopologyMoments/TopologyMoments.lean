/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A122835. V. Reshetnikov's Lerch / polylogarithm formula.
  We start at the exact binomial recurrence of the entry, indexing from 0.
  Both special functions below are defined by their convergent series.
-/
module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace TopologyMoments

def term (n j : ℕ) := (j:ℝ)^n*(1/2:ℝ)^j
def M (n : ℕ) := ∑' j, term n j

lemma conv (n : ℕ) : Summable (term n) :=
  summable_pow_mul_geometric_of_norm_lt_one n (by norm_num)

lemma Mzero : M 0 = 2 := by
  simp only [M,term,pow_zero,one_mul]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Shifting the geometric weight turns a moment into its binomial transform. -/
lemma shift (n : ℕ) (hn : 0<n) :
    HasSum (fun j : ℕ => ((j:ℝ)+1)^n*(1/2:ℝ)^j) (2*M n) := by
  have e : HasSum (fun j => term n (j+1)) (M n) := by
    simpa [term,hn.ne',M] using (hasSum_nat_add_iff' 1).mpr (conv n).hasSum
  convert! e.mul_left 2 using 1
  funext j
  unfold term
  rw [pow_succ]
  push_cast
  ring

theorem lower (n : ℕ) (hn : 0<n) :
    M n = ∑ k ∈ range n, (n.choose k:ℝ)*M k := by
  have hs : HasSum (fun j => ∑ k ∈ range (n+1), (n.choose k:ℝ)*term k j)
      (∑ k ∈ range (n+1), (n.choose k:ℝ)*M k) := by
    exact hasSum_sum fun k _ => (conv k).hasSum.mul_left _
  have e : (fun j => ∑ k ∈ range (n+1), (n.choose k:ℝ)*term k j) =
      fun j : ℕ => ((j:ℝ)+1)^n*(1/2:ℝ)^j := by
    funext j
    rw [add_pow,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [term,one_pow]
    ring
  rw [e,sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul] at hs
  have q := hs.unique (shift n hn)
  linarith

def a : ℕ → ℕ
  | 0 => 1
  | n+1 => 2^n - 1 + ∑ k : Fin (n+1), (n+1).choose k.val * a k.val
termination_by n => n
decreasing_by omega

lemma step (n : ℕ) :
    2*(a (n+1):ℝ)+2 = 2^(n+1) + 2*∑ k ∈ range (n+1), ((n+1).choose k:ℝ)*(a k:ℝ) := by
  rw [a,Fin.sum_univ_eq_sum_range (fun k => (n+1).choose k*a k),
    Nat.cast_add,Nat.cast_sub (by exact Nat.one_le_pow _ _ (by omega))]
  push_cast
  ring

theorem moment (n : ℕ) : (a n:ℝ) = 3/4*M n - 1/2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => norm_num [a,Mzero]
    | succ n =>
      have t : (∑ k ∈ range (n+1), ((n+1).choose k:ℝ)) + 1 = 2^(n+1) := by
        have u := congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose (n+1))
        rw [sum_range_succ,Nat.choose_self] at u
        push_cast at u
        exact u
      have e : (∑ k ∈ range (n+1), ((n+1).choose k:ℝ)*(a k:ℝ)) =
          3/4*M (n+1) - 1/2*(∑ k ∈ range (n+1), ((n+1).choose k:ℝ)) := by
        rw [lower (n+1) (by omega),mul_sum,mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun k hk => ?_
        rw [ih k (mem_range.mp hk)]
        ring
      have s := step n
      rw [e] at s
      linarith

def lerchTerm (n j : ℕ) := ((j:ℝ)+1/2)^n * (1/4:ℝ)^j
def polyTerm (n j : ℕ) := (j:ℝ)^n * (1/4:ℝ)^j
def lerch (n : ℕ) := ∑' j, lerchTerm n j
def polyLog (n : ℕ) := ∑' j, polyTerm n (j+1)

lemma even (n j : ℕ) : term n (2*j) = 2^n * polyTerm n j := by
  unfold term polyTerm
  push_cast
  rw [mul_pow,pow_mul,show (1/2:ℝ)^2 = 1/4 by norm_num]
  ring

lemma odd (n j : ℕ) : term n (2*j+1) = (2^n/2) * lerchTerm n j := by
  unfold term lerchTerm
  push_cast
  rw [show (2:ℝ)*j+1=2*(j+1/2) by ring,mul_pow,pow_succ,pow_mul,
    show (1/2:ℝ)^2=1/4 by norm_num]
  ring

lemma polyConv (n : ℕ) : Summable (polyTerm n) :=
  summable_pow_mul_geometric_of_norm_lt_one n (by norm_num)

lemma lerchConv (n : ℕ) : Summable (lerchTerm n) := by
  have h := ((conv n).comp_injective (i:=fun j : ℕ => 2*j+1)
    (by intro i j hij;dsimp at hij;omega)).mul_left (2/2^n)
  convert! h using 1
  funext j
  simp only [Function.comp_apply,odd]
  field_simp

theorem split (n : ℕ) (hn : 0<n) :
    M n = 2^n * polyLog n + (2^n/2) * lerch n := by
  have e : HasSum (polyTerm n) (polyLog n) := by
    have h : HasSum (fun j => polyTerm n (j+1)) (∑' j, polyTerm n j) := by
      simpa [polyTerm,hn.ne'] using (hasSum_nat_add_iff' 1).mpr (polyConv n).hasSum
    rw [polyLog,h.tsum_eq]
    exact (polyConv n).hasSum
  apply (conv n).hasSum.unique
  apply HasSum.even_add_odd
  · simp only [even]
    exact e.mul_left _
  · simp only [odd]
    exact (lerchConv n).hasSum.mul_left _

theorem conjecture (n : ℕ) (hn : 0<n) :
    (a n:ℝ) = 3*2^n/8*(lerch n+2*polyLog n)-1/2 := by
  rw [moment,split n hn]
  ring

#print axioms moment
#print axioms polyConv
#print axioms lerchConv
#print axioms conjecture
end TopologyMoments
end
