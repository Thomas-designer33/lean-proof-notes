/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A255165 / A089361. Count the same region by base or by value.
  The power-pair identity is due as an observation to Michel Marcus.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace LogPairs
open Finset
noncomputable section

abbrev Pair := Σ _ : ℕ, ℕ

def pairs (n t : ℕ) : Finset Pair :=
  (Icc 2 n).sigma fun b => Ioc t (Nat.log b n)

theorem region (n t b e : ℕ) :
    (⟨b,e⟩ : Pair) ∈ pairs n t ↔ 1 < b ∧ t < e ∧ b^e ≤ n := by
  simp only [pairs, mem_sigma, mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨hb,hbn⟩,he,hl⟩
    exact ⟨hb,he,(Nat.le_log_iff_pow_le hb (by omega : n ≠ 0)).mp hl⟩
  · rintro ⟨hb,he,hp⟩
    have hbn : b ≤ n := le_trans (Nat.le_self_pow (by omega : e ≠ 0) b) hp
    exact ⟨⟨hb,hbn⟩,he,(Nat.le_log_iff_pow_le hb (by omega : n ≠ 0)).mpr hp⟩

def logs (n : ℕ) := ∑ b ∈ Icc 2 n, ⌊Real.log (n : ℝ) / Real.log (b : ℝ)⌋₊

theorem fibers (n t : ℕ) :
    (pairs n t).card = ∑ b ∈ Icc 2 n, (Nat.log b n - t) := by
  simp [pairs, card_sigma]

theorem allPowers (n : ℕ) : logs n = (pairs n 0).card := by
  unfold logs
  rw [fibers]
  apply sum_congr rfl
  intro b _
  exact Real.natFloor_logb_natCast b n

theorem marcus (n : ℕ) : logs n = (pairs n 1).card + (n-1) := by
  rw [allPowers,fibers,fibers]
  have c : n-1 = ∑ _b ∈ Icc 2 n, 1 := by simp
  rw [c,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro b hb
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hb
  have p := Nat.log_pos h₁ h₂
  omega

def level (n t : ℕ) := (pairs n t).filter fun p => p.1^p.2 = n

theorem exactLevel (n t b e : ℕ) :
    (⟨b,e⟩ : Pair) ∈ level n t ↔ 1 < b ∧ t < e ∧ b^e = n := by
  simp only [level,mem_filter,region]
  omega

theorem jump (n t : ℕ) :
    (pairs (n+1) t).card = (pairs n t).card + (level (n+1) t).card := by
  have union : pairs (n+1) t = pairs n t ∪ level (n+1) t := by
    ext ⟨b,e⟩
    rw [mem_union, region,region,exactLevel]
    omega
  have disj : Disjoint (pairs n t) (level (n+1) t) := by
    rw [disjoint_left]
    rintro ⟨b,e⟩ h h'
    rw [region] at h
    rw [exactLevel] at h'
    omega
  rw [union, card_union_of_disjoint disj]

theorem increment {n : ℕ} (hn : 1 ≤ n) :
    logs (n+1) = logs n + 1 + (level (n+1) 1).card := by
  rw [marcus,marcus,jump]
  omega

#print axioms region
#print axioms fibers
#print axioms marcus
#print axioms exactLevel
#print axioms increment
end
end LogPairs
end
