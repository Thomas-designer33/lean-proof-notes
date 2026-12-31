/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A282749. Removing all ones gives a canonical core.
  The stabilization estimate uses the fact that at most one part is even.
-/
module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Powerset

@[expose] public section
noncomputable section
namespace ExcessParts
open Finset

def Good (S : Finset ℕ) : Prop :=
  (∀ a ∈ S, 2 ≤ a) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime a b

abbrev Core (m : ℕ) := {S : Finset ℕ // Good S ∧ S.sum id = m + S.card}
abbrev Fits (m k : ℕ) := {S : Core m // S.val.card ≤ k}

/-- Equal entries in two positions can only be ones.
    Unequal entries are required to be coprime. -/
abbrev Parts (m k : ℕ) := {s : Multiset ℕ //
  s.card = k ∧ s.sum = m + k ∧ (∀ x ∈ s, 0 < x) ∧
  (s.filter (· ≠ 1)).Nodup ∧
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime a b}

variable {m k : ℕ}

theorem smulOne (n : ℕ) : n • (1:ℕ) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih]

theorem split (s : Multiset ℕ) :
    s.filter (· ≠ 1) + Multiset.replicate (s.count 1) 1 = s := by
  rw [add_comm, ← Multiset.filter_eq']
  exact Multiset.filter_add_not (· = 1) s

def strip (p : Parts m k) : Fits m k := by
  let S : Finset ℕ := ⟨p.val.filter (· ≠ 1), p.property.2.2.2.1⟩
  have mem (x : ℕ) : x ∈ S ↔ x ∈ p.val ∧ x ≠ 1 := Multiset.mem_filter
  have h : S.val + Multiset.replicate (p.val.count 1) 1 = p.val := split _
  have c := congrArg Multiset.card h
  rw [Multiset.card_add, Multiset.card_replicate, p.property.1] at c
  change S.card + _ = k at c
  have u := congrArg Multiset.sum h
  rw [Multiset.sum_add, sum_val, Multiset.sum_replicate, smulOne,
    p.property.2.1] at u
  refine ⟨⟨S, ⟨?_, ?_⟩, by omega⟩, (show S.card ≤ k by omega)⟩
  · intro x hx
    obtain ⟨ha,hb⟩ := (mem x).mp hx
    have := p.property.2.2.1 x ha
    omega
  · exact fun x hx y hy => p.property.2.2.2.2 x ((mem x).mp hx).1 y ((mem y).mp hy).1

def pad (Q : Fits m k) : Parts m k := by
  let S := Q.val.val
  have g : Good S := Q.val.property.1
  have c : S.card ≤ k := Q.property
  have v : S.sum id = m + S.card := Q.val.property.2
  let s := S.val + Multiset.replicate (k - S.card) 1
  have mem (x : ℕ) (hx : x ∈ s) : x ∈ S ∨ x = 1 :=
    (Multiset.mem_add.mp hx).imp id fun h => (Multiset.mem_replicate.mp h).2
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Multiset.card_add ..).trans (by rw [Multiset.card_replicate]; exact Nat.add_sub_of_le c)
  · dsimp [s]
    rw [Multiset.sum_add, sum_val, v, Multiset.sum_replicate, smulOne]
    omega
  · intro x hx
    rcases mem x hx with h|rfl
    · exact lt_of_lt_of_le (by omega : 0 < 2) (g.1 _ h)
    · omega
  · have u : S.val.filter (· ≠ 1) = S.val := Multiset.filter_eq_self.mpr
      fun x hx => by have := g.1 x hx; omega
    have w : (Multiset.replicate (k - S.card) 1).filter (· ≠ 1) = 0 :=
      Multiset.filter_eq_nil.mpr fun _ hx => not_not.mpr (Multiset.mem_replicate.mp hx).2
    dsimp [s]
    rw [Multiset.filter_add, u, w, add_zero]
    exact S.nodup
  · intro x hx y hy hn
    rcases mem x hx with ha|rfl
    · rcases mem y hy with hb|rfl
      · exact g.2 x ha y hb hn
      · exact Nat.coprime_one_right _
    · exact Nat.coprime_one_left _

def removeOnes (m k : ℕ) : Parts m k ≃ Fits m k where
  toFun := strip
  invFun := pad
  left_inv p := by
    apply Subtype.ext
    have c := congrArg Multiset.card (split p.val)
    rw [Multiset.card_add, Multiset.card_replicate, p.property.1] at c
    change p.val.filter (· ≠ 1) +
      Multiset.replicate (k - (p.val.filter (· ≠ 1)).card) 1 = p.val
    rw [show k - (p.val.filter (· ≠ 1)).card = p.val.count 1 by omega, split]
  right_inv Q := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    change x ∈ (Q.val.val.val + Multiset.replicate (k - Q.val.val.card) 1).filter
      (· ≠ 1) ↔ x ∈ Q.val.val
    rw [Multiset.mem_filter, Multiset.mem_add, Multiset.mem_replicate, mem_val]
    have h := Q.val.property.1.1 x
    constructor
    · rintro ⟨ha|⟨_,ha⟩,hb⟩
      · exact ha
      · contradiction
    · exact fun hx => ⟨Or.inl hx, by have := h hx; omega⟩

theorem largest {S : Finset ℕ} (g : Good S) (h : S.Nonempty) :
    2 * S.card ≤ S.max' h + 1 := by
  let f (a : ℕ) := if a % 2 = 0 then 0 else a / 2
  have u : S.card ≤ (range ((S.max' h + 1) / 2)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro x hx
      have := le_max' S x hx
      have := g.1 x hx
      simp only [mem_coe, mem_range, f]
      split <;> omega
    · intro x hx y hy e
      by_contra hn
      have a := g.1 x hx
      have b := g.1 y hy
      have t : ¬ (2 ∣ x ∧ 2 ∣ y) := by
        rintro ⟨dx,dy⟩
        have := Nat.eq_one_of_dvd_coprimes (g.2 x hx y hy hn) dx dy
        omega
      unfold f at e
      split at e <;> split at e <;> omega
  rw [card_range] at u
  omega

theorem square {S : Finset ℕ} (g : Good S) (h : S.Nonempty) :
    S.card ^ 2 + 1 ≤ S.sum id := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hm := S.max'_mem h
    have b := largest g h
    have l := g.1 _ hm
    have c := card_erase_add_one hm
    have u := S.sum_erase_add id hm
    change (S.erase (S.max' h)).sum id + S.max' h = S.sum id at u
    by_cases z : (S.erase (S.max' h)).Nonempty
    · have e := ih _ (erase_ssubset hm)
        ⟨fun x hx => g.1 x (mem_of_mem_erase hx),
         fun x hx y hy => g.2 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩ z
      rw [← c] at b ⊢
      nlinarith
    · rw [not_nonempty_iff_eq_empty.mp z, card_empty] at c
      rw [← c]
      omega

theorem bound (Q : Core m) (h : Q.val.Nonempty) :
    Q.val.card ^ 2 + 1 ≤ m + Q.val.card :=
  (square Q.property.1 h).trans_eq Q.property.2

theorem finiteBound (Q : Core m) (x : ℕ) (hx : x ∈ Q.val) : x ≤ m + 1 := by
  have h := Q.val.sum_erase_add id hx
  rw [Q.property.2] at h
  change (Q.val.erase x).sum id + x = m + Q.val.card at h
  have t : ∑ _a ∈ Q.val.erase x, (1 : ℕ) ≤ (Q.val.erase x).sum id :=
    sum_le_sum fun a ha => le_trans (by omega : 1 ≤ 2)
      (Q.property.1.1 a (mem_of_mem_erase ha))
  simp only [sum_const, smulOne] at t
  have c := card_erase_add_one hx
  omega

instance coreFinite (m : ℕ) : Finite (Core m) := by
  let f : Core m → ↥(Icc 2 (m+1)).powerset := fun Q =>
    ⟨Q.val, mem_powerset.mpr fun x hx => mem_Icc.mpr ⟨Q.property.1.1 _ hx, finiteBound Q _ hx⟩⟩
  exact Finite.of_injective f fun _ _ e => by
    have E := congrArg Subtype.val e
    exact Subtype.ext E

theorem formula (m k : ℕ) : Nat.card (Parts m k) = Nat.card (Fits m k) :=
  Nat.card_congr (removeOnes m k)

theorem stable (h : m ≤ k * (k+1)) : Nat.card (Parts m k) = Nat.card (Core m) := by
  have fits (Q : Core m) : Q.val.card ≤ k := by
    by_contra! e
    have b := bound Q (card_pos.mp (by omega))
    nlinarith
  rw [formula]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fits)

#print axioms removeOnes
#print axioms square
#print axioms finiteBound
#print axioms formula
#print axioms stable
end ExcessParts
end
