/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A282748. A word with pairwise coprime entries has unique positions
  for the non-unit parts. This labels the cores of A282749 by injections.
-/
module
public import ExcessParts
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section
noncomputable section
namespace CoprimeWords
open ExcessParts Finset Function

abbrev Words (m k : ℕ) := {f : Fin k → ℕ //
  (∀ i, 0 < f i) ∧ (∑ i, f i) = m + k ∧ ∀ i j, i ≠ j → Nat.Coprime (f i) (f j)}

variable {m k : ℕ} {S : Finset ℕ}

def support (f : Fin k → ℕ) := (univ.image f).erase 1

theorem mem {f : Fin k → ℕ} {x : ℕ} :
    x ∈ support f ↔ x ≠ 1 ∧ ∃ i, f i = x := by
  simp [support]

def fill (e : ↥S ↪ Fin k) : Fin k → ℕ :=
  extend e Subtype.val (fun _ => 1)

theorem hit (e : ↥S ↪ Fin k) (x : S) : fill e (e x) = x.val :=
  e.injective.extend_apply _ _ _

theorem miss (e : ↥S ↪ Fin k) (i : Fin k) (h : i ∉ Set.range e) : fill e i = 1 :=
  extend_apply' _ _ _ h

theorem total (e : ↥S ↪ Fin k) :
    S.sum id + k = (∑ i, fill e i) + S.card := by
  have h := Fintype.sum_of_injective e e.injective (fun x => (x.val:ℤ) - 1)
    (fun i => (fill e i : ℤ) - 1) (fun i hi => by rw [miss e i hi]; simp)
    (fun x => by rw [hit])
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ, card_univ,
    Fintype.card_coe, Fintype.card_fin] at h
  have s : (∑ x : S, (x.val:ℤ)) = (↑(S.sum (id : ℕ → ℕ)) : ℤ) := by
    rw [← sum_coe_sort S id]
    simp
  rw [s, ← Nat.cast_sum] at h
  simp only [nsmul_eq_mul, mul_one] at h
  omega

theorem entries (e : ↥S ↪ Fin k) (g : Good S) :
    support (fill e) = S := by
  ext x
  rw [mem]
  constructor
  · rintro ⟨hx,i,rfl⟩
    by_cases h : i ∈ Set.range e
    · obtain ⟨z,rfl⟩ := h
      rw [hit]
      exact z.property
    · exact (hx (miss e _ h)).elim
  · intro hx
    have := g.1 _ hx
    exact ⟨by omega,e ⟨x,hx⟩,hit _ _⟩

abbrev Label (m k : ℕ) := Σ Q : Core m, ↥Q.val ↪ Fin k

def write (z : Label m k) : Words m k := by
  let Q := z.fst
  let e : ↥Q.val ↪ Fin k := z.snd
  have g := Q.property.1
  refine ⟨fill e, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ Set.range e
    · obtain ⟨x,rfl⟩ := h
      rw [hit]
      have := g.1 _ x.property
      omega
    · rw [miss e _ h]; omega
  · have h := total e
    rw [Q.property.2] at h
    omega
  · intro i j hn
    by_cases hi : i ∈ Set.range e
    · obtain ⟨x,rfl⟩ := hi
      rw [hit]
      by_cases hj : j ∈ Set.range e
      · obtain ⟨y,rfl⟩ := hj
        rw [hit]
        exact g.2 _ x.property _ y.property fun h => hn (congrArg e (Subtype.ext h))
      · rw [miss e _ hj]; exact Nat.coprime_one_right _
    · rw [miss e _ hi]; exact Nat.coprime_one_left _

theorem unique (w : Words m k) {i j : Fin k} (h : w.val i = w.val j)
    (hn : w.val i ≠ 1) : i = j := by
  by_contra z
  have c := w.property.2.2 i j z
  rw [← h] at c
  exact hn ((Nat.coprime_self _).mp c)

theorem injective (m k : ℕ) : Injective (write (m:=m) (k:=k)) := by
  rintro ⟨P,e⟩ ⟨Q,d⟩ h
  have a : fill e = fill d := congrArg Subtype.val h
  have b : P = Q := Subtype.ext (by rw [← entries e P.property.1, a, entries d Q.property.1])
  subst Q
  have t : e = d := by
    apply Embedding.ext
    intro x
    apply unique (write ⟨P,e⟩)
    · change fill e (e x) = fill e (d x)
      rw [hit, a, hit]
    · change fill e (e x) ≠ 1
      rw [hit]
      have := P.property.1.1 _ x.property
      omega
  rw [t]

theorem surjective (m k : ℕ) : Surjective (write (m:=m) (k:=k)) := by
  intro w
  let S := support w.val
  have existsPos (x : S) : ∃ i, w.val i = x.val := (mem.mp x.property).2
  let p (x : S) := (existsPos x).choose
  have hp (x : S) : w.val (p x) = x.val := (existsPos x).choose_spec
  let e : ↥S ↪ Fin k := ⟨p, fun x y h =>
    Subtype.ext ((hp x).symm.trans ((congrArg w.val h).trans (hp y)))⟩
  have fe : fill e = w.val := by
    funext i
    by_cases h : i ∈ Set.range e
    · obtain ⟨x,rfl⟩ := h
      exact (hit e x).trans (hp x).symm
    · rw [miss e _ h]
      by_contra hn
      let x : S := ⟨w.val i,mem.mpr ⟨Ne.symm hn,i,rfl⟩⟩
      exact h ⟨x, unique w (i:=e x) (j:=i) (hp x)
        (by rw [show w.val (e x) = w.val i from hp x]; exact Ne.symm hn)⟩
  have g : Good S := by
    constructor
    · intro x hx
      obtain ⟨hn,i,rfl⟩ := mem.mp hx
      have := w.property.1 i
      omega
    · intro x hx y hy hn
      obtain ⟨_,i,rfl⟩ := mem.mp hx
      obtain ⟨_,j,rfl⟩ := mem.mp hy
      exact w.property.2.2 i j fun h => hn (congrArg w.val h)
  have sm : S.sum id = m + S.card := by
    have t := total e
    rw [fe, w.property.2.1] at t
    omega
  exact ⟨⟨⟨S,g,sm⟩,e⟩, Subtype.ext fe⟩

instance coreFintype (m : ℕ) : Fintype (Core m) := Fintype.ofFinite _

theorem formula (m k : ℕ) :
    Nat.card (Words m k) = ∑ Q : Core m, k.descFactorial Q.val.card := by
  rw [← Nat.card_congr (Equiv.ofBijective write ⟨injective m k,surjective m k⟩),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact sum_congr rfl fun Q _ => by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]

#print axioms total
#print axioms entries
#print axioms injective
#print axioms surjective
#print axioms formula
def delta (m r : ℕ) :=
  Nat.card (Parts m r) - (if r = 0 then 0 else Nat.card (Parts m (r-1)))

theorem layer (m r : ℕ) :
    delta m r = (univ.filter (fun Q : Core m => Q.val.card = r)).card := by
  have cost (j : ℕ) : Nat.card (Parts m j) =
      (univ.filter (fun Q : Core m => Q.val.card ≤ j)).card := by
    rw [ExcessParts.formula, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold delta
  rw [cost, cost]
  by_cases z : r = 0
  · simp [z]
  · simp only [z, ite_false]
    let s := univ.filter (fun Q : Core m => Q.val.card ≤ r)
    have a : s.filter (fun Q => Q.val.card = r) =
        univ.filter (fun Q : Core m => Q.val.card = r) := by
      ext Q
      simp only [s, mem_filter, mem_univ, true_and]
      omega
    have b : s.filter (fun Q => ¬ Q.val.card = r) =
        univ.filter (fun Q : Core m => Q.val.card ≤ r-1) := by
      ext Q
      simp only [s, mem_filter, mem_univ, true_and]
      omega
    have h := card_filter_add_card_filter_not (s:=s) (fun Q : Core m => Q.val.card = r)
    rw [a, b] at h
    exact Nat.sub_eq_of_eq_add h.symm

theorem transform (m k : ℕ) : Nat.card (Words m k) =
    ∑ r ∈ range (k+1), delta m r * k.descFactorial r := by
  rw [formula]
  have h := sum_fiberwise_eq_sum_filter' univ (range (k+1))
    (fun Q : Core m => Q.val.card) k.descFactorial
  rw [sum_filter_of_ne (by
    intro Q _ hn
    exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt fun he =>
      hn (Nat.descFactorial_eq_zero_iff_lt.mpr he))))] at h
  rw [← h]
  exact sum_congr rfl fun r _ => by rw [sum_const, nsmul_eq_mul, Nat.cast_id, layer]

#print axioms layer
#print axioms transform

end CoprimeWords
end
