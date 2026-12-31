/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The first forward difference column and partial endomaps without
  isolated labels. Geoffrey Critzer's observation, OEIS A377535.
  Deleting arbitrary isolated labels gives an actual equivalence.
-/
module
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace PartialMaps

variable {α : Type} [Fintype α] [DecidableEq α]

def misses (i : α) : Finset (α → Option α) :=
  univ.filter fun f => f i=none ∧ ∀ j, f j≠some i

def full (α : Type) [Fintype α] [DecidableEq α] : Finset (α → Option α) :=
  univ.filter fun f => ∀ i, f i≠none ∨ ∃ j, f j=some i

lemma all_hit : full α = (univ : Finset α).inf fun i => (misses i)ᶜ := by
  ext f
  simp [mem_inf,full,misses,or_iff_not_imp_left]

lemma absent (s : Finset α) (f : α → Option α) :
    f ∈ s.inf misses ↔ ∀ i ∈ s, f i=none ∧ ∀ j, f j≠some i := by
  simp [mem_inf,misses]

variable (s : Finset α)

def liftMap (g : ↥(sᶜ) → Option ↥(sᶜ)) (i : α) : Option α :=
  if h : i ∈ sᶜ then (g ⟨i,h⟩).map Subtype.val else none

lemma lift_ok (g : ↥(sᶜ) → Option ↥(sᶜ)) : liftMap s g ∈ s.inf misses := by
  rw [absent]
  intro i hi
  refine ⟨by simp [liftMap,hi],?_⟩
  intro j
  unfold liftMap
  split
  · rename_i hj
    cases g ⟨j,hj⟩ with
    | none => simp
    | some y =>
      have h : y.val ≠ i := fun e => mem_compl.mp y.property (e.symm ▸ hi)
      simp [h]
  · simp

theorem deletion (s : Finset α) :
    #(s.inf misses) = (Fintype.card α - #s + 1)^(Fintype.card α - #s) := by
  let e : (↥(sᶜ) → Option ↥(sᶜ)) → ↥(s.inf misses) :=
    fun g => ⟨liftMap s g,lift_ok s g⟩
  have inj : Function.Injective e := by
    intro f g h
    funext i
    apply Option.map_injective (Subtype.val_injective (p:=fun j => j ∈ sᶜ))
    have t := congrFun (congrArg Subtype.val h) i.val
    simpa only [e,liftMap,dite_eq_left i.property] using t
  have sur : Function.Surjective e := by
    rintro ⟨f,hf⟩
    rw [absent] at hf
    have h (i : ↥(sᶜ)) : ∃ y : Option ↥(sᶜ), y.map Subtype.val=f i.val := by
      cases q : f i.val with
      | none => exact ⟨none,rfl⟩
      | some j => exact ⟨some ⟨j,mem_compl.mpr fun hj => (hf j hj).2 _ q⟩,rfl⟩
    choose g hg using h
    refine ⟨g,Subtype.ext ?_⟩
    funext i
    change liftMap s g i=f i
    unfold liftMap
    split
    · exact hg _
    · rename_i hi
      exact (hf i (by simpa using hi)).1.symm
  have t := Fintype.card_congr (Equiv.ofBijective e ⟨inj,sur⟩)
  simpa only [Fintype.card_fun,Fintype.card_option,Fintype.card_coe,card_compl] using t.symm

def trees (j : ℕ) : ℤ := ((j:ℤ)+1)^j

theorem critzer (α : Type) [Fintype α] [DecidableEq α] :
    (#(full α):ℤ) = (fwdDiff (1:ℕ))^[Fintype.card α] trees 0 := by
  let n := Fintype.card α
  rw [all_hit,inclusion_exclusion_card_inf_compl]
  trans ∑ s ∈ (univ:Finset α).powerset, (-1:ℤ)^#s*trees (n-#s)
  · refine sum_congr rfl fun s _ => ?_
    rw [deletion]
    simp [trees,n]
  rw [sum_powerset_apply_card (fun j => (-1:ℤ)^j*trees (n-j)),card_univ,
    ← sum_range_reflect, fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun j hj => ?_
  have h : j≤n := Nat.le_of_lt_succ (mem_range.mp hj)
  change n.choose (n+1-1-j) • ((-1:ℤ)^(n+1-1-j)*trees (n-(n+1-1-j))) =
    ((-1:ℤ)^(n-j)*n.choose j) • trees (0+j • (1:ℕ))
  rw [Nat.add_sub_cancel,Nat.choose_symm h,Nat.sub_sub_self h]
  simp
  ring

theorem firstColumn (n : ℕ) :
    (#(full (Fin n)):ℤ) = (fwdDiff (1:ℕ))^[n] (fun x : ℕ => (x:ℤ)^(x-1)) 1 := by
  rw [critzer,Fintype.card_fin,fwdDiff_iter_eq_sum_shift,fwdDiff_iter_eq_sum_shift]
  exact sum_congr rfl fun j _ => by simp [trees,add_comm]

#print axioms deletion
#print axioms critzer
#print axioms firstColumn
end PartialMaps
end
