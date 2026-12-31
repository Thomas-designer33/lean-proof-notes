/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The order obstruction in OEIS A340545 and A293778.
  Label opposite positions by inl i and inr i. In particular, the
  bottom and right halves are indexed in reverse physical order.
  A transversal on the main diagonal supplies a coloring of the symbols.
-/
module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Function
namespace LatinHalves

abbrev I (m : ℕ) := Fin m ⊕ Fin m
variable {m : ℕ}

def shade : I m → ℕ
  | .inl _ => 0
  | .inr _ => 1

lemma opposite (i : I m) : shade i+shade i.swap=1 := by cases i <;> rfl

/-- No anti-diagonal assumption is required. -/
structure Square (m : ℕ) where
  a : I m → I m → I m
  rows (i : I m) : Bijective (a i)
  cols (j : I m) : Bijective (fun i => a i j)
  diag : Bijective (fun i => a i i)
  central : ∀ i j k l, a i j = a k l → a i.swap j.swap = a k.swap l.swap

variable (s : Square m)

def index : I m ≃ I m := Equiv.ofBijective (fun i => s.a i i) s.diag
def color (x : I m) : ℕ := shade ((index s).symm x)

lemma matched (i j : I m) : color s (s.a i j) + color s (s.a i.swap j.swap)=1 := by
  obtain ⟨k,h⟩ := s.diag.surjective (s.a i j)
  have t := s.central k k i j h
  change s.a k k=s.a i j at h
  rw [← h,← t]
  change shade ((index s).symm (index s k)) +
    shade ((index s).symm (index s k.swap))=1
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,opposite]

theorem evenHalf (s : Square m) : Even m := by
  let c := color s
  let w := ∑ x : I m, c x
  let T := ∑ i : Fin m, ∑ j : Fin m, c (s.a (.inl i) (.inl j))
  let U := ∑ i : Fin m, ∑ j : Fin m, c (s.a (.inl i) (.inr j))
  let V := ∑ i : Fin m, ∑ j : Fin m, c (s.a (.inr i) (.inl j))
  have a : T+U=m*w := by
    unfold T U
    rw [←sum_add_distrib]
    have e (i : Fin m) : ∑ j : I m, c (s.a (.inl i) j) = w :=
      Equiv.sum_comp (Equiv.ofBijective _ (s.rows (.inl i))) c
    simp only [Fintype.sum_sum_type] at e
    simp_rw [e]
    simp
  have b : T+V=m*w := by
    unfold T V
    rw [sum_comm, sum_comm (s:=univ) (t:=univ) (f:=fun i j : Fin m =>
      c (s.a (.inr i) (.inl j))),←sum_add_distrib]
    have e (j : Fin m) : ∑ i : I m, c (s.a i (.inl j))=w :=
      Equiv.sum_comp (Equiv.ofBijective _ (s.cols (.inl j))) c
    simp only [Fintype.sum_sum_type] at e
    simp_rw [e]
    simp
  have d : U+V=m*m := by
    have e (i j : Fin m) :
        c (s.a (.inl i) (.inr j)) + c (s.a (.inr i) (.inl j))=1 :=
      matched s (.inl i) (.inr j)
    simp only [U,V,← sum_add_distrib,e]
    simp
  have e : U=V := Nat.add_left_cancel (a.trans b.symm)
  have h : Even (m*m) := ⟨U,by omega⟩
  exact (Nat.even_mul.mp h).elim id id

theorem impossible (r : ℕ) : IsEmpty (Square (2*r+1)) := by
  constructor
  intro s
  obtain ⟨t,h⟩ := evenHalf s
  omega

#print axioms matched
#print axioms evenHalf
#print axioms impossible
end LatinHalves
end
