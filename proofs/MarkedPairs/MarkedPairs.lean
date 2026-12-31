/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A274742. After removing the compulsory initial one, mark every
  occurrence of 00, overlaps included. The one-hit series is a square.
-/
module
public import Mathlib.Data.Set.Finite.List
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MarkedPairs
open Finset PowerSeries
abbrev S := PowerSeries ℤ

/-- Count adjacent copies of b in the word p :: xs. -/
def hits (b p : Bool) : List Bool → ℕ
  | [] => 0
  | q :: xs => (if p = b ∧ q = b then 1 else 0) + hits b q xs

def W (p : Bool) (n k : ℕ) :=
  (List.finite_length_eq Bool n).toFinset.filter fun xs => hits false p xs = k

@[simp] theorem memW (xs : List Bool) (p : Bool) (n k : ℕ) :
    xs ∈ W p n k ↔ xs.length = n ∧ hits false p xs = k := by simp [W]

def prependBit (b : Bool) (s : Finset (List Bool)) := s.image (List.cons b)

theorem prependBitCard (b : Bool) (s : Finset (List Bool)) : #(prependBit b s) = #s :=
  card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)

theorem splitCard (s t : Finset (List Bool)) :
    #(prependBit true s ∪ prependBit false t) = #s + #t := by
  have z : Disjoint (prependBit true s) (prependBit false t) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,e⟩ := mem_image.mp hy
    simp at e
  rw [card_union_of_disjoint z,prependBitCard,prependBitCard]

theorem start (p : Bool) : #(W p 0 0) = 1 := by
  have z : W p 0 0 = {[]} := by
    ext xs
    cases xs <;> simp [hits]
  simp [z]

theorem emptyStart (p : Bool) (k : ℕ) : #(W p 0 (k+1)) = 0 := by
  have z : W p 0 (k+1) = ∅ := by
    ext xs
    cases xs <;> simp [hits]
  simp [z]

theorem afterOne (n k : ℕ) :
    #(W true (n+1) k) = #(W true n k) + #(W false n k) := by
  rw [← splitCard]
  congr 1
  ext xs
  cases xs with
  | nil => simp [prependBit]
  | cons b xs => cases b <;> simp [prependBit,hits]

theorem afterZeroNoHit (n : ℕ) : #(W false (n+1) 0) = #(W true n 0) := by
  rw [← prependBitCard true (W true n 0)]
  congr 1
  ext xs
  cases xs with
  | nil => simp [prependBit]
  | cons b xs => cases b <;> simp [prependBit,hits]

theorem afterZero (n k : ℕ) :
    #(W false (n+1) (k+1)) = #(W true n (k+1)) + #(W false n k) := by
  rw [← splitCard]
  congr 1
  ext xs
  cases xs with
  | nil => simp [prependBit]
  | cons b xs => cases b <;> simp [prependBit,hits,add_comm 1]

def F (k : ℕ) : S := mk fun n => (#(W true n k) : ℤ)
def G (k : ℕ) : S := mk fun n => (#(W false n k) : ℤ)
def D : S := 1-X-X^2

theorem init : F 0 = 1+X*(F 0+G 0) ∧ G 0 = 1+X*F 0 := by
  constructor <;> ext n <;> cases n <;>
    simp [F,G,start,coeff_succ_X_mul,afterOne,afterZeroNoHit,coeff_one]

theorem next (k : ℕ) :
    F (k+1) = X*(F (k+1)+G (k+1)) ∧ G (k+1) = X*(F (k+1)+G k) := by
  constructor <;> ext n <;> cases n <;>
    simp [F,G,emptyStart,coeff_succ_X_mul,afterOne,afterZero]

theorem marked (k : ℕ) : D^(k+1)*G k = (X*(1-X))^k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_one,D]
    linear_combination X*init.1 + (1-X)*init.2
  | succ k ih =>
    have z : D*G (k+1) = X*(1-X)*G k := by
      unfold D
      linear_combination X*(next k).1 + (1-X)*(next k).2
    rw [pow_succ D,mul_assoc,z,pow_succ]
    linear_combination (X*(1-X))*ih

theorem allHits (k : ℕ) : D^(k+2)*F (k+1) = X^2*(X*(1-X))^k := by
  have z : D*F (k+1) = X^2*G k := by
    unfold D
    linear_combination (next k).1 + X*(next k).2
  rw [pow_succ D,mul_assoc,z]
  linear_combination X^2*marked k

def fibs : S := mk fun n => (Nat.fib n : ℤ)

theorem fibGF : D*fibs = X := by
  unfold D
  rw [sub_mul,sub_mul,one_mul,sq,mul_assoc]
  ext n
  cases n with
  | zero => simp [fibs]
  | succ n =>
    cases n with
    | zero => simp [fibs,coeff_succ_X_mul]
    | succ n => simp [fibs,coeff_succ_X_mul,coeff_X,Nat.fib_add_two]

theorem squareGF : F 1 = fibs*fibs := by
  have u : IsUnit D := by simp [D,isUnit_iff_constantCoeff]
  apply (u.pow 2).mul_right_inj.mp
  have e := allHits 0
  simp only [pow_zero,mul_one] at e
  linear_combination e - (D*fibs+X)*fibGF

theorem occupied (p : Bool) (xs : List Bool) :
    hits false p xs + hits true p xs ≤ xs.length := by
  induction xs generalizing p with
  | nil => simp [hits]
  | cons q xs ih =>
    specialize ih q
    simp only [hits,List.length_cons]
    split
    · rename_i h
      rw [ite_eq_right (by simp [h.1])]
      omega
    · split <;> omega

theorem transition (xs : List Bool) (z : 0 < hits false true xs) :
    hits false true xs + hits true true xs < xs.length := by
  induction xs with
  | nil => simp [hits] at z
  | cons q xs ih =>
    cases q with
    | true =>
      simp [hits] at z ⊢
      specialize ih z
      omega
    | false =>
      simp [hits]
      have u := occupied false xs
      omega

def entry (n j : ℕ) := #((W true (n-1) 1).filter fun xs => hits true true xs = j)

theorem rowSum (n : ℕ) :
    (∑ j ∈ range (n+1), (entry (n+3) j : ℤ)) =
      ∑ p ∈ antidiagonal (n+2), (Nat.fib p.1 : ℤ)*Nat.fib p.2 := by
  have z : #(W true (n+2) 1) = ∑ j ∈ range (n+1), entry (n+3) j := by
    apply card_eq_sum_card_fiberwise (f := hits true true)
    intro xs hx
    obtain ⟨e,k⟩ := (memW xs true (n+2) 1).mp hx
    have b := transition xs (by omega)
    exact mem_range.mpr (by omega)
  have u := congrArg (coeff (n+2)) squareGF
  rw [F,coeff_mk,z,coeff_mul] at u
  simpa [fibs] using u

#print axioms allHits
#print axioms squareGF
#print axioms rowSum

end MarkedPairs
end
