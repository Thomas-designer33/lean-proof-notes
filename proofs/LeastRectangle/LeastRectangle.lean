/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Clark Kimberling and Peter Bala, OEIS A237757.
  https://oeis.org/A237757
  Formal enumeration by a rectangle bijection for any length profile.
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace LeastRectangle
open Finset PowerSeries
abbrev Part := List ℕ
abbrev S := PowerSeries ℤ

/-- Weakly increasing nonnegative lists of fixed length and weight. -/
def weak (d n : ℕ) : Set Part :=
  {p | p.length=d ∧ p.Pairwise (· ≤ ·) ∧ p.sum=n}

def raiseBy (m : ℕ) (p : Part) := p.map (m+·)

theorem raise_inj (m : ℕ) : Function.Injective (raiseBy m) :=
  List.map_injective_iff.mpr fun _ _ e => Nat.add_left_cancel e

theorem weight (m : ℕ) (p : Part) : (raiseBy m p).sum = m*p.length+p.sum := by
  induction p with
  | nil => simp [raiseBy]
  | cons a p ih =>
    change m+a+(raiseBy m p).sum = _
    rw [ih,List.length_cons,List.sum_cons,Nat.mul_succ]
    omega

theorem ordered (m : ℕ) (p : Part) :
    (raiseBy m p).Pairwise (· ≤ ·) ↔ p.Pairwise (· ≤ ·) := by
  simp [raiseBy,List.pairwise_map]

theorem lower (m : ℕ) (p : Part) (h : ∀ i ∈ p, m ≤ i) : ∃ q, raiseBy m q = p := by
  refine ⟨p.map (·-m),?_⟩
  rw [raiseBy,List.map_map]
  calc
    _ = p.map id := List.map_congr_left fun i hi => Nat.add_sub_of_le (h i hi)
    _ = _ := List.map_id p

theorem rows (d n : ℕ) : weak (d+1) n =
    (List.cons 0 '' weak d n) ∪
    (if d+1≤n then raiseBy 1 '' weak (d+1) (n-(d+1)) else ∅) := by
  ext p
  constructor
  · rintro ⟨hl,hs,hw⟩
    by_cases h : 0 ∈ p
    · left
      cases p with
      | nil => simp at h
      | cons a p =>
        obtain ⟨v,b⟩ := List.pairwise_cons.mp hs
        have z : a=0 := by
          rcases List.mem_cons.mp h with e|e
          · exact e.symm
          · exact Nat.eq_zero_of_le_zero (v 0 e)
        subst a
        exact ⟨p,⟨by simpa using hl,b,by simpa using hw⟩,rfl⟩
    · right
      obtain ⟨q,rfl⟩ := lower 1 p (by
        intro i hi
        exact Nat.one_le_iff_ne_zero.mpr (fun e => h (e ▸ hi)))
      have u : q.length=d+1 := by simpa [raiseBy] using hl
      rw [weight,u,one_mul] at hw
      rw [ite_eq_left (by omega)]
      exact ⟨q,⟨u,(ordered 1 q).mp hs,by omega⟩,rfl⟩
  · rintro (⟨q,⟨a,b,c⟩,rfl⟩|v)
    · simp [weak,a,List.pairwise_cons,b,c]
    · split at v
      · obtain ⟨q,⟨a,b,c⟩,rfl⟩ := v
        exact ⟨by simp [raiseBy,a],(ordered _ _).mpr b,by rw [weight,a,c,one_mul]; omega⟩
      · exact False.elim v

theorem empty_row (n : ℕ) : weak 0 n = if n=0 then {[]} else ∅ := by
  ext p
  cases p <;> split <;> simp_all [weak]
  omega

theorem finite (d n : ℕ) : (weak d n).Finite := by
  induction d generalizing n with
  | zero => rw [empty_row]; split <;> simp
  | succ d ih =>
    induction n using Nat.strong_induction_on with
    | ind n hn =>
      rw [rows]
      apply Set.Finite.union ((ih n).image _)
      split
      · exact (hn (n-(d+1)) (by omega)).image _
      · exact Set.finite_empty

theorem count (d n : ℕ) : (weak (d+1) n).ncard =
    (weak d n).ncard + if d+1≤n then (weak (d+1) (n-(d+1))).ncard else 0 := by
  rw [rows]
  split
  · rw [Set.ncard_union_eq _ ((finite _ _).image _) ((finite _ _).image _),
        Set.ncard_image_of_injective _ List.cons_injective,
        Set.ncard_image_of_injective _ (raise_inj _)]
    apply Set.disjoint_left.mpr
    rintro _ ⟨p,_,rfl⟩ ⟨q,_,eq⟩
    cases q <;> simp [raiseBy] at eq
  · simp [Set.ncard_image_of_injective _ List.cons_injective]

def F (d : ℕ) : S := PowerSeries.mk fun n => ↑(weak d n).ncard

theorem factor (d : ℕ) : (1-X^(d+1))*F (d+1)=F d := by
  ext n
  rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul']
  simp only [F,coeff_mk,count d n,Nat.cast_add]
  split <;> simp

def denominator (d : ℕ) : S := ∏ j ∈ range d, (1-X^(j+1))

theorem reciprocal (d : ℕ) : denominator d * F d = 1 := by
  induction d with
  | zero =>
    simp only [denominator,range_zero,prod_empty,one_mul]
    ext n
    rw [F,coeff_mk,coeff_one,empty_row]
    split <;> simp
  | succ d ih =>
    rw [denominator,prod_range_succ,mul_assoc,factor]
    exact ih

/-- Partitions with minimum m, d further entries, and total n. -/
def block (m d n : ℕ) : Set Part :=
  {p | ∃ q, p=m::q ∧ q.length=d ∧ (m::q).Pairwise (· ≤ ·) ∧ (m::q).sum=n}

def attach (m : ℕ) (p : Part) := m::raiseBy m p

theorem rectangle (m d n : ℕ) : block m d n =
    if m*(d+1)≤n then attach m '' weak d (n-m*(d+1)) else ∅ := by
  ext p
  constructor
  · rintro ⟨q,rfl,hl,hs,hw⟩
    obtain ⟨ge,sorted⟩ := List.pairwise_cons.mp hs
    obtain ⟨u,rfl⟩ := lower m q ge
    have t : u.length=d := by simpa [raiseBy] using hl
    rw [List.sum_cons,weight,t] at hw
    rw [Nat.mul_succ,ite_eq_left (by omega)]
    exact ⟨u,⟨t,(ordered _ _).mp sorted,by omega⟩,rfl⟩
  · intro v
    split at v
    · obtain ⟨u,⟨a,b,c⟩,rfl⟩ := v
      refine ⟨raiseBy m u,rfl,by simp [raiseBy,a],List.pairwise_cons.mpr
        ⟨?_,(ordered _ _).mpr b⟩,?_⟩
      · intro i hi
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
        omega
      · rw [List.sum_cons,weight,a,c]
        rw [Nat.mul_succ] at *
        omega
    · exact False.elim v

theorem block_finite (m d n : ℕ) : (block m d n).Finite := by
  rw [rectangle]
  split
  · exact (finite _ _).image _
  · exact Set.finite_empty

theorem block_count (m d n : ℕ) : ((block m d n).ncard : ℤ) =
    coeff n (X^(m*(d+1))*F d) := by
  rw [rectangle,coeff_X_pow_mul']
  split
  · rw [Set.ncard_image_of_injective _
      (show Function.Injective (attach m) from List.cons_injective.comp (raise_inj _)),
      F,coeff_mk]
  · simp

/-- The positive minimum m is prescribed to have d(m)+1 parts. -/
def allParts (d : ℕ → ℕ) (n : ℕ) : Set Part :=
  {p | ∃ m, p ∈ block (m+1) (d (m+1)) n}

def upto (d : ℕ → ℕ) (n k : ℕ) : Set Part :=
  {p | ∃ m<k, p ∈ block (m+1) (d (m+1)) n}

def partialGF (d : ℕ → ℕ) (k : ℕ) : S :=
  ∑ m ∈ range k, X^((m+1)*(d (m+1)+1))*F (d (m+1))

theorem add_block (d : ℕ → ℕ) (n k : ℕ) : upto d n (k+1) =
    upto d n k ∪ block (k+1) (d (k+1)) n := by
  ext p
  constructor
  · rintro ⟨m,lt,h⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with v|rfl
    · exact .inl ⟨m,v,h⟩
    · exact .inr h
  · rintro (⟨m,lt,h⟩|h)
    · exact ⟨m,by omega,h⟩
    · exact ⟨k,by omega,h⟩

theorem upto_count (d : ℕ → ℕ) (n k : ℕ) :
    (upto d n k).Finite ∧ ((upto d n k).ncard : ℤ) = coeff n (partialGF d k) := by
  induction k with
  | zero =>
    have e : upto d n 0 = ∅ := by ext; simp [upto]
    simp [e,partialGF]
  | succ k ih =>
    have dis : Disjoint (upto d n k) (block (k+1) (d (k+1)) n) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨m,lt,q,rfl,_⟩ ⟨u,e,_⟩
      have := (List.cons.inj e).1
      omega
    rw [add_block]
    refine ⟨ih.1.union (block_finite _ _ _),?_⟩
    rw [Set.ncard_union_eq dis ih.1 (block_finite _ _ _),Nat.cast_add,ih.2,block_count,
      partialGF,partialGF,sum_range_succ,map_add]

theorem limit (d : ℕ → ℕ) (n k : ℕ) (h : n≤k) :
    (allParts d n).Finite ∧ ((allParts d n).ncard : ℤ) = coeff n (partialGF d k) := by
  have e : allParts d n = upto d n k := by
    ext p
    constructor
    · rintro ⟨m,hp⟩
      have keep := hp
      obtain ⟨q,_,_,_,w⟩ := hp
      rw [List.sum_cons] at w
      exact ⟨m,by omega,keep⟩
    · rintro ⟨m,_,hp⟩
      exact ⟨m,hp⟩
  rw [e]
  exact upto_count d n k


def partitions (n : ℕ) : Set Part :=
  {p | ∃ m q, 0<m ∧ p=m::q ∧ p.length=2*m ∧ p.Pairwise (· ≤ ·) ∧ p.sum=n}

def twice (m : ℕ) := 2*m-1

theorem identification (n : ℕ) : partitions n = allParts twice n := by
  ext p
  constructor
  · rintro ⟨m,q,h,rfl,hl,hs,hw⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [List.length_cons] at hl
    exact ⟨j,q,rfl,by unfold twice; omega,hs,hw⟩
  · rintro ⟨m,q,rfl,hl,hs,hw⟩
    unfold twice at hl
    exact ⟨m+1,q,by omega,rfl,by rw [List.length_cons]; omega,hs,hw⟩

/-- The exact coefficient after every sufficiently long truncation.
    F d is the reciprocal of the product of 1-X^j for 1 ≤ j ≤ d. -/
theorem A237757 (n k : ℕ) (h : n≤k) :
    (partitions n).Finite ∧ ((partitions n).ncard : ℤ) =
    coeff n (∑ j ∈ range k, X^(2*(j+1)^2)*F (2*j+1)) := by
  have e : partialGF twice k = ∑ j ∈ range k, X^(2*(j+1)^2)*F (2*j+1) := by
    refine sum_congr rfl fun j _ => ?_
    rw [show twice (j+1)=2*j+1 by unfold twice; omega,
      show (j+1)*(2*j+1+1)=2*(j+1)^2 by ring]
  rw [identification,← e]
  exact limit twice n k h

#print axioms rectangle
#print axioms reciprocal
#print axioms limit
#print axioms A237757
end LeastRectangle
end

