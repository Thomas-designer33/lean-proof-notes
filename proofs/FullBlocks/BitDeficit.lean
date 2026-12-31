/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A268672. A multiple of (X+1)^k is unique in each block of 2^k
  consecutive encodings aligned at a multiple of 2^k. Summing the
  resulting bounds leaves the binary weight as a deficit.
-/
module
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BitDeficit
open Polynomial Finset
abbrev K := ZMod 2
abbrev R := Polynomial K

def word (n : ℕ) : R :=
  if h : n=0 then 0 else C (n:K) + X*word (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

@[simp] lemma empty : word 0 = 0 := by rw [word];simp
theorem digit (n : ℕ) : word n = C (n:K)+X*word (n/2) := by
  by_cases h : n=0
  · simp [h]
  · rw [word];simp [h]

theorem coeffWord (n i : ℕ) : (word n).coeff i = ((n/2^i : ℕ):K) := by
  induction i generalizing n with
  | zero => rw [digit];simp
  | succ i ih =>
    rw [digit,coeff_add,coeff_C,ite_eq_right (Nat.succ_ne_zero _),zero_add,
      coeff_X_mul,ih,Nat.div_div_eq_div_mul,pow_succ']

theorem injective {x y : ℕ} (h : word x=word y) : x=y := by
  suffices ∀ n a b : ℕ, a+b ≤ n → word a=word b → a=b from this (x+y) x y le_rfl h
  intro n
  induction n with
  | zero => intro a b z _;omega
  | succ n ih =>
    intro a b z w
    have u := congrArg (fun f : R => f.coeff 0) w
    simp only [coeffWord,pow_zero,Nat.div_one] at u
    have v := (ZMod.natCast_eq_natCast_iff' a b 2).mp u
    have r : word (a/2) = word (b/2) := by
      ext i
      have e := congrArg (fun f : R => f.coeff (i+1)) w
      simpa only [coeffWord,Nat.div_div_eq_div_mul,pow_succ'] using e
    have k := ih (a/2) (b/2) (by omega) r
    omega

def mult (n : ℕ) := rootMultiplicity 1 (word n)
def partialSum (n : ℕ) := ∑ i ∈ range (n+1), mult i
def deficit (n : ℕ) := n-partialSum n
def weight (n : ℕ) := (Nat.digits 2 n).sum

@[simp] theorem noZero : mult 0 = 0 := by simp [mult]

theorem divides {n k : ℕ} (h : k ≤ mult n) : (X-C (1:K))^k ∣ word n :=
  (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd _ _)

theorem uniqueBlock {x y k : ℕ} (pos : 0<k) (a : (X-C (1:K))^k ∣ word x)
    (b : (X-C (1:K))^k ∣ word y) (q : x/2^k=y/2^k) : x=y := by
  apply injective
  apply sub_eq_zero.mp
  apply eq_zero_of_dvd_of_natDegree_lt (dvd_sub a b)
  have h : (word x-word y).natDegree ≤ k-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
    rw [coeff_sub,coeffWord,coeffWord,pow_add,← Nat.div_div_eq_div_mul,q,
      Nat.div_div_eq_div_mul,sub_self]
  rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  omega

theorem positiveBlock {x k : ℕ} (p : 0<k) (h : k ≤ mult x) : 0 < x/2^k := by
  by_contra! e
  have b : (X-C (1:K))^k ∣ word 0 := by simp
  have v := uniqueBlock p (divides h) b (by rw [Nat.zero_div];exact Nat.eq_zero_of_le_zero e)
  subst x
  simp at h
  omega

def level (n k : ℕ) := (range (n+1)).filter fun x => k≤mult x

theorem count (n k : ℕ) (p : 0<k) : #(level n k) ≤ n/2^k := by
  have e : #(level n k) ≤ #(Icc 1 (n/2^k)) := by
    apply card_le_card_of_injOn (fun x => x/2^k)
    · intro x hx
      obtain ⟨r,h⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨positiveBlock p h,Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp r))⟩
    · intro x hx y hy q
      exact uniqueBlock p (divides (mem_filter.mp hx).2) (divides (mem_filter.mp hy).2) q
  simpa using e

theorem layers (n : ℕ) :
    partialSum n = ∑ i ∈ range (Nat.log 2 n+1), #(level n (i+1)) := by
  let L := Nat.log 2 n+1
  have b (x : ℕ) (hx : x ∈ range (n+1)) : mult x ≤ L := by
    by_contra! a
    have j := positiveBlock (show 0<L by unfold L;omega) a.le
    have h : x < 2^L := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hx))
      (Nat.lt_pow_succ_log_self (by omega) n)
    rw [Nat.div_eq_of_lt h] at j
    omega
  unfold level partialSum
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have e : (range L).filter (fun i => i+1 ≤ mult x) = range (mult x) := by
    ext i
    simp only [mem_filter,mem_range]
    have v := b x hx
    omega
  have a := congrArg Finset.card e
  rw [card_filter,card_range] at a
  exact a.symm

theorem bound (n : ℕ) : partialSum n + weight n ≤ n := by
  have u : partialSum n ≤ ∑ i ∈ range (Nat.log 2 n+1), n/2^(i+1) := by
    rw [layers]
    exact sum_le_sum fun i _ => count n _ (Nat.succ_pos i)
  have v := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p:=2) n
  rw [show (2:ℕ)-1=1 by omega,one_mul] at v
  have r := u.trans_eq v
  have z := Nat.digit_sum_le 2 n
  unfold weight
  omega

theorem oneEval (n : ℕ) : (word n).eval 1 = (weight n:K) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · simp [z,weight]
    have p : 0<n := by omega
    rw [digit,eval_add,eval_C,eval_mul,eval_X,one_mul,ih (n/2)
      (Nat.div_lt_self p (by omega))]
    unfold weight
    rw [Nat.digits_of_two_le_of_pos (by omega : 2 ≤ 2) p,List.sum_cons,Nat.cast_add,
      ZMod.natCast_mod]

theorem weightPos {n : ℕ} (p : 0<n) : 0<weight n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have z : weight n=n%2+weight (n/2) := by
      unfold weight
      rw [Nat.digits_of_two_le_of_pos (by omega : 2≤2) p,List.sum_cons]
    by_cases b : n/2=0
    · omega
    · have v := ih (n/2) (by omega) (by omega)
      omega

theorem positive {n : ℕ} (p : 0<n) : 0 < deficit n := by
  unfold deficit
  have a := weightPos p
  have b := bound n
  omega

theorem onlyOne (n : ℕ) : deficit n=1 ↔ n=1 := by
  constructor
  · intro e
    unfold deficit at e
    have b := bound n
    have v := weightPos (n:=n) (by omega)
    have z : weight n=1 := by omega
    have t : mult n=0 := by
      apply rootMultiplicity_eq_zero
      simp [IsRoot,oneEval,z]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have a : partialSum (j+1)=partialSum j := by
      unfold partialSum
      rw [sum_range_succ _ (j+1),t,add_zero]
    change j+1-partialSum (j+1)=1 at e
    rw [a] at e
    by_contra ne
    have u := positive (n:=j) (by omega)
    unfold deficit at u
    omega
  · rintro rfl
    have u := positive (n:=1) (by omega)
    unfold deficit at *
    omega

#print axioms coeffWord
#print axioms uniqueBlock
#print axioms bound
#print axioms positive
#print axioms onlyOne

theorem stop (n : ℕ) : ∃ k ≤ (n+1)/2, partialSum^[k] n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases b : n=0
    · exact ⟨0,Nat.zero_le _,b⟩
    have u := positive (n:=n) (by omega)
    unfold deficit at u
    obtain ⟨k,hk,e⟩ := ih (partialSum n) (by omega)
    refine ⟨k+1,?_,by rw [Function.iterate_succ_apply,e]⟩
    by_cases a : n=1
    · omega
    · have r := (onlyOne n).not.mpr a
      unfold deficit at r
      omega

#print axioms stop

end BitDeficit
end
