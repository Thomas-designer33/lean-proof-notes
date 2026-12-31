/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A383915 (Michel Marcus, May 2025) and A162431 (Paul D. Hanna).
  The boundary is excluded. We first prove a disk identity at every
  integer cutoff, then subtract at neighboring triangular numbers.
-/
module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Finset PowerSeries
namespace CircleLayers

def T (k : ℕ) := k*(k+1)/2

lemma two (k : ℕ) : 2*T k=k*(k+1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd k with ⟨j,h⟩|⟨j,h⟩
  · exact dvd_mul_of_dvd_left ⟨j,by omega⟩ _
  · exact dvd_mul_of_dvd_right ⟨j+1,by omega⟩ _

lemma step (k : ℕ) : T (k+1)=T k+k+1 := by
  nlinarith [two k,two (k+1)]

lemma mono : StrictMono T := strictMono_nat_of_lt_succ fun k => by rw [step];omega

/-- The two integers at each possible distance from 1/2. -/
def chooseSide (i : ℕ) (b : Bool) : ℤ := if b then i+1 else -(i:ℤ)
lemma covers (x : ℤ) : ∃ i b, chooseSide i b=x := by
  by_cases h : x≤0
  · exact ⟨(-x).toNat,false,by simp [chooseSide];omega⟩
  · exact ⟨(x-1).toNat,true,by simp [chooseSide];omega⟩

lemma unique {i j : ℕ} {b c : Bool} (h : chooseSide i b = chooseSide j c) :
    i=j ∧ b=c := by
  unfold chooseSide at h
  split at h <;> split at h <;> simp_all <;> omega

lemma dist (i : ℕ) (b : Bool) :
    (2*chooseSide i b-1)^2 = 8*(T i:ℤ)+1 := by
  have e := congrArg (Nat.cast : ℕ → ℤ) (two i)
  push_cast at e
  unfold chooseSide
  split <;> nlinarith

def inside (m : ℕ) (p : ℤ × ℤ) :=
  (2*p.1-1)^2+(2*p.2-1)^2 < 8*(m:ℤ)+2

def pairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (range (m+1) ×ˢ range (m+1)).filter fun p => T p.1+T p.2=m

lemma belongs (m i j : ℕ) : (i,j) ∈ pairs m ↔ T i + T j = m := by
  have hi : i ≤ T i := mono.id_le i
  have hj : j ≤ T j := mono.id_le j
  simp only [pairs,mem_filter,mem_product,mem_range]
  omega

open Classical in
def S : PowerSeries ℕ := mk fun m => if ∃ k, T k=m then 1 else 0

theorem countPairs (m : ℕ) : coeff m (S^2) = (pairs m).card := by
  classical
  let q : ℕ × ℕ → Prop := fun p => (∃ i, T i=p.1) ∧ (∃ j, T j=p.2)
  let s := (antidiagonal m).filter q
  have r : s = (pairs m).image (fun p => (T p.1,T p.2)) := by
    ext ⟨i,j⟩
    simp only [s,q,mem_filter,Finset.mem_antidiagonal,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨e,⟨u,rfl⟩,⟨v,rfl⟩⟩
      exact ⟨(u,v),(belongs _ _ _).mpr e,rfl,rfl⟩
    · rintro ⟨⟨u,v⟩,h,rfl,rfl⟩
      exact ⟨(belongs _ _ _).mp h,⟨u,rfl⟩,⟨v,rfl⟩⟩
  have inj : Function.Injective (fun p : ℕ × ℕ => (T p.1,T p.2)) := by
    intro x y e
    exact Prod.ext (mono.injective (congrArg Prod.fst e)) (mono.injective (congrArg Prod.snd e))
  have h : s.card = (pairs m).card := by rw [r,card_image_of_injective _ inj]
  rw [← h,pow_two,coeff_mul,show s.card = ∑ _p ∈ s, (1:ℕ) by simp]
  unfold s
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [S,coeff_mk]
  split_ifs <;> simp_all

abbrev Code := ((_ : ℕ) × (ℕ × ℕ)) × (Bool × Bool)
def codes (m : ℕ) : Finset Code :=
  ((range m).sigma pairs) ×ˢ univ

def decode (c : Code) : ℤ × ℤ :=
  (chooseSide c.1.2.1 c.2.1, chooseSide c.1.2.2 c.2.2)
def disk (m : ℕ) := (codes m).image decode

lemma memCode (m k i j : ℕ) (b c : Bool) :
    (⟨k,i,j⟩,b,c) ∈ codes m ↔ k<m ∧ T i + T j=k := by
  simp [codes,belongs]

theorem geometric (m : ℕ) (p : ℤ × ℤ) : p ∈ disk m ↔ inside m p := by
  rw [disk,mem_image]
  constructor
  · rintro ⟨⟨⟨k,i,j⟩,b,c⟩,h,rfl⟩
    rw [memCode] at h
    simp only [inside,decode,dist]
    omega
  obtain ⟨i,b,hi⟩ := covers p.1
  obtain ⟨j,c,hj⟩ := covers p.2
  intro h
  refine ⟨(⟨T i+T j,i,j⟩,b,c),(memCode ..).mpr ⟨?_,rfl⟩,Prod.ext hi hj⟩
  rw [inside,← hi,← hj,dist,dist] at h
  omega

theorem area (m : ℕ) : (disk m).card = 4*∑ k ∈ range m, coeff k (S^2) := by
  have inj : Set.InjOn decode (codes m) := by
    rintro ⟨⟨k,i,j⟩,b,c⟩ h ⟨⟨l,u,v⟩,d,e⟩ g eq
    rw [mem_coe,memCode] at h g
    simp only [decode,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := unique eq.1
    obtain ⟨rfl,rfl⟩ := unique eq.2
    obtain rfl : k=l := by omega
    rfl
  rw [disk,card_image_of_injOn inj,codes,card_product,card_sigma]
  simp only [countPairs]
  simp [Fintype.card_prod,mul_comm]

def A (n : ℕ) := (disk (T n)).card
def B (n : ℕ) := ∑ k ∈ Ico (T n) (T n+n+1), coeff k (S^2)

theorem circle (n : ℕ) (x y : ℤ) :
    (x,y) ∈ disk (T n) ↔ (2*x-1)^2+(2*y-1)^2 < (2*(n:ℤ)+1)^2+1 := by
  have e := congrArg (Nat.cast : ℕ → ℤ) (two n)
  push_cast at e
  rw [geometric,inside]
  simp only
  rw [show 8*(T n:ℤ)+2=(2*(n:ℤ)+1)^2+1 by nlinarith]

theorem layers (m n : ℕ) (h : m ≤ n) :
    (disk n).card = (disk m).card + 4*∑ k ∈ Ico m n, coeff k (S^2) := by
  rw [area,area,← mul_add,sum_range_add_sum_Ico _ h]

theorem conjecture (n : ℕ) : A (n+1) = A n+4*B n := by
  rw [A,A,layers (T n) (T (n+1)) (mono.monotone (Nat.le_succ n)),B,step]

#print axioms countPairs
#print axioms geometric
#print axioms circle
#print axioms layers
#print axioms conjecture
end CircleLayers
end
