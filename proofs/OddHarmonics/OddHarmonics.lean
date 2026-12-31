/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Peter Bala's squared-denominator observation, A350670, 30 Nov 2025.
  First prove a parameter identity over the rationals. Specializing the
  parameter gives the complete rational number, before taking denominators.
-/
module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace OddHarmonics

def transform (z : ℚ) (m : ℕ) :=
  ∑ k ∈ range m, z^(k+1)*(m.choose (k+1):ℚ)/(k+1)

def weighted (z : ℚ) (m : ℕ) :=
  ((m:ℚ)+1)*∑ k ∈ range (m+1), z^k*(m.choose k:ℚ)/(k+1)^2

lemma liftChoose (n k : ℕ) :
    ((n:ℚ)+1)*n.choose k=((n+1).choose (k+1):ℚ)*(k+1) := by
  exact_mod_cast Nat.add_one_mul_choose_eq n k

theorem shift (z : ℚ) (m : ℕ) : z*weighted z m = transform z (m+1) := by
  unfold weighted transform
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_succ]
  have a := liftChoose m k
  have hk : (k:ℚ)+1≠0 := by positivity
  field_simp
  linear_combination z^k*z*a

theorem step (z : ℚ) (m : ℕ) :
    transform z (m+1)=transform z m+((z+1)^(m+1)-1)/(m+1) := by
  have h : transform z m =
      ∑ k ∈ range (m+1), z^(k+1)*(m.choose (k+1):ℚ)/(k+1) := by
    rw [sum_range_succ]
    simp [transform]
  have b : (z+1)^(m+1)-1=∑ k ∈ range (m+1), z^(k+1)*((m+1).choose (k+1):ℚ) := by
    rw [add_pow,sum_range_succ']
    simp
  rw [h,b,div_eq_mul_inv,sum_mul,←sum_add_distrib,transform]
  refine sum_congr rfl fun k _ => ?_
  have hk : (k:ℚ)+1≠0 := by positivity
  have hm : (m:ℚ)+1≠0 := by positivity
  have a := liftChoose m k
  have c : ((m+1).choose (k+1):ℚ) = m.choose k + (m.choose (k+1):ℚ) := by
    exact_mod_cast Nat.choose_succ_succ' m k
  field_simp
  linear_combination z^(k+1)*((m:ℚ)+1)*c + z^(k+1)*a

theorem parameter (z : ℚ) (m : ℕ) :
    z*weighted z m = ∑ k ∈ range (m+1), ((z+1)^(k+1)-1)/(k+1) := by
  rw [shift]
  suffices ∀ n, transform z n = ∑ k ∈ range n, ((z+1)^(k+1)-1)/(k+1) from this _
  intro n
  induction n with
  | zero => simp [transform]
  | succ n ih => rw [step,ih,sum_range_succ]

def oddSum (n : ℕ) := ∑ j ∈ range (n+1), (1:ℚ)/(2*j+1)

lemma evenPower (j : ℕ) : ((-2:ℚ)+1)^(2*j)=1 := by
  rw [pow_mul]
  norm_num

theorem value (n : ℕ) : weighted (-2) (2*n+1) = oddSum n := by
  have h (m : ℕ) :
      transform (-2) (2*m)=(-2)*∑ j ∈ range m, (1:ℚ)/(2*j+1) := by
    induction m with
    | zero => simp [transform]
    | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega,step,step,ih,sum_range_succ,
        show 2*m+1+1=2*(m+1) by omega,evenPower,pow_succ,evenPower]
      push_cast
      ring
  apply mul_left_cancel₀ (by norm_num : (-2:ℚ)≠0)
  rw [shift,show 2*n+1+1=2*(n+1) by omega,h,oddSum]

theorem bala (n : ℕ) :
    (oddSum n).den = (((2:ℚ)*n+2)*∑ k ∈ range (2*n+2),
      (-2:ℚ)^k*((2*n+1).choose k:ℚ)/(k+1)^2).den := by
  rw [←value,weighted]
  push_cast
  rw [show (2:ℚ)*n+1+1=2*n+2 by ring]

#print axioms shift
#print axioms step
#print axioms parameter
#print axioms value
#print axioms bala
end OddHarmonics
end
