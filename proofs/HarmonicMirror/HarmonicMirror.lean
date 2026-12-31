/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A reflected summation-by-parts formula on any positive Pascal row.
  Peter Bala's conjecture, OEIS A259557, November 27, 2026.
  https://oeis.org/A259557
-/
module
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Mirror
open Finset


def C (m i : ℕ) : ℚ := m.choose i

theorem up (n k : ℕ) :
    (k+1:ℚ)*C (n+1) (k+1)=(n+1:ℚ)*C n k := by
  unfold C
  rw [mul_comm]
  exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm

theorem stay (n k : ℕ) :
    (n+1-(k:ℚ))*C (n+1) k=(n+1:ℚ)*C n k := by
  by_cases h : k≤n+1
  · unfold C
    have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n k)
    push_cast [h] at e
    linarith
  · simp [C,Nat.choose_eq_zero_of_lt (by omega : n+1<k),
      Nat.choose_eq_zero_of_lt (by omega : n<k)]

theorem right (n k : ℕ) :
    (k+1:ℚ)*C n (k+1)=((n:ℚ)-k)*C n k := by
  have e : C (n+1) (k+1) = C n k + C n (k+1) := by simp [C,Nat.choose_succ_succ']
  have h := up n k
  rw [e] at h
  linarith


def W (m k : ℕ) : ℚ := C m k ^ 2
def V (m k : ℕ) : ℚ := W m k * (k^2*harmonic k - k)
def J (m k : ℕ) := V m k - V m (m+1-k)
def term (m k : ℕ) := W m k * (2*k-m) * (harmonic k - harmonic (m-k))

theorem ratio (m k : ℕ) :
    ((k:ℚ)+1)^2 * W m (k+1) = ((m:ℚ)-k)^2 * W m k := by
  simp only [W,← mul_pow,right]

theorem step (m k : ℕ) :
    V m (k+1)-V m k = W m k * (k - m*(2*(k:ℚ)-m)*harmonic k) := by
  have e : (((k:ℚ)+1)^2*harmonic (k+1)-(k+1))=((k:ℚ)+1)^2*harmonic k := by
    rw [harmonic_succ]
    push_cast
    field_simp
    ring
  unfold V
  push_cast
  rw [e]
  linear_combination harmonic k * ratio m k

theorem diff (m k : ℕ) (le : k≤m) :
    J m (k+1)-J m k = (m:ℚ)*(W m k - term m k) := by
  have e : W m (m-k) = W m k := by simp [W,C,Nat.choose_symm le]
  have H : J m (k+1)-J m k = (V m (k+1)-V m k)+(V m (m-k+1)-V m (m-k)) := by
    unfold J
    rw [show m+1-(k+1)=m-k by omega,show m+1-k=m-k+1 by omega]
    ring
  rw [H,step,step,e,Nat.cast_sub le]
  unfold term
  ring

theorem all_rows (m : ℕ) (pos : 0<m) :
    ∑ k ∈ range (m+1), term m k = (2*m).choose m := by
  have e : (m:ℚ)*((∑ k ∈ range (m+1), W m k)-(∑ k ∈ range (m+1), term m k))=0 := by
    rw [← sum_sub_distrib,mul_sum]
    refine (sum_congr rfl (g:=fun k => J m (k+1)-J m k)
      (fun k hk => (diff m k (mem_range_succ_iff.mp hk)).symm)).trans ?_
    rw [sum_range_sub]
    simp [J,V,W,C]
  have h := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity))
  rw [← h,← Nat.sum_range_choose_sq]
  simp [W,C]

theorem center (u : ℕ) (pos : 0<u) :
    ((2*u).choose u : ℚ)=2*((2*u-1).choose u : ℚ) := by
  have h := Nat.choose_mul_succ_eq (2*u-1) u
  rw [show 2*u-1+1=2*u by omega,show 2*u-u=u by omega] at h
  have a := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at a
  apply mul_right_cancel₀ (by positivity : (u:ℚ)≠0)
  linarith only [a]

/-- Bala's expression in the index k=n+j, so the harmonic numbers have natural indices. -/
theorem A259557 (n : ℕ) (pos : 0<n) :
    (∑ k ∈ range (2*n+1), ((2*n).choose k:ℚ)^2 * ((k:ℚ)-n) *
      (harmonic k-harmonic (2*n-k))) = (4*n-1).choose (2*n) := by
  have h := all_rows (2*n) (by omega)
  rw [center _ (by omega),show 2*(2*n)=4*n by omega] at h
  apply mul_left_cancel₀ (by norm_num : (2:ℚ)≠0)
  rw [← h,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold term W C
  push_cast
  ring

#print axioms diff
#print axioms all_rows
#print axioms A259557
end Mirror
