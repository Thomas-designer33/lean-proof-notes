/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  R. J. Mathar's recurrence in OEIS A137644.
  A polynomial antidifference for a binomial product.
  https://oeis.org/A137644
-/
module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Paths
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

def F (n k : ℕ) := C (n+k) k * C (n+k) (2*k)
def a (n : ℕ) := ∑ k ∈ range (n+1), F n k

def X (n k : ℚ) := (n+k)^2
def Y (n k : ℚ) := n*(n-k)
def B (k : ℚ) := k*(2*k-1)*(2*k)

theorem drop (n k : ℕ) (hn : 0<n) :
    X n k*F (n-1) k=Y n k*F n k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e := congrArg₂ (· * ·) (stay (n+k) k) (stay (n+k) (2*k))
  push_cast at e
  simp only [F,X,Y,Nat.succ_eq_add_one,Nat.add_sub_cancel,
    show n+1+k=n+k+1 by omega]
  push_cast
  linarith only [e]

theorem rise (n k : ℕ) :
    B ((k:ℚ)+1)*F n (k+1)=X (n+1) k*(n-k)*F n k := by
  have e := congrArg₂ (· * ·) (up (n+k) k) (up (n+k) (2*k+1))
  have t := right (n+k) (2*k)
  push_cast at e t
  simp only [F,X,B,← Nat.add_assoc,show 2*(k+1)=2*k+1+1 by omega]
  linear_combination (2*(k:ℚ)+1)*e + (n+k+1:ℚ)^2*C (n+k) k*t

theorem outside (n k : ℕ) (lt : n<k) : F n k=0 := by
  simp [F,C,Nat.choose_eq_zero_of_lt (by omega : n+k<2*k)]

def den (n k : ℚ) := X n k*X (n-1) k*X (n-2) k*X (n-3) k
def G (n k : ℕ) := F n k/den n k

theorem denpos (n k : ℕ) (hn : 4≤n) : 0<den n k := by
  have h : (4:ℚ)≤n := by exact_mod_cast hn
  have h₁ : 0<(n:ℚ)-1 := by linarith
  have h₂ : 0<(n:ℚ)-2 := by linarith
  have h₃ : 0<(n:ℚ)-3 := by linarith
  have h₄ : 0<(n:ℚ) := by linarith
  unfold den X
  positivity

theorem top (n k : ℕ) (hn : 4≤n) : F n k=den n k*G n k :=
  (mul_div_cancel₀ _ (denpos n k hn).ne').symm

def D1 (n k : ℚ) := Y n k*X (n-1) k*X (n-2) k*X (n-3) k
def D2 (n k : ℚ) := Y n k*Y (n-1) k*X (n-2) k*X (n-3) k
def D3 (n k : ℚ) := Y n k*Y (n-1) k*Y (n-2) k*X (n-3) k
def D4 (n k : ℚ) := Y n k*Y (n-1) k*Y (n-2) k*Y (n-3) k
theorem shifted (n k : ℕ) (hn : 4≤n) :
    F (n-1) k=D1 n k*G n k ∧
    F (n-2) k=D2 n k*G n k ∧
    F (n-3) k=D3 n k*G n k ∧
    F (n-4) k=D4 n k*G n k := by
  have nz (d : ℕ) (e : d<4) : X (↑(n-d)) k≠0 := by
    have h : (0:ℚ)<↑(n-d) := by exact_mod_cast (by omega : 0<n-d)
    unfold X
    positivity
  have h₀ := top n k hn
  have h1 : F (n-1) k=D1 n k*G n k := by
    apply mul_left_cancel₀ (nz 0 (by omega))
    rw [show n-1=n-0-1 by omega,drop _ _ (by omega),Nat.sub_zero,h₀]
    unfold D1 den
    ring
  have h2 : F (n-2) k=D2 n k*G n k := by
    apply mul_left_cancel₀ (nz 1 (by omega))
    rw [show n-2=n-1-1 by omega,drop _ _ (by omega),h1]
    rw [Nat.cast_sub (by omega : 1≤n)]
    norm_num only [Nat.cast_ofNat]
    unfold D2 D1
    ring
  have h3 : F (n-3) k=D3 n k*G n k := by
    apply mul_left_cancel₀ (nz 2 (by omega))
    rw [show n-3=n-2-1 by omega,drop _ _ (by omega),h2]
    rw [Nat.cast_sub (by omega : 2≤n)]
    norm_num only [Nat.cast_ofNat]
    unfold D3 D2
    ring
  have h4 : F (n-4) k=D4 n k*G n k := by
    apply mul_left_cancel₀ (nz 3 (by omega))
    rw [show n-4=n-3-1 by omega,drop _ _ (by omega),h3]
    rw [Nat.cast_sub (by omega : 3≤n)]
    norm_num only [Nat.cast_ofNat]
    unfold D4 D3
    ring
  exact ⟨h1,h2,h3,h4⟩

theorem advance (n k : ℕ) (hn : 4≤n) :
    B ((k:ℚ)+1)*G n (k+1)=X (n-3) k*(n-k)*G n k := by
  apply mul_left_cancel₀ (denpos n (k+1) hn).ne'
  rw [mul_left_comm,← top n (k+1) hn,rise,top n k hn]
  have e : den n (↑(k+1:ℕ)) = X (n+1) k * X n k * X (n-1) k * X (n-2) k := by
    unfold den X
    push_cast
    ring
  rw [e]
  unfold den
  ring

def R (n k : ℚ) := -n*(n-1)*(
    9*k^5 + (133*n-129)*k^4 + (534*n^2-1468*n+693)*k^3 +
    (982*n^3-4682*n^2+6215*n-1791)*k^2 +
    (881*n^4-6228*n^3+14731*n^2-12746*n+2490)*k +
    (n-3)*(n-2)*(341*n^3-1628*n^2+2015*n-540))

def L (n a b c d e : ℚ) := 45*n*(n-1)*a - 2*(157*n-66)*(n-1)*b +
  12*(-3*n^2+21*n-26)*c - 2*(14*n+3)*(n-2)*d - 4*(2*n-5)*(n-3)*e

set_option maxHeartbeats 4800000 in
theorem certificate (n k : ℚ) :
    L n (den n k) (D1 n k) (D2 n k) (D3 n k) (D4 n k) =
    R n (k+1)*X (n-3) k*(n-k) - R n k*B k := by
  unfold L den D1 D2 D3 D4 X Y R B
  ring


def H (n k : ℕ) := R n k*(B k*G n k)

theorem delta (n k : ℕ) (hn : 4≤n) :
    L n (F n k) (F (n-1) k) (F (n-2) k) (F (n-3) k) (F (n-4) k) =
      H n (k+1) - H n k := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := shifted n k hn
  simp only [H,Nat.cast_add,Nat.cast_one,advance n k hn,top n k hn,a₁,a₂,a₃,a₄]
  have c := congrArg (fun y => y*G n k) (certificate n k)
  unfold L at c ⊢
  linarith only [c]

theorem pad (n m : ℕ) (le : m≤n) :
    ∑ k ∈ range (n+1), F m k = a m := by
  symm
  exact sum_subset (range_mono (by omega)) fun k _ hk =>
    outside m k (by simp at hk; omega)

theorem recurrence (n : ℕ) (hn : 4≤n) :
    L n (a n) (a (n-1)) (a (n-2)) (a (n-3)) (a (n-4))=0 := by
  have h : ∑ k ∈ range (n+1), L n (F n k) (F (n-1) k) (F (n-2) k)
      (F (n-3) k) (F (n-4) k)=0 := by
    simp only [delta n _ hn]
    rw [sum_range_sub]
    simp [H,B,G,outside n (n+1) (by omega)]
  simp only [L,sum_add_distrib,sum_sub_distrib,← mul_sum,pad n n le_rfl,
    pad n (n-1) (by omega),pad n (n-2) (by omega),pad n (n-3) (by omega),
    pad n (n-4) (by omega)] at h
  exact h

/-- Directly the two binomial coefficients of OEIS A137644. -/
def sequence (n : ℕ) : ℕ := ∑ k ∈ range (n+1), (n+k).choose k * (n+k).choose (n-k)

theorem matches_sequence (n : ℕ) : (sequence n:ℚ)=a n := by
  simp only [sequence,a,F,C,Nat.cast_sum,Nat.cast_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [← Nat.choose_symm (by omega : n-k≤n+k),show n+k-(n-k)=2*k by
    have : k < n+1 := mem_range.mp hk
    omega]

theorem A137644 (n : ℕ) (hn : 4≤n) :
    45*(n:ℚ)*(n-1)*sequence n - 2*(157*n-66)*(n-1)*sequence (n-1)
    + 12*(-3*n^2+21*n-26)*sequence (n-2) - 2*(14*n+3)*(n-2)*sequence (n-3)
    - 4*(2*n-5)*(n-3)*sequence (n-4) = 0 := by
  simp only [matches_sequence]
  exact recurrence n hn

#print axioms certificate
#print axioms delta
#print axioms A137644
end Paths

