/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A276472. Four border entries of a modified Pascal triangle are
  determined by one pair of consecutive Fibonacci numbers.
-/
module
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PascalEdges
open Nat Finset

structure Triangle (T : ℕ → ℕ → ℕ) : Prop where
  top : T 1 1 = 1
  start : T 2 1 = 1
  pascal : ∀ n k, 1 ≤ k → k < n → T (n+1) (k+1) = T n k + T n (k+1)
  left : ∀ n, 2 ≤ n → T (n+1) 1 = T n 1 + T (n+1) 2
  right : ∀ n, 1 ≤ n → T (n+1) (n+1) = T n n + T (n+1) n

def E (m : ℕ) := fib (2*m)
def O (m : ℕ) := fib (2*m+1)

theorem evenStep (m : ℕ) : E (m+1) = E m + O m := by
  unfold E O
  rw [show 2*(m+1) = 2*m+2 by omega, fib_add_two]

theorem oddStep (m : ℕ) : O (m+1) = E m + 2*O m := by
  unfold E O
  rw [show 2*(m+1)+1=2*m+1+2 by omega, fib_add_two, fib_add_two (n:=2*m)]
  omega

def row (T : ℕ → ℕ → ℕ) (n : ℕ) := ∑ k ∈ range n, T n (k+1)

variable {T : ℕ → ℕ → ℕ} (h : Triangle T)
include h

theorem base : T 2 2 = 2 := by rw [h.right 1 (by omega),h.start,h.top]

theorem edges (m : ℕ) :
    T (m+2) 1 = 2*E m + O m ∧ T (m+2) 2 + E m = 2*O m ∧
    T (m+2) (m+1) = E m + O m ∧ T (m+2) (m+2) = E m + 2*O m := by
  induction m with
  | zero => simp [h.start,base h,E,O]
  | succ m ih =>
    obtain ⟨a,b,c,d⟩ := ih
    have u := h.pascal (m+2) 1 (by omega) (by omega)
    have v := h.pascal (m+2) (m+1) (by omega) (by omega)
    have w := h.left (m+2) (by omega)
    have z := h.right (m+2) (by omega)
    rw [evenStep, oddStep]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,c,d,u,v,w,z]

theorem sides (m : ℕ) :
    T (m+2) 1 + T (m+2) (m+2) = 3*T (m+2) (m+1) ∧
    T (m+2) 2 + T (m+2) (m+1) = 3*O m := by
  obtain ⟨a,b,c,d⟩ := edges h m
  omega

theorem twoBack (m : ℕ) :
    T (m+4) 1 + T (m+2) (m+2) = T (m+4) (m+4) ∧
    T (m+4) 2 + T (m+2) (m+1) = T (m+4) (m+3) := by
  obtain ⟨a,b,c,d⟩ := edges h (m+2)
  obtain ⟨_,_,u,v⟩ := edges h m
  simp only [evenStep, oddStep] at a b c d
  constructor <;> linarith

theorem depthThree (m : ℕ) :
    T (m+3) 3 = T (m+2) 1 + 4 ∧
    T (m+3) (m+1) = T (m+2) (m+2) + 2 := by
  induction m with
  | zero =>
    have a := h.left 2 (by omega)
    have b := h.pascal 2 1 (by omega) (by omega)
    have c := h.right 2 (by omega)
    constructor <;> linarith only [base h,h.start,a,b,c]
  | succ m ih =>
    obtain ⟨a,b⟩ := ih
    have u := h.pascal (m+3) 2 (by omega) (by omega)
    have v := h.pascal (m+3) (m+1) (by omega) (by omega)
    have w := h.left (m+2) (by omega)
    have z := h.right (m+2) (by omega)
    constructor <;> linarith

theorem rowStep (m : ℕ) :
    row T (m+3) = 2 * row T (m+2) + 3*O (m+1) := by
  have e : (∑ k ∈ range (m+1), T (m+3) (k+1+1)) =
      (∑ k ∈ range (m+1), T (m+2) (k+1)) +
      (∑ k ∈ range (m+1), T (m+2) (k+1+1)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k hk => h.pascal (m+2) (k+1) (by omega)
      (by have := mem_range.mp hk; omega)
  have a := sum_range_succ (fun k => T (m+2) (k+1)) (m+1)
  have b := sum_range_succ' (fun k => T (m+2) (k+1)) (m+1)
  have u := h.left (m+2) (by omega)
  have v := h.right (m+2) (by omega)
  have w := (sides h (m+1)).2
  unfold row
  rw [sum_range_succ _ (m+2), sum_range_succ' _ (m+1), e]
  linarith only [a,b,u,v,w]

theorem totals (m : ℕ) :
    row T (m+2) + 3*2^(m+1) = 3 * E (m+2) := by
  induction m with
  | zero =>
    rw [row,sum_range_succ _ 1,sum_range_succ _ 0]
    simp [h.start,base h,E,fib_add_two]
  | succ m ih =>
    have a := rowStep h m
    have b := evenStep m
    have c := oddStep m
    have d := evenStep (m+1)
    have e := evenStep (m+2)
    have f := oddStep (m+1)
    rw [pow_succ _ (m+1)]
    linarith

theorem inside (m : ℕ) :
    row T (m+2) + 3*2^(m+1) = T (m+2) 1 + T (m+2) (m+2) + 3*O (m+1) := by
  have a := totals h m
  have b := (sides h m).1
  have c := (edges h m).2.2.1
  linarith only [a,b,c,evenStep m,evenStep (m+1)]

theorem reflection (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    3 ∣ T n k + T n (n+1-k) := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    have t := (sides h 0).1
    have : k=1 ∨ k=2 := by omega
    rcases this with rfl|rfl <;> exact ⟨T 2 1,by linarith⟩
  | succ n hn ih =>
    have t : T (n+1) 1 + T (n+1) (n+1) = 3*T (n+1) n := by
      simpa only [show n-1+2=n+1 by omega, show n-1+1=n by omega] using (sides h (n-1)).1
    by_cases a : k=1
    · subst k
      rw [Nat.add_sub_cancel_right]; exact ⟨_,t⟩
    by_cases b : k=n+1
    · subst k
      rw [Nat.add_sub_cancel_left,add_comm]; exact ⟨_,t⟩
    obtain ⟨j,rfl⟩ := exists_eq_succ_of_ne_zero (show k≠0 by omega)
    obtain ⟨u,hu⟩ := ih j (by omega) (by omega)
    obtain ⟨v,hv⟩ := ih (j+1) (by omega) (by omega)
    rw [show n+1-(j+1)=n-j by omega] at hv
    rw [show n+1-j=n-j+1 by omega] at hu
    rw [show n+1+1-(j+1)=n-j+1 by omega, h.pascal _ _ (by omega) (by omega),
      h.pascal n (n-j) (by omega) (by omega)]
    exact ⟨u+v, by linarith⟩

theorem center (m : ℕ) : 3 ∣ T (2*m+3) (m+2) := by
  have a := reflection h (2*m+3) (m+2) (by omega) (by omega) (by omega)
  rw [show 2*m+3+1-(m+2)=m+2 by omega] at a
  omega

#print axioms edges
#print axioms sides
#print axioms twoBack
#print axioms depthThree
#print axioms totals
#print axioms inside
#print axioms reflection
#print axioms center
end PascalEdges
end
