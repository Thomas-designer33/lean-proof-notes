/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A262960. The factorial weights form a divisibility chain.
  The next weight is the sharp uniform modulus for any truncation
  of this Stirling transform.
-/
module
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace StirlingCut
open Finset Nat

/-- Weight for column i+1. -/
def w : ℕ → ℕ
  | 0 => 1
  | i+1 => w i*(i+4)*(i+5)

theorem weight (i : ℕ) : 144*w i = (i+3).factorial*(i+4).factorial := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [w,show i+1+3=i+3+1 by omega,show i+1+4=i+4+1 by omega,
      factorial_succ (i+4),factorial_succ (i+3)]
    calc
      _ = (144*w i)*(i+4)*(i+5) := by ring
      _ = _ := by rw [ih,show (i+4).factorial=(i+4)*(i+3).factorial from factorial_succ _];ring

theorem chain {i j : ℕ} (h : i≤j) : w i ∣ w j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih =>
    rw [w]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ih _) _

def cut (n r : ℕ) := ∑ i ∈ range r, stirlingSecond n (i+1)*w i
def a (n : ℕ) :=
  (∑ i ∈ range n, stirlingSecond n (i+1)*(i+3).factorial*(i+4).factorial)/144

theorem scaled (n : ℕ) : a n=cut n n := by
  have t : (∑ i ∈ range n, stirlingSecond n (i+1)*(i+3).factorial*(i+4).factorial)
      = 144*cut n n := by
    rw [cut,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,← weight]
    ring
  rw [a,t,Nat.mul_div_cancel_left _ (by omega)]

theorem tail (n r : ℕ) : ∃ q, a n=cut n r+w r*q := by
  rw [scaled]
  rcases le_total n r with h|h
  · refine ⟨0,?_⟩
    rw [mul_zero,add_zero,cut,cut]
    apply sum_subset (range_mono h)
    intro i _ hi
    rw [mem_range] at hi
    rw [stirlingSecond_eq_zero_of_lt (by omega : n<i+1),zero_mul]
  · suffices ∀ t, r≤t → ∃ q, cut n t=cut n r+w r*q from this n h
    intro t le
    induction t, le using Nat.le_induction with
    | base => exact ⟨0,by simp⟩
    | succ t ht ih =>
      obtain ⟨q,hq⟩ := ih
      obtain ⟨d,hd⟩ := chain ht
      refine ⟨q+stirlingSecond n (t+1)*d,?_⟩
      rw [cut,sum_range_succ,← cut,hq,hd]
      ring

theorem optimal (r M : ℕ) :
    (∀ n, ∃ q, a n=cut n r+M*q) ↔ M ∣ w r := by
  constructor
  · intro h
    obtain ⟨q,e⟩ := h (r+1)
    rw [scaled,cut,sum_range_succ,stirlingSecond_self,one_mul,← cut] at e
    exact ⟨q,Nat.add_left_cancel e⟩
  · rintro ⟨d,e⟩ n
    obtain ⟨q,u⟩ := tail n r
    exact ⟨d*q,by rw [u,e,mul_assoc]⟩

theorem last (n : ℕ) : a (n+1)%20=1 ∧ a (n+1)%10=1 := by
  obtain ⟨q,h⟩ := tail (n+1) 1
  rw [cut,sum_range_one,stirlingSecond_one_right,show w 1=20 by rfl,show w 0=1 by rfl] at h
  omega

lemma two (n : ℕ) : stirlingSecond (n+1) 2+1=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,← ih,stirlingSecond_succ_succ (n+1) 1,stirlingSecond_one_right,show (1:ℕ)+1=2 by rfl]
    omega

theorem finer (n : ℕ) : ∃ q, a (n+1)=1+20*(2^n-1)+600*q := by
  obtain ⟨q,h⟩ := tail (n+1) 2
  rw [cut,sum_range_succ _ 1,sum_range_one,stirlingSecond_one_right,
    show (1:ℕ)+1=2 by rfl,show w 2=600 by rfl,show w 1=20 by rfl,show w 0=1 by rfl] at h
  have u := two n
  exact ⟨q,by omega⟩

#print axioms weight
#print axioms scaled
#print axioms optimal
#print axioms last
#print axioms finer

end StirlingCut
end
