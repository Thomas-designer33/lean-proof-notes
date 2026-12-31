/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Peter Bala's coefficient-reciprocal conjecture on OEIS A003991.
  A half-plane certificate for symmetric rows decreasing to the middle.
  The sums here are the polynomial evaluations themselves.
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Rim
open Finset
open scoped ComplexConjugate
noncomputable section

variable {n k i : ℕ} {z u v : ℂ} {c : ℕ → ℝ}

def row (n : ℕ) (c : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ range (n+1), (c i : ℂ)*z^i

def Sym (n : ℕ) (c : ℕ → ℝ) := ∀ i, i≤n → c (n-i)=c i

theorem reverse (symm : Sym n c) (nz : z≠0) :
    z^n*row n c z⁻¹=row n c z := by
  unfold row
  rw [mul_sum,← sum_range_reflect (fun i => (c i:ℂ)*z^i) (n+1)]
  apply sum_congr rfl
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel,symm i le,show z^n=z^(n-i)*z^i by
    rw [← pow_add,Nat.sub_add_cancel le],inv_pow]
  calc
    _ = (c i:ℂ)*z^(n-i)*(z^i*(z^i)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ nz),mul_one]

theorem on_circle (symm : Sym n c) (inside : ∀ w : ℂ, ‖w‖<1 → row n c w≠0)
    (root : row n c z=0) : ‖z‖=1 := by
  rcases lt_trichotomy ‖z‖ 1 with lt|eq|gt
  · exact (inside z lt root).elim
  · exact eq
  · have nz : z≠0 := norm_pos_iff.mp (lt_trans zero_lt_one gt)
    have inv : ‖z⁻¹‖<1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ gt
    exact ((mul_ne_zero (pow_ne_zero n nz) (inside _ inv)) ((reverse symm nz).trans root)).elim

/-- A positive projection, without choosing arguments of complex numbers. -/
theorem identity (u v : ℂ) :
    2*((1-u)*(1+v)*conj (1+u*v)).re =
      (1-Complex.normSq u)*Complex.normSq (1+v) +
      (1-Complex.normSq v)*Complex.normSq (1-u) := by
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,Complex.normSq_apply]
  ring

def shell (n : ℕ) (z : ℂ) (k : ℕ) : ℂ := (1-z^k)*(1+z^(n+1-k))
def proj (n : ℕ) (z : ℂ) (k : ℕ) : ℝ := (shell n z k * conj (1+z^(n+1))).re

theorem projection (lt : ‖z‖<1) (pos : 0<k) (le : k≤n+1) : 0<proj n z k := by
  have norm (j : ℕ) (p : 0<j) : ‖z^j‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) lt p.ne'
  have small (j : ℕ) (p : 0<j) : 0 < 1-Complex.normSq (z^j) := by
    rw [Complex.normSq_eq_norm_sq]
    exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (norm j p) (by decide))
  have left : 0 < Complex.normSq (1+z^(n+1-k)) := by
    rw [Complex.normSq_pos]
    by_cases zero : n+1-k=0
    · rw [zero,pow_zero]; norm_num
    intro eq
    have e : z^(n+1-k)= -1 := by linear_combination eq
    have := norm _ (Nat.pos_of_ne_zero zero)
    rw [e,norm_neg,norm_one] at this
    exact lt_irrefl _ this
  have right : 0 ≤ 1-Complex.normSq (z^(n+1-k)) := by
    by_cases zero : n+1-k=0
    · rw [zero,pow_zero]; simp
    exact (small _ (Nat.pos_of_ne_zero zero)).le
  have positive := add_pos_of_pos_of_nonneg (mul_pos (small k pos) left)
    (mul_nonneg right (Complex.normSq_nonneg (1-z^k)))
  rw [← identity,← pow_add,Nat.add_sub_of_le le] at positive
  unfold proj shell
  linarith

theorem difference (z : ℂ) (le : i≤n) :
    shell n z (i+1)-shell n z i=(1-z)*(z^i+z^(n-i)) := by
  unfold shell
  rw [show n+1-(i+1)=n-i by omega,show n+1-i=n-i+1 by omega,pow_succ,pow_succ]
  ring

/-- Put the left half of a row in one list. A central coefficient
    contributes half its value from each direction. -/
def half (n : ℕ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  if 2*i<n then c i else if 2*i=n then c i/2 else 0

theorem split_row (symm : Sym n c) (z : ℂ) :
    row n c z=∑ i ∈ range (n+1), (half n c i : ℂ)*(z^i+z^(n-i)) := by
  have sum (i : ℕ) (le : i≤n) : half n c i+half n c (n-i)=c i := by
    unfold half
    rw [symm i le]
    split_ifs <;> first | omega | ring
  simp only [mul_add,Finset.sum_add_distrib]
  rw [← sum_range_reflect (fun i => (half n c i:ℂ)*z^(n-i)) (n+1),← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self le,← add_mul,← Complex.ofReal_add,sum i le]

theorem project_row (symm : Sym n c) (z : ℂ) :
    ((1-z)*row n c z*conj (1+z^(n+1))).re =
      ∑ i ∈ range (n+1), half n c i*(proj n z (i+1)-proj n z i) := by
  rw [split_row symm,mul_sum,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show (1-z)*((half n c i:ℂ)*(z^i+z^(n-i))) =
    (half n c i:ℂ)*((1-z)*(z^i+z^(n-i))) by ring,← difference z le,
    mul_assoc,sub_mul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.sub_re,proj]

theorem abel (a f : ℕ → ℝ) (n : ℕ) (base : f 0=0) :
    (∑ i ∈ range n, a i*(f (i+1)-f i)) =
    (∑ i ∈ range n, (a i-a (i+1))*f (i+1))+a n*f n := by
  induction n with
  | zero => simp [base]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih]; ring

theorem decreasing (symm : Sym n c) (pos : ∀ i, i≤n → 0<c i)
    (down : ∀ i, 2*i<n → c (i+1)≤c i)
    (root : row n c z=0) : ‖z‖=1 := by
  apply on_circle symm _ root
  intro w lt no
  have zero : proj n w 0=0 := by simp [proj,shell]
  have eq := project_row symm w
  rw [no,mul_zero,zero_mul,Complex.zero_re,abel _ _ _ zero,
    show half n c (n+1)=0 by simp [half,show ¬2*(n+1)<n by omega,show 2*(n+1)≠n by omega],
    zero_mul,add_zero] at eq
  have gt : 0 < ∑ i ∈ range (n+1), (half n c i-half n c (i+1))*proj n w (i+1) := by
    apply sum_pos'
    · intro i hi
      have le := Nat.le_of_lt_succ (mem_range.mp hi)
      apply mul_nonneg _ (projection lt (by omega) (by omega)).le
      have p := pos i le
      by_cases active : 2*i<n
      · have q := down i active
        unfold half
        split_ifs <;> first | omega | linarith
      · unfold half
        split_ifs <;> first | omega | linarith
    · refine ⟨n/2,mem_range.mpr (by omega),mul_pos ?_ (projection lt (by omega) (by omega))⟩
      have p := pos (n/2) (by omega)
      unfold half
      split_ifs <;> first | omega | linarith
  exact (ne_of_gt gt) eq.symm

/-- The row of length n+1 starts at the coefficient of X, not X⁰. -/
def recip (n i : ℕ) : ℝ := 1/(((i:ℝ)+1)*((↑(n-i):ℝ)+1))

def bala (n : ℕ) (z : ℂ) :=
  ∑ i ∈ range (n+1), z^(i+1)/(((i:ℂ)+1)*((↑(n-i):ℂ)+1))

theorem bala_eq (n : ℕ) (z : ℂ) : bala n z=z*row n (recip n) z := by
  unfold bala row
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold recip
  push_cast
  rw [pow_succ,div_eq_mul_inv,one_div]
  ring

theorem A003991 (n : ℕ) (nz : z≠0) (root : bala n z=0) : ‖z‖=1 := by
  rw [bala_eq] at root
  have eq := (mul_eq_zero.mp root).resolve_left nz
  refine decreasing ?_ ?_ ?_ eq
  · intro i hi
    unfold recip
    rw [Nat.sub_sub_self hi,mul_comm]
  · intro i _
    unfold recip
    positivity
  · intro i hi
    unfold recip
    apply one_div_le_one_div_of_le (by positivity)
    rw [Nat.cast_sub (by omega : i+1≤n),Nat.cast_sub (by omega : i≤n)]
    push_cast
    have bound : (2:ℝ)*i+1≤n := by exact_mod_cast hi
    nlinarith

#print axioms identity
#print axioms on_circle
#print axioms decreasing
#print axioms A003991
end
end Rim
