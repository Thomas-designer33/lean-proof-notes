/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A257583. Even derivatives of the symmetric logarithm start
  at order two. The correction proposed for a series at zero
  is incompatible with its stated lower limit.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
namespace EntropyOrder
open Real Filter
open scoped Topology

def a : ℕ → ℕ
  | 0 => 4
  | n+1 => 8*(n+1)*(2*n+1)*a n

theorem closed (n : ℕ) : a n=2^(2*n+2)*(2*n).factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [a,ih,show 2*(n+1)=2*n+1+1 by omega,
      Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n),pow_add _ (2*n+1+1) 2]
    ring

noncomputable section
def g (x : ℝ) := x*log x
def f := g+(fun x => g (1-x))

lemma half (k : ℕ) :
    iteratedDeriv (k+2) g (1/2)=(-1:ℝ)^k*k.factorial*2^(k+1) := by
  have t : deriv g =ᶠ[𝓝 (1/2:ℝ)] (fun x => 1+log x) := by
    filter_upwards [eventually_ne_nhds (by norm_num : (1/2:ℝ)≠0)] with x hx
    exact (hasDerivAt_mul_log hx).deriv.trans (add_comm _ _)
  have v : deriv log =ᶠ[𝓝 (1/2:ℝ)] (Inv.inv : ℝ → ℝ) := by
    filter_upwards [eventually_ne_nhds (by norm_num : (1/2:ℝ)≠0)] with x hx
    exact (hasDerivAt_log hx).deriv
  rw [iteratedDeriv_succ',t.iteratedDeriv_eq,iteratedDeriv_const_add (by omega),
      iteratedDeriv_succ',v.iteratedDeriv_eq,iteratedDeriv_eq_iterate,iter_deriv_inv,
      show (-1:ℤ)-k= -↑(k+1:ℕ) by omega,zpow_neg,zpow_natCast,← inv_pow]
  norm_num

lemma reflection (k : ℕ) : iteratedDeriv k f (1/2) =
    (1+(-1:ℝ)^k)*iteratedDeriv k g (1/2) := by
  have u : ContDiffAt ℝ k g (1/2) :=
    contDiffAt_id.mul (contDiffAt_log.mpr (by norm_num))
  have v : ContDiffAt ℝ k (fun x => g (1-x)) (1/2) := by
    have h : ContDiffAt ℝ k (fun x : ℝ => 1-x) (1/2) := contDiffAt_const.sub contDiffAt_id
    exact h.mul (h.log (by norm_num))
  rw [f,iteratedDeriv_add u v,iteratedDeriv_comp_const_sub]
  norm_num
  ring

theorem odd (n : ℕ) : iteratedDeriv (2*n+1) f (1/2)=0 := by
  rw [reflection,pow_succ,pow_mul,neg_one_sq,one_pow]
  ring

theorem even (n : ℕ) : iteratedDeriv (2*n+2) f (1/2)=(a n:ℝ) := by
  rw [reflection,half,pow_add _ _ 2,pow_mul,neg_one_sq,one_pow,closed]
  push_cast
  ring

theorem coefficient (n : ℕ) : iteratedDeriv (2*n+2) f (1/2)/(2*n+2).factorial =
    (2:ℝ)^(2*n+2)/((2*n+1:ℝ)*(2*n+2)) := by
  rw [even,closed,Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n)]
  push_cast
  have p : (0:ℝ)<(2*n).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp
  ring

theorem zeroCorrection :
    ¬HasSum (fun k : ℕ => 1/(4*(k:ℝ)+1)-1/(4*(k:ℝ)+3)) (π/4-2/3) := by
  intro h
  have u (n : ℕ) : 0≤1/(4*(n:ℝ)+1)-1/(4*(n:ℝ)+3) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have v := h.summable.le_tsum 0 (fun n _ => u n)
  rw [h.tsum_eq] at v
  norm_num at v
  linarith [pi_lt_four]

#print axioms closed
#print axioms half
#print axioms odd
#print axioms even
#print axioms coefficient
#print axioms zeroCorrection
end
end EntropyOrder
end
