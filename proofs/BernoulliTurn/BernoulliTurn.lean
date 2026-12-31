/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A260535. Analytic bounds avoid evaluating the Bernoulli numbers
  of high index. The signed partial sum stays inside a moving interval.
-/
module
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace BernoulliTurn
open Real Nat Finset

def mag (k : ℕ) : ℝ := (-1:ℝ)^(k+1)*(bernoulli (2*k):ℝ)
def partialSum (k : ℕ) : ℝ := ∑ i ∈ range (k+1), (bernoulli (2*i):ℝ)
def turned (k : ℕ) := (-1:ℝ)^(k+1)*partialSum k
def a (k : ℕ) := ((2*k+1).factorial:ℝ)*partialSum k

theorem envelope (k : ℕ) (hk : 0<k) :
    2*((2*k).factorial:ℝ)/(2*π)^(2*k)≤mag k ∧
    mag k≤4*((2*k).factorial:ℝ)/(2*π)^(2*k) := by
  have p : 0<((2*k).factorial:ℝ) := by exact_mod_cast factorial_pos _
  have q : 0<(2*π)^(2*k) := by positivity
  have r : 0<2*((2*k).factorial:ℝ) := by positivity
  have e : (2:ℝ)^(2*k-1)=(2:ℝ)^(2*k)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ)≠0),← pow_succ,Nat.sub_add_cancel (by omega)]
  have z : HasSum (fun n : ℕ => 1/(n:ℝ)^(2*k))
      (mag k*(2*π)^(2*k)/(2*((2*k).factorial:ℝ))) := by
    convert hasSum_zeta_nat hk.ne' using 1
    rw [e,mag,mul_pow]
    ring
  have lo := z.summable.le_tsum 1 (fun _ _ => by positivity)
  rw [z.tsum_eq,Nat.cast_one,one_pow,div_one,le_div_iff₀ r,one_mul] at lo
  have cmp (n : ℕ) : 1/(n:ℝ)^(2*k)≤1/(n:ℝ)^2 := by
    by_cases u : n=0
    · simp [u,hk.ne']
    have t : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ t (by omega))
  have up := z.summable.tsum_le_tsum cmp hasSum_zeta_two.summable
  rw [z.tsum_eq,hasSum_zeta_two.tsum_eq] at up
  have top : π^2/6≤2 := by nlinarith [pi_lt_d2,pi_pos]
  have u := (div_le_iff₀ r).mp (up.trans top)
  exact ⟨(div_le_iff₀ q).mpr lo,(le_div_iff₀ q).mpr (by linarith only [u])⟩

theorem growing (k : ℕ) (h : 4≤k) : mag k<mag (k+1) := by
  have p : 0<((2*k).factorial:ℝ) := by exact_mod_cast factorial_pos _
  have q : 0<(2*π)^(2*k) := by positivity
  have v : (4:ℝ)≤k := by exact_mod_cast h
  have m : 2*(2*π)^2 < (2*(k:ℝ)+2)*(2*k+1) := by
    nlinarith [pi_pos,pi_lt_d2,mul_le_mul_of_nonneg_left v (show 0≤(k:ℝ) by positivity)]
  refine lt_of_le_of_lt (envelope k (by omega)).2
    (lt_of_lt_of_le ?_ (envelope (k+1) (by omega)).1)
  rw [div_lt_div_iff₀ q (by positivity),show 2*(k+1)=2*k+1+1 by omega,
      factorial_succ (2*k+1),factorial_succ (2*k),pow_succ,pow_succ]
  push_cast
  linarith only [mul_lt_mul_of_pos_left m
    (show 0<2*((2*k).factorial:ℝ)*(2*π)^(2*k) by positivity)]

lemma small (k : ℕ) (h : 0<k) : mag k≤4*((2*k).factorial:ℝ)/6^(2*k) := by
  apply (envelope k h).2.trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_three]) _

lemma jump : mag 7 + 81/70<mag 8 := by
  have u : mag 7<5 := lt_of_le_of_lt (small 7 (by omega)) (by norm_num [factorial])
  have v : 13/2<mag 8 := by
    apply lt_of_lt_of_le _ (envelope 8 (by omega)).1
    apply lt_of_lt_of_le (b := 2*((2*8).factorial:ℝ)/(6.3:ℝ)^(2*8))
    · norm_num [Nat.factorial]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_d2]) _
  linarith

lemma initial : 0<partialSum 6 ∧ partialSum 6<81/70 := by
  have e : partialSum 6=81/70-mag 4+mag 5-mag 6 := by
    norm_num [partialSum,mag,sum_range_succ,bernoulli_zero,bernoulli_two,
      bernoulli_four,bernoulli_six]
  have y : mag 6<9/10 := by
    exact lt_of_le_of_lt (small 6 (by omega)) (by norm_num [factorial])
  have t : 0<mag 4 := lt_of_lt_of_le (by positivity) (envelope 4 (by omega)).1
  have r : mag 4<mag 5 := growing 4 (by omega)
  have s : mag 5<mag 6 := growing 5 (by omega)
  constructor <;> linarith

lemma transition (k : ℕ) : turned (k+1)=mag (k+1)-turned k := by
  unfold turned mag partialSum
  rw [sum_range_succ,pow_succ _ (k+1)]
  ring

theorem sandwich (k : ℕ) (h : 7≤k) : 0<turned k ∧ turned k<mag (k+1) := by
  induction k, h using Nat.le_induction with
  | base =>
    have z : turned 6= -partialSum 6 := by norm_num [turned]
    have e : turned 7=mag 7-turned 6 := transition 6
    have := initial
    have t : 0<mag 7 := lt_of_lt_of_le (by positivity) (envelope 7 (by omega)).1
    change 0<turned 7 ∧ turned 7<mag 8
    rw [e,z]
    constructor <;> linarith [jump]
  | succ k h ih =>
    rw [transition]
    have t := growing (k+1) (by omega)
    constructor <;> linarith

theorem sign (k : ℕ) (h : 6<k) : a k*(-1:ℝ)^k<0 := by
  have t := mul_pos (show 0<((2*k+1).factorial:ℝ) by exact_mod_cast factorial_pos _)
      (sandwich k h).1
  rw [turned,pow_succ] at t
  unfold a
  linarith only [t]

#print axioms envelope
#print axioms growing
#print axioms initial
#print axioms sandwich
#print axioms sign

theorem sharp : 0<a 6*(-1:ℝ)^6 := by
  have h : 0<((2*6+1).factorial:ℝ) := by exact_mod_cast factorial_pos _
  rw [a,show (-1:ℝ)^6=1 by norm_num,mul_one]
  exact mul_pos h initial.1

theorem between (k : ℕ) (h : 7≤k) :
    0<turned (k+1) ∧ turned (k+1)<mag (k+1) := by
  exact ⟨(sandwich (k+1) (by omega)).1,by rw [transition];linarith [(sandwich k h).1]⟩

#print axioms sharp
#print axioms between

end BernoulliTurn
end
