/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Clark Kimberling's A298173 and A298741. An alternating prefix sum plus a
  multiple of the latest term. The deviation diverges but its relative size
  vanishes. No assumed density of the greedy complement is needed.
-/
module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Filter Topology Finset
namespace AlternatingMex

variable {a b : ℕ → ℕ} {m k : ℕ}

def before (a b : ℕ → ℕ) (n : ℕ) := (range n).image a ∪ (range n).image b

def alt (b : ℕ → ℕ) (n : ℕ) : ℤ := ∑ i ∈ range (n+1), (-1:ℤ)^i*b (n-i)

lemma cancel (n : ℕ) : alt b (n+1)+alt b n=b (n+1) := by
  unfold alt
  rw [sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub,pow_succ, mul_neg_one,neg_mul,sum_neg_distrib,
    pow_zero,one_mul,Nat.sub_zero]
  omega

structure Rule (a b : ℕ → ℕ) (m k : ℕ) : Prop where
  factor : 2≤m
  a0 : a 0=1
  b0 : b 0=2
  pos (n : ℕ) : 1≤b n
  newB (n : ℕ) : b (n+1) ∉ before a b (n+1)
  least (n x : ℕ) : 1≤x → x<b (n+1) → x ∈ before a b (n+1)
  eqn (n : ℕ) : (a (n+1):ℤ) = (m:ℤ)*a n+(k:ℤ)*b (n+1)+alt b (n+1)

def diff (a : ℕ → ℕ) (m n : ℕ) := a (n+1)-m*a n

variable (h : Rule a b m k)
include h

theorem step (n : ℕ) : b n<b (n+1) := by
  by_contra! t
  apply h.newB n
  rcases t.eq_or_lt with e|e
  · exact mem_union_right _ (mem_image.mpr ⟨n,by simp,e.symm⟩)
  obtain _|n := n
  · rw [h.b0] at e
    have := h.pos (0+1)
    exact mem_union_left _ (mem_image.mpr ⟨0,by simp,by rw [h.a0];omega⟩)
  have u := h.least n _ (h.pos _) e
  apply (show before a b (n+1) ⊆ before a b (n+1+1) from ?_) u
  exact union_subset_union (image_subset_image (range_mono (by omega)))
    (image_subset_image (range_mono (by omega)))

theorem rankBound (n : ℕ) : b (n+1)≤2*n+3 := by
  have t : Ico 1 (b (n+1)) ⊆ before a b (n+1) := by
    intro x hx
    exact h.least n x (mem_Ico.mp hx).1 (mem_Ico.mp hx).2
  have v := (card_le_card t).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add card_image_le card_image_le
  rw [Nat.card_Ico,card_range] at v
  omega

lemma positive (n : ℕ) : 1≤alt b n ∧ alt b n≤b n := by
  induction n with
  | zero => simp [alt,h.b0]
  | succ n ih =>
    have := step h n
    have := cancel (b:=b) n
    omega

theorem linear (n : ℕ) : (n:ℤ)+1≤2*alt b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases t : n≤1
    · have := positive h n;omega
    obtain _|_|n := n
    · omega
    · omega
    have := ih n (by omega)
    have := cancel (b:=b) n
    have := cancel (b:=b) (n+1)
    have := step h (n+1)
    omega

theorem bounds (n : ℕ) :
    a (n+1)=m*a n+diff a m n ∧ n+2≤2*diff a m n ∧
    diff a m n≤(k+1)*(2*n+3) := by
  have v := h.eqn n
  rw [←Nat.cast_mul,←Nat.cast_mul] at v
  have := positive h (n+1)
  have := linear h (n+1)
  have u := Nat.mul_le_mul_left k (rankBound h n)
  have := rankBound h n
  unfold diff
  rw [add_mul,one_mul]
  omega

lemma growth (n : ℕ) : n^2+2≤2*a n := by
  induction n with
  | zero => simp [h.a0]
  | succ n ih =>
    rw [(bounds h n).1]
    nlinarith [Nat.mul_le_mul_right (a n) h.factor,sq_nonneg ((n:ℤ)-1)]

theorem divergent : Tendsto (diff a m) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [eventually_ge_atTop (2*t)] with n hn
  have := bounds h n
  omega

theorem ratio : Tendsto (fun n => (a (n+1):ℝ)/a n) atTop (𝓝 (m:ℝ)) := by
  let K:=10*(k+1)
  have z : Tendsto (fun n : ℕ => (m:ℝ)+(K:ℝ)/n) atTop (𝓝 (m:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(m:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (K:ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z ?_ ?_
  · filter_upwards with n
    have g := growth h n
    have p : 0<(a n:ℝ) := by exact_mod_cast (show 0<a n by omega)
    rw [le_div_iff₀ p]
    exact_mod_cast (show m*a n≤a (n+1) by have := bounds h n;omega)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have g := growth h n
    have p : 0<(a n:ℝ) := by exact_mod_cast (show 0<a n by omega)
    have q : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have r : diff a m n*n≤K*a n := by
      have t : (2*n+3)*n≤10*a n := by nlinarith
      unfold K
      nlinarith [Nat.mul_le_mul_right n (bounds h n).2.2,Nat.mul_le_mul_left (k+1) t]
    rw [(bounds h n).1,Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_right₀ _ p.ne',
      add_le_add_iff_left,div_le_div_iff₀ p q]
    exact_mod_cast r

#print axioms cancel
#print axioms rankBound
#print axioms linear
#print axioms bounds
#print axioms divergent
#print axioms ratio
end AlternatingMex
end
