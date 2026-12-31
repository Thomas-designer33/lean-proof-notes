/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Polynomial barriers for A275580, with arbitrary initial height.
-/
module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace RootGrowth
open Filter Topology

structure Walk (a s : ℕ → ℕ) : Prop where
  start : s 0 = a 0
  step : ∀ n, a (n+1) = a n + (s n).sqrt
  accum : ∀ n, s (n+1) = s n + a (n+1)

variable {a s : ℕ → ℕ}

theorem total (w : Walk a s) (n : ℕ) :
    s n = ∑ i ∈ Finset.range (n+1), a i := by
  induction n with
  | zero => simp [w.start]
  | succ n ih => rw [w.accum, ih, Finset.sum_range_succ _ (n+1)]

def P (c t : ℝ) := (t^2+c)^2
def Q (c t : ℝ) := P c t - P c (t-1)

theorem delta (c t : ℝ) : Q c (t+1) - Q c t = 12*t^2 + 2 + 4*c := by
  unfold Q P
  ring

theorem floorLow (m : ℕ) (t : ℝ) (h : P 24 t ≤ 144*m) :
    Q 24 (t+1) ≤ Q 24 t + 144*(m.sqrt : ℝ) := by
  have u : (m : ℝ) < ((m.sqrt : ℝ) + 1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' m
  have b : t^2+24 < 12*((m.sqrt : ℝ)+1) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    unfold P at h
    nlinarith only [u,h]
  linarith only [delta 24 t,b]

theorem floorHigh (m : ℕ) (t : ℝ) (h : 144*(m : ℝ) ≤ P 0 t) :
    Q 0 t + 144*(m.sqrt : ℝ) ≤ Q 0 (t+1) := by
  have u : (m.sqrt : ℝ)^2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
  have b : 12*(m.sqrt : ℝ) ≤ t^2 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity)
    unfold P at h
    nlinarith only [u,h]
  linarith only [delta 0 t,b]

theorem lower (w : Walk a s) (pos : 1 ≤ a 0) (n : ℕ) (hn : 3 ≤ n) :
    P 24 ((n : ℝ)-3) ≤ 144*s n ∧ Q 24 ((n : ℝ)-3) ≤ 144*a n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : 4 ≤ s 3 := by
      rw [w.accum 2, w.accum 1, w.accum 0, w.step 2, w.step 1, w.step 0, w.start]
      omega
    have hr : (4 : ℝ) ≤ s 3 := by exact_mod_cast h
    norm_num [Q,P]
    constructor
    · linarith
    · linarith [Nat.cast_nonneg (α := ℝ) (a 3)]
  | succ n _ ih =>
    rw [Nat.cast_succ, show (n : ℝ)+1-3 = n-3+1 by ring]
    have u := floorLow (s n) _ ih.1
    have v : Q 24 ((n : ℝ)-3+1) ≤ 144*a (n+1) := by
      rw [w.step, Nat.cast_add]
      linarith only [u,ih.2]
    refine ⟨?_,v⟩
    rw [w.accum, Nat.cast_add]
    unfold Q at v
    rw [add_sub_cancel_right] at v
    linarith only [v,ih.1]

theorem upper (w : Walk a s) (pos : 1 ≤ a 0) (n : ℕ) :
    144*(s n : ℝ) ≤ P 0 (n+144*(a 0 : ℝ)) ∧ 144*(a n : ℝ) ≤ Q 0 (n+144*(a 0 : ℝ)) := by
  induction n with
  | zero =>
    rw [w.start, Nat.cast_zero, zero_add]
    have b : (1 : ℝ) ≤ a 0 := by exact_mod_cast pos
    generalize hx : 144*(a 0 : ℝ) = t
    have ht : 2 ≤ t := by linarith
    unfold Q P
    have h2 : t ≤ t^2 := by nlinarith
    constructor
    · nlinarith only [h2,ht,mul_nonneg (show 0 ≤ t^2-1 by linarith) (sq_nonneg t)]
    · nlinarith only [mul_nonneg (show 0 ≤ t-2 by linarith) (sq_nonneg t),sq_nonneg t,ht]
  | succ n ih =>
    rw [Nat.cast_succ,add_right_comm]
    have u := floorHigh (s n) _ ih.1
    have v : 144*(a (n+1) : ℝ) ≤ Q 0 (n+144*(a 0 : ℝ)+1) := by
      rw [w.step,Nat.cast_add]
      linarith only [u,ih.2]
    refine ⟨?_,v⟩
    rw [w.accum,Nat.cast_add]
    unfold Q at v
    rw [add_sub_cancel_right] at v
    linarith only [v,ih.1]

theorem bounds (w : Walk a s) (pos : 1 ≤ a 0) (n : ℕ) (hn : 4 ≤ n) :
    ((n : ℝ)-4)^3 ≤ 36*a n ∧ 36*(a n : ℝ) ≤ (n+144*(a 0 : ℝ))^3 ∧
    ((n : ℝ)-4)^4 ≤ 144*s n ∧ 144*(s n : ℝ) ≤ (n+144*(a 0 : ℝ))^4 := by
  obtain ⟨l,r⟩ := lower w pos n (by omega)
  obtain ⟨u,v⟩ := upper w pos n
  have b : (4 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Q at r v
  unfold P at l r u v
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [r,b,sq_nonneg ((n : ℝ)-3)]
  · nlinarith only [v,sq_nonneg (3*((n : ℝ)+144*a 0)-1)]
  · have e : ((n : ℝ)-4)^2 ≤ ((n : ℝ)-3)^2+24 := by nlinarith
    have f := pow_le_pow_left₀ (sq_nonneg _) e 2
    linarith only [f,l]
  · linarith only [u]

theorem sandwich (f : ℕ → ℝ) (d : ℕ) (c : ℝ)
    (h : ∀ n : ℕ, 4 ≤ n → ((n : ℝ)-4)^d ≤ f n ∧ f n ≤ ((n : ℝ)+c)^d) :
    Tendsto (fun n : ℕ => f n / (n : ℝ)^d) atTop (𝓝 1) := by
  have shift (k : ℝ) :
      Tendsto (fun n : ℕ => ((n : ℝ)+k)^d/(n : ℝ)^d) atTop (𝓝 1) := by
    have m := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat k)).pow d
    simp only [add_zero, one_pow] at m
    apply m.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have nz : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    simp only [← div_pow,add_div,div_self nz]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (shift (-4)) (shift c)
  · filter_upwards [eventually_ge_atTop 4] with n hn
    exact div_le_div_of_nonneg_right (by simpa [sub_eq_add_neg] using (h n hn).1) (by positivity)
  · filter_upwards [eventually_ge_atTop 4] with n hn
    exact div_le_div_of_nonneg_right (h n hn).2 (by positivity)

theorem asymptotics (w : Walk a s) (pos : 1 ≤ a 0) :
    Tendsto (fun n : ℕ => 36*(a n : ℝ)/(n : ℝ)^3) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => 144*(s n : ℝ)/(n : ℝ)^4) atTop (𝓝 1) := by
  refine ⟨sandwich (fun n => 36*a n) 3 (144*a 0) ?_,
    sandwich (fun n => 144*s n) 4 (144*a 0) ?_⟩
  · intro n hn
    obtain ⟨l,u,_⟩ := bounds w pos n hn
    exact ⟨l,u⟩
  · exact fun n hn => (bounds w pos n hn).2.2

theorem zeroStart (w : Walk a s) (z : a 0 = 0) (n : ℕ) : a n = 0 ∧ s n = 0 := by
  induction n with
  | zero => exact ⟨z,w.start.trans z⟩
  | succ n ih => simp [w.accum,w.step,ih.1,ih.2]

#print axioms total
#print axioms bounds
#print axioms asymptotics
#print axioms zeroStart

end RootGrowth
end
