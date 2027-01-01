/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The greedy rearrangement of the alternating harmonic series to 2.
  A350133: two possible jumps, and the limiting frequency of each.
  Pair the denominators at opposite ends of each proposed block.
-/
module
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace HarmonicRuns

open Finset Filter Topology
noncomputable section

/-- Total of the first m positive terms. -/
def P (m : ℕ) : ℝ := ∑ i ∈ range m, 1/(2*(i:ℝ)+1)

/-- Absolute total of the first n negative terms. -/
def Q (n : ℕ) : ℝ := ∑ i ∈ range n, 1/(2*((i:ℝ)+1))

theorem Pstep (m : ℕ) : P (m+1) = P m + 1/(2*(m:ℝ)+1) :=
  sum_range_succ _ _

theorem Qstep (n : ℕ) : Q (n+1) = Q n + 1/(2*((n:ℝ)+1)) :=
  sum_range_succ _ _

theorem Pmono : StrictMono P := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [Pstep]
  exact lt_add_of_pos_right _ (by positivity)

/-- After n negative terms, m is the first positive count to pass 2. -/
def Cross (n m : ℕ) :=
  0 < m ∧ P (m-1) < 2 + Q n ∧ 2 + Q n < P m

theorem cross_unique {n m l : ℕ} (hm : Cross n m) (hl : Cross n l) : m = l := by
  have h : l-1 < m := Pmono.lt_iff_lt.mp (hl.2.1.trans hm.2.2)
  have h' : m-1 < l := Pmono.lt_iff_lt.mp (hm.2.1.trans hl.2.2)
  omega

def D (s i : ℕ) : ℝ := 2*((s:ℝ)+i)+1

theorem paired (s r : ℕ) :
    2*(P (s+r)-P s) =
      ∑ i ∈ range r, (1/D s i + 1/D s (r-1-i)) := by
  have h : P (s+r)-P s = ∑ i ∈ range r, 1/D s i := by
    rw [P,sum_range_add,P,add_sub_cancel_left]
    simp [D]
  rw [h,sum_add_distrib,← sum_range_reflect (fun i => 1/D s i) r,two_mul]

private theorem short_pair (x y v : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hv : 48 ≤ v) (hm : 2*v+6 ≤ x+y)
    (ha : x-y ≤ 24) (hb : y-x ≤ 24) :
    1/x+1/y ≤ 2/v := by
  have hv' : 0 < v := by linarith
  have h : 0 ≤ (x+y)*(x+y-2*v-6) := mul_nonneg (by positivity) (by linarith)
  have k : 0 ≤ (24-(x-y))*(24+(x-y)) := mul_nonneg (by linarith) (by linarith)
  field_simp
  nlinarith

private theorem long_pair (x y v : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hv : 0 < v) (hm : x+y ≤ 2*v) : 2/v ≤ 1/x+1/y := by
  have h : 0 ≤ (x+y)*(2*v-x-y) := mul_nonneg (by positivity) (by linarith)
  field_simp
  nlinarith [sq_nonneg (x-y)]


/-- Thirteen terms, starting with the last term of the current run. -/
theorem short (n s : ℕ) (hn : 2 ≤ n) (hs : 13*n+8 ≤ s) :
    P (s+13)-P s ≤ 1/(2*((n:ℝ)+1)) := by
  let v := 26*((n:ℝ)+1)
  have hv : 48 ≤ v := by unfold v; linarith [show 2 ≤ (n:ℝ) by exact_mod_cast hn]
  have hu : 2*(P (s+13)-P s) ≤ ∑ _i ∈ range 13, 2/v := by
    rw [paired]
    apply sum_le_sum
    intro i hi
    have h : i ≤ 12 := by have := mem_range.mp hi; omega
    have hr : (i:ℝ) ≤ 12 := by exact_mod_cast h
    have ht : 13*(n:ℝ)+8 ≤ s := by exact_mod_cast hs
    have he : D s (13-1-i) = 2*((s:ℝ)+(12-i))+1 := by
      change D s (12-i) = _
      rw [D,Nat.cast_sub h]
      norm_num
    apply short_pair _ _ _ (by unfold D; positivity) (by unfold D; positivity) hv
    all_goals rw [he,D]; unfold v at *; linarith [show 0 ≤ (i:ℝ) by positivity]
  simp only [sum_const,card_range,nsmul_eq_mul] at hu
  have he : (↑(13:ℕ):ℝ)*(2/v) = 2*(1/(2*((n:ℝ)+1))) := by
    unfold v
    push_cast
    field_simp
    norm_num
  rw [he] at hu
  linarith

/-- Fourteen new terms always suffice. -/
theorem long (n m : ℕ) (hm : m ≤ 14*n+7) :
    1/(2*((n:ℝ)+1)) ≤ P (m+14)-P m := by
  let v := 28*((n:ℝ)+1)
  have ht : (m:ℝ) ≤ 14*(n:ℝ)+7 := by exact_mod_cast hm
  have hu : (∑ _i ∈ range 14, 2/v) ≤ 2*(P (m+14)-P m) := by
    rw [paired]
    apply sum_le_sum
    intro i hi
    have h : i ≤ 13 := by have := mem_range.mp hi; omega
    apply long_pair _ _ _ (by unfold D; positivity) (by unfold D; positivity)
      (by unfold v; positivity)
    change D m i + D m (13-i) ≤ _
    rw [D,D,Nat.cast_sub h]
    unfold v
    push_cast
    linarith
  simp only [sum_const,card_range,nsmul_eq_mul] at hu
  have he : (↑(14:ℕ):ℝ)*(2/v) = 2*(1/(2*((n:ℝ)+1))) := by
    unfold v
    push_cast
    field_simp
    norm_num
  rw [he] at hu
  linarith

/-- Fractions with odd denominator form an additive subgroup. -/
def OddDen (x : ℝ) := ∃ (d z : ℤ), Odd d ∧ x*d=z

theorem integer (z : ℤ) : OddDen z :=
  ⟨1,z,by exact ⟨0,rfl⟩,by simp⟩

theorem OddDen.add {x y : ℝ} (hx : OddDen x) (hy : OddDen y) : OddDen (x+y) := by
  obtain ⟨a,c,ha,he⟩ := hx
  obtain ⟨b,d,hb,hf⟩ := hy
  refine ⟨a*b,c*b+d*a,ha.mul hb,?_⟩
  push_cast
  linear_combination (b:ℝ)*he + (a:ℝ)*hf

theorem OddDen.sub {x y : ℝ} (hx : OddDen x) (hy : OddDen y) : OddDen (x-y) := by
  obtain ⟨d,z,h,hz⟩ := hy
  rw [sub_eq_add_neg]
  exact hx.add ⟨d,-z,h,by push_cast; rw [neg_mul,hz]⟩

theorem oddP (m : ℕ) : OddDen (P m) := by
  induction m with
  | zero => simpa [P] using integer 0
  | succ m ih =>
    rw [Pstep]
    refine ih.add ⟨2*(m:ℤ)+1,1,⟨m,rfl⟩,?_⟩
    push_cast
    field_simp

theorem doubleQ (m : ℕ) : 2*Q (2*m) = P m + Q m := by
  induction m with
  | zero => simp [P,Q]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega,Qstep,Qstep,Pstep,Qstep m]
    push_cast
    calc
      _ = 2*Q (2*m) + 1/(2*(m:ℝ)+1) + 1/(2*((m:ℝ)+1)) := by field_simp; ring
      _ = _ := by rw [ih]; ring

theorem halfQ (n : ℕ) : 2*Q n = P ((n+1)/2) + Q (n/2) := by
  have hn : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases hn with h | h
  · conv_lhs => rw [h,doubleQ]
    rw [show (n+1)/2=n/2 by omega]
  · conv_lhs => rw [h,Qstep,mul_add,doubleQ]
    rw [show (n+1)/2=n/2+1 by omega,Pstep]
    push_cast
    field_simp
    ring

theorem notOddQ (n : ℕ) (hn : 0 < n) : ¬ OddDen (Q n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h
    by_cases ht : n = 1
    · subst n
      obtain ⟨d,z,⟨p,hp⟩,hz⟩ := h
      norm_num [Q] at hz
      have he : d=2*z := by
        have h' : (d:ℝ)=2*(z:ℝ) := by linarith
        exact_mod_cast h'
      omega
    · apply ih (n/2) (by omega) (by omega)
      have hh := h.add h
      rw [← two_mul,halfQ] at hh
      simpa using hh.sub (oddP ((n+1)/2))

theorem no_tie (n m : ℕ) (hn : 0 < n) : P m ≠ 2+Q n := by
  intro h
  apply notOddQ n hn
  have hd := (oddP m).sub (integer 2)
  simpa [h] using hd

/-- The three initial crossings, by rational arithmetic at their two endpoints. -/
theorem start₀ : Cross 0 8 := by
  norm_num [Cross,P,Q,sum_range_succ]

theorem start₁ : Cross 1 21 := by
  norm_num [Cross,P,Q,sum_range_succ]

theorem start₂ : Cross 2 35 := by
  norm_num [Cross,P,Q,sum_range_succ]

/-- The two possible successors preserve the same pair of linear bounds. -/
theorem advance {n m : ℕ} (hn : 2 ≤ n) (h : Cross n m)
    (hl : 13*n+9 ≤ m) (hu : m ≤ 14*n+7) :
    ∃ j, Cross (n+1) j ∧ (j=m+13 ∨ j=m+14) := by
  have hs := short n (m-1) hn (by omega)
  rw [show m-1+13 = m+12 by omega] at hs
  have ht := long n m hu
  have hp : P (m+12) < 2 + Q (n+1) := by rw [Qstep]; linarith [h.2.1]
  have hq : 2 + Q (n+1) < P (m+14) := by rw [Qstep]; linarith [h.2.2]
  rcases lt_or_gt_of_ne (no_tie (n+1) (m+13) (by omega)) with h'|h'
  · exact ⟨m+14,⟨by omega,h',hq⟩,Or.inr rfl⟩
  · exact ⟨m+13,⟨by omega,hp,h'⟩,Or.inl rfl⟩

theorem envelope (n : ℕ) (hn : 2 ≤ n) :
    ∃ m, Cross n m ∧ 13*n+9 ≤ m ∧ m ≤ 14*n+7 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨35,start₂,by omega,by omega⟩
  | succ n hn ih =>
    obtain ⟨m,h,hl,hu⟩ := ih
    obtain ⟨j,hj,hj'⟩ := advance hn h hl hu
    exact ⟨j,hj,by omega,by omega⟩

theorem crossing (n : ℕ) : ∃ m, Cross n m := by
  rcases n with _|(_|n)
  · exact ⟨8,start₀⟩
  · exact ⟨21,start₁⟩
  · obtain ⟨m,h,_⟩ := envelope (n+2) (by omega)
    exact ⟨m,h⟩

def count (n : ℕ) := (crossing n).choose
def lastDen (n : ℕ) := 2*count n-1

theorem at_count (n : ℕ) : Cross n (count n) := (crossing n).choose_spec

theorem steps (n : ℕ) :
    count (n+1) = count n + 13 ∨ count (n+1) = count n + 14 := by
  have c₁ := cross_unique (at_count 1) start₁
  rcases n with _|(_|n)
  · left
    exact c₁.trans (by rw [cross_unique (at_count 0) start₀])
  · right
    exact (cross_unique (at_count 2) start₂).trans (by rw [c₁])
  · obtain ⟨m,h,hl,hu⟩ := envelope (n+2) (by omega)
    obtain ⟨j,hj,hj'⟩ := advance (by omega) h hl hu
    rw [cross_unique (at_count _) hj,cross_unique (at_count _) h]
    exact hj'

theorem A350133 (n : ℕ) :
    lastDen (n+1) = lastDen n + 26 ∨ lastDen (n+1) = lastDen n + 28 := by
  have h := steps n
  have := (at_count n).1
  unfold lastDen
  omega

/-- Once above 2, exactly one negative term returns the partial sum below 2. -/
theorem one_negative (n : ℕ) :
    2 < P (count n) - Q n ∧ P (count n) - Q (n+1) < 2 := by
  have h := steps n
  have h' := Pmono.monotone (show count n ≤ count (n+1)-1 by omega)
  constructor <;> linarith [(at_count n).2.2,(at_count (n+1)).2.1]

/-- Every intermediate sum in run n+2 lies in the same shrinking window. -/
theorem window (n m : ℕ) (hl : count n ≤ m) (hu : m ≤ count (n+1)) :
    |P m-Q (n+1)-2| < 1/(2*((n:ℝ)+1)) := by
  have ha := (one_negative n).1
  have hb := (one_negative (n+1)).2
  have hv : 1/(2*((↑(n+1:ℕ):ℝ)+1)) ≤ 1/(2*((n:ℝ)+1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  rw [Qstep (n+1),Qstep] at hb
  rw [Qstep]
  exact abs_lt.mpr ⟨by linarith [Pmono.monotone hl],by linarith [Pmono.monotone hu]⟩

theorem grows : Tendsto count atTop atTop := by
  exact (show StrictMono count from strictMono_nat_of_lt_succ
    (fun n => by have := steps n; omega)).tendsto_atTop

theorem crest : Tendsto (fun n => P (count n) - Q n) atTop (𝓝 2) := by
  have hz := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have ht : Tendsto (fun n : ℕ => (2:ℝ) + 1/n) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x:=(2:ℝ))).add hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall (fun n => (one_negative n).1.le)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := (one_negative n).2
    rw [Qstep] at h
    have hv : 1/(2*((n:ℝ)+1)) ≤ 1/(n:ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [show 0 < (n:ℝ) by positivity])
    linarith

theorem harmonic_eq (n : ℕ) : (harmonic n : ℝ) = 2*Q n := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,ih,Qstep]
    push_cast
    field_simp

def error (n : ℕ) := 2*Q n - Real.log n

theorem error_limit : Tendsto error atTop (𝓝 Real.eulerMascheroniConstant) := by
  unfold error
  simpa only [harmonic_eq] using Real.tendsto_harmonic_sub_log

theorem identity (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Real.log (4*(m:ℝ)/n) = 2*(P m-Q n) - 2*error (2*m) + error m + error n := by
  have h₁ : (n:ℝ) ≠ 0 := by positivity
  have h₂ : (m:ℝ) ≠ 0 := by positivity
  unfold error
  rw [Real.log_div (by positivity) h₁,Real.log_mul (by norm_num) h₂,
    show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num),doubleQ]
  push_cast
  rw [Real.log_mul (by norm_num) h₂]
  ring


theorem growth : Tendsto (fun n => (count n : ℝ)/n) atTop (𝓝 (Real.exp 4/4)) := by
  have ht : Tendsto (fun n => 2 * count n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) grows
  have he := error_limit.comp ht
  have hf := error_limit.comp grows
  have hh : Tendsto (fun n => Real.log (4*(count n:ℝ)/(n:ℝ))) atTop (𝓝 4) := by
    have h := (((crest.const_mul 2).sub (he.const_mul 2)).add hf).add error_limit
    rw [show 2*(2:ℝ)-2*Real.eulerMascheroniConstant+Real.eulerMascheroniConstant+
      Real.eulerMascheroniConstant=4 by ring] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (identity _ _ hn (at_count n).1).symm
  have h := (Real.continuous_exp.continuousAt.tendsto.comp hh).div_const 4
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hm := (at_count n).1
  simp only [Function.comp_apply,Real.exp_log (show 0 < 4*(count n:ℝ)/(n:ℝ) by positivity)]
  ring

/-- Count the long jumps among the first n transitions. -/
def longCount (n : ℕ) :=
  ∑ i ∈ range n, if lastDen (i+1) = lastDen i+28 then (1 : ℕ) else 0

theorem tally (n : ℕ) : count n = 8 + 13*n + longCount n := by
  induction n with
  | zero => simpa [longCount] using cross_unique (at_count 0) start₀
  | succ n ih =>
    have hh := steps n
    have hp := (at_count n).1
    rw [longCount,sum_range_succ]
    rw [← longCount]
    unfold lastDen
    split <;> omega

/-- The limiting proportion of increments equal to 28. -/
theorem long_frequency :
    Tendsto (fun n => (longCount n : ℝ)/n) atTop (𝓝 (Real.exp 4/4-13)) := by
  have h := (growth.sub (tendsto_const_div_atTop_nhds_zero_nat (8:ℝ))).sub_const 13
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [tally]
  push_cast
  field_simp
  ring

/-- The limiting proportion of increments equal to 26. -/
theorem short_frequency :
    Tendsto (fun n => ((n-longCount n:ℕ) : ℝ)/n) atTop (𝓝 (14-Real.exp 4/4)) := by
  have h := long_frequency.const_sub 1
  rw [show 1-(Real.exp 4/4-13)=14-Real.exp 4/4 by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hm : longCount n ≤ n := by
    unfold longCount
    calc
      _ ≤ ∑ _i ∈ range n, (1:ℕ) := sum_le_sum (by intros; split <;> omega)
      _ = n := by simp
  rw [Nat.cast_sub hm,sub_div,div_self (by positivity)]

/-- Choosing any partial sum in each successive run gives the same limit. -/
theorem convergence (pick : ℕ → ℕ)
    (hp : ∀ n, count n ≤ pick n ∧ pick n ≤ count (n+1)) :
    Tendsto (fun n => P (pick n) - Q (n+1)) atTop (𝓝 2) := by
  have hz := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,hz.eventually (gt_mem_nhds hε)] with n hn hn'
  rw [Real.dist_eq]
  have hv : 1/(2*((n:ℝ)+1)) ≤ 1/(n:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [show 0 < (n:ℝ) by positivity])
  exact lt_trans (window n _ (hp n).1 (hp n).2) (lt_of_le_of_lt hv hn')

/-- Entry n+1 of the one-based sequence is lastDen n. -/
theorem first : lastDen 0 = 15 ∧ lastDen 1 = 41 ∧ lastDen 2 = 69 := by
  unfold lastDen
  rw [cross_unique (at_count 0) start₀,cross_unique (at_count 1) start₁,
    cross_unique (at_count 2) start₂]
  exact ⟨rfl,rfl,rfl⟩

#print axioms paired
#print axioms no_tie
#print axioms advance
#print axioms crossing
#print axioms one_negative
#print axioms window
#print axioms A350133
#print axioms growth
#print axioms long_frequency
#print axioms short_frequency
#print axioms convergence
#print axioms first

end
end HarmonicRuns
end
