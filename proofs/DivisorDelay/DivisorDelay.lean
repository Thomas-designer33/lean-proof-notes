/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A320357. A delay equal to the number of divisors gives subexponential
  growth. We first prove the required zero-density estimate by centering
  a finite sum of divisibility indicators.
-/
module
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace DivisorDelay
open Finset Filter Real
open scoped Topology

def tau (n : ℕ) := n.divisors.card

theorem tau_pos (n : ℕ) (h : 0 < n) : 0 < tau n :=
  card_pos.mpr ⟨n,Nat.mem_divisors_self _ h.ne'⟩

def seq : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n+2 => seq (n+1) + seq (n+2-tau (n+2))
termination_by n => n
decreasing_by
  · omega
  · have := tau_pos (n+2) (by omega)
    omega

noncomputable def weight (s : Finset ℕ) : ℝ := ∑ p ∈ s, (1:ℝ)/p
noncomputable def hit (p i : ℕ) : ℝ := if p ∣ i+1 then 1 else 0
noncomputable def hits (s : Finset ℕ) (i : ℕ) := ∑ p ∈ s, hit p i

theorem choose_set (B : ℝ) : ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧ B < weight s := by
  have h : ∃ t : Finset Nat.Primes, B < ∑ p ∈ t, (1:ℝ)/(p:ℕ) := by
    by_contra! hb
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) hb)
  obtain ⟨t,ht⟩ := h
  refine ⟨t.image (fun p : Nat.Primes => (p:ℕ)),?_,?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property
  · rw [weight,sum_image (g := fun p : Nat.Primes => (p:ℕ)) (s := t) (fun _ _ _ _ h => Subtype.ext h)]
    exact ht

theorem hits_le (s : Finset ℕ) (i : ℕ) : hits s i ≤ (tau (i+1) : ℝ) := by
  unfold hits hit tau
  rw [sum_boole]
  exact_mod_cast card_le_card (show s.filter (fun p => p ∣ i+1) ⊆ (i+1).divisors from
    fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,by omega⟩)

theorem hit_sum (N p : ℕ) : ∑ i ∈ range N, hit p i = ((N / p : ℕ):ℝ) := by
  unfold hit
  rw [sum_boole,Nat.card_multiples]

theorem hit_bounds (N p : ℕ) (hp : 0 < p) :
    N * ((1:ℝ)/p) - 1 ≤ ∑ i ∈ range N, hit p i ∧
    ∑ i ∈ range N, hit p i ≤ N * ((1:ℝ)/p) := by
  rw [hit_sum,← mul_div_assoc,mul_one]
  have h : (0:ℝ) < p := by exact_mod_cast hp
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ h]
    exact_mod_cast (Nat.lt_mul_div_succ N hp).le.trans_eq (Nat.mul_comm _ _)
  · rw [le_div_iff₀ h]
    exact_mod_cast Nat.div_mul_le_self N p


theorem recur (n : ℕ) (hn : 2 ≤ n) : seq n = seq (n-1) + seq (n-tau n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [seq]
  rfl

theorem seq_pos (n : ℕ) : 0 < seq n := by
  induction n with
  | zero => rw [seq]; norm_num
  | succ n ih =>
    by_cases h : n = 0
    · subst n; rw [seq]; norm_num
    rw [recur _ (by omega),Nat.add_sub_cancel]
    omega

theorem tau_prime_power {p : ℕ} (hp : Nat.Prime p) (r : ℕ) : tau (p^r) = r+1 := by
  rw [tau,Nat.divisors_prime_pow hp,card_map,card_range]

noncomputable def ratio (n : ℕ) : ℝ := (seq n : ℝ) / seq (n-1)

/-- A prime and a prime square give incompatible equations for a ratio limit. -/
theorem no_ratio_limit (r : ℝ) : ¬ Tendsto ratio atTop (𝓝 r) := by
  intro hr
  have h₁ : Tendsto (fun n => ratio (n-1)) atTop (𝓝 r) :=
    hr.comp (tendsto_sub_atTop_nat 1)
  have h₂ : Tendsto (fun n => ratio (n-2)) atTop (𝓝 r) :=
    hr.comp (tendsto_sub_atTop_nat 2)
  have pos (n : ℕ) : (seq n:ℝ) ≠ 0 := by exact_mod_cast (seq_pos n).ne'
  have hp : r*r = r+1 := by
    apply tendsto_nhds_unique_of_frequently_eq (hr.mul h₁) (h₁.add_const 1)
    apply frequently_atTop.mpr
    intro N
    obtain ⟨p,hN,hp⟩ := Nat.exists_infinite_primes N
    refine ⟨p,hN,?_⟩
    have ht : tau p = 2 := by simpa using tau_prime_power hp 1
    unfold ratio
    rw [recur p hp.two_le,ht,Nat.cast_add,Nat.sub_sub]
    field_simp [pos]
  have hs : r*r*r = r*r+1 := by
    apply tendsto_nhds_unique_of_frequently_eq ((hr.mul h₁).mul h₂)
      ((h₁.mul h₂).add_const 1)
    apply frequently_atTop.mpr
    intro N
    obtain ⟨p,hN,hp⟩ := Nat.exists_infinite_primes N
    have h := hp.two_le
    refine ⟨p^2,by nlinarith,?_⟩
    unfold ratio
    rw [recur (p^2) (by nlinarith),tau_prime_power hp,Nat.cast_add]
    simp only [Nat.sub_sub,show 1+1 = (2:ℕ) from rfl,show 2+1 = (3:ℕ) from rfl]
    field_simp [pos]
  have he : r = 1 := by nlinarith [congrArg (fun x : ℝ => x*r) hp]
  rw [he] at hp
  norm_num at hp

/-- The total rounding loss in the first moment is at most the set size. -/
theorem first (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (N : ℕ) :
    N*weight s - s.card ≤ ∑ i ∈ range N, hits s i := by
  unfold hits weight
  rw [sum_comm,mul_sum]
  calc
    _ = ∑ p ∈ s, (N * ((1:ℝ)/p) - 1) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := sum_le_sum fun p hp => (hit_bounds N p (hs p hp).pos).1

theorem pair_bound (N p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    ∑ i ∈ range N, hit p i * hit q i ≤
    N*((1:ℝ)/p)*(1/q) + if q = p then N*((1:ℝ)/p) else 0 := by
  by_cases e : q = p
  · subst q
    have h : ∀ i, hit p i * hit p i = hit p i := by
      intro i
      unfold hit
      split <;> norm_num
    simp only [h,ite_true]
    exact le_add_of_nonneg_of_le (by positivity) (hit_bounds N p hp.pos).2
  have h : ∀ i, hit p i * hit q i = hit (p*q) i := by
    intro i
    have he : p*q ∣ i+1 ↔ p ∣ i+1 ∧ q ∣ i+1 :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
       fun h => ((Nat.coprime_primes hp hq).mpr (Ne.symm e)).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [hit,he,ite_mul,one_mul,zero_mul,ite_and]
  simp only [h,ite_eq_right e,add_zero]
  apply (hit_bounds N (p*q) (Nat.mul_pos hp.pos hq.pos)).2.trans_eq
  rw [Nat.cast_mul,one_div,mul_inv,← mul_assoc,one_div,one_div]

theorem second (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (N : ℕ) :
    ∑ i ∈ range N, (hits s i)^2 ≤ N*weight s * weight s + N*weight s := by
  simp only [hits,pow_two,sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ s, (N*((1:ℝ)/p) * weight s + N*((1:ℝ)/p)) := by
      apply sum_le_sum
      intro p hp
      rw [sum_comm]
      apply (sum_le_sum fun q hq => pair_bound N p q (hs p hp) (hs q hq)).trans_eq
      rw [sum_add_distrib,← mul_sum,sum_ite_eq' s p,ite_eq_left hp]
      rfl
    _ = _ := by rw [sum_add_distrib,← sum_mul,← mul_sum,weight]

theorem variance (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (N : ℕ) :
    ∑ i ∈ range N, (weight s - hits s i)^2 ≤
      (N + 2*(s.card:ℝ)) * weight s := by
  have hw : 0 ≤ weight s := by unfold weight; positivity
  have hf := mul_le_mul_of_nonneg_left (first s hs N) hw
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_range,
    nsmul_eq_mul,← mul_sum]
  linarith only [hf,second s hs N]

def rare (K N : ℕ) := ((range N).filter fun i => tau (i+1) ≤ K).card

/-- For every fixed threshold the proportion of small delays tends to zero. -/
theorem small_delays (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (rare K N : ℝ) ≤ δ*N := by
  obtain ⟨s,hs,h⟩ := choose_set (max (2*(K:ℝ)) (8/δ))
  obtain ⟨hk,h8⟩ := max_lt_iff.mp h
  have hw : 0 < weight s := lt_of_le_of_lt (by positivity) hk
  filter_upwards [eventually_ge_atTop (2*s.card)] with N hN
  have hn : 2*(s.card:ℝ) ≤ N := by exact_mod_cast hN
  have hv := variance s hs N
  have hb : (rare K N:ℝ) * (weight s)^2 ≤ 8*N*weight s := by
    calc
      _ = ∑ i ∈ (range N).filter (fun i => tau (i+1) ≤ K), (weight s)^2 := by
        rw [sum_const,nsmul_eq_mul,rare]
      _ ≤ ∑ i ∈ (range N).filter (fun i => tau (i+1) ≤ K),
          4*(weight s-hits s i)^2 := by
        apply sum_le_sum
        intro i hi
        have hki : (tau (i+1) : ℝ) ≤ K := by exact_mod_cast (mem_filter.mp hi).2
        have hle : weight s ≤ 2*(weight s - hits s i) := by linarith [hits_le s i]
        nlinarith
      _ ≤ ∑ i ∈ range N, 4*(weight s-hits s i)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ ≤ _ := by rw [← mul_sum]; nlinarith only [hv,mul_le_mul_of_nonneg_right hn hw.le]
  have h8' := (div_lt_iff₀ hδ).mp h8
  apply le_of_mul_le_mul_right _ hw
  have hh : (rare K N:ℝ)*weight s ≤ 8*N := by
    apply le_of_mul_le_mul_right _ hw
    rw [mul_assoc,← pow_two]
    exact hb
  exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_right h8'.le (show (0:ℝ) ≤ N by positivity)])

theorem rare_mono (K : ℕ) : Monotone (rare K) := by
  intro a b h
  exact card_le_card (filter_subset_filter _ (range_mono h))

theorem rare_step (K n : ℕ) (h : tau (n+1) ≤ K) :
    rare K (n+1) = rare K n + 1 := by
  unfold rare
  rw [range_add_one,filter_insert,ite_eq_left h,card_insert_of_notMem]
  exact fun hn => notMem_range_self (mem_filter.mp hn).1

/-- A short delay costs an extra unit in the exponent. At all other steps
the delayed term costs at most ε times the previous majorant. -/
theorem majorant {ε : ℝ} (he : 0 < ε) (K : ℕ) (hk : exp (-(ε*K)) ≤ ε) (n : ℕ) :
    (seq n:ℝ) ≤ exp (ε*n + rare K n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 2
    · have hb : seq n = 1 := by
        match n with
        | 0 => rw [seq]
        | 1 => rw [seq]
        | k+2 => omega
      rw [hb,Nat.cast_one]
      exact one_le_exp_iff.mpr (by positivity)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let t := tau (m+1)
    have ht : 0 < t := tau_pos _ (by omega)
    have ht' : t ≤ m+1 := Nat.card_divisors_le_self _
    let B := ε*m + rare K m
    have hb : (seq m:ℝ) ≤ exp B := ih m (by omega)
    have hu : (seq (m+1-t):ℝ) ≤ exp (ε*(m+1-t : ℕ) + rare K m) := by
      apply (ih (m+1-t) (by omega)).trans
      apply exp_le_exp.mpr
      exact add_le_add_right (by exact_mod_cast rare_mono K (show m+1-t ≤ m by omega)) _
    rw [recur _ (by omega),Nat.succ_sub_one,Nat.cast_add]
    by_cases h : t ≤ K
    · have hd : (seq (m+1-t):ℝ) ≤ exp B := by
        apply hu.trans
        apply exp_le_exp.mpr
        exact add_le_add_left (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (show m+1-t ≤ m by omega)) he.le) _
      calc
        _ ≤ exp B * (1+1) := by change (seq m:ℝ) + seq (m+1-t) ≤ _; linarith
        _ ≤ exp B * exp 1 := mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos B).le
        _ ≤ _ := by
          rw [← exp_add,exp_le_exp,rare_step K m h,Nat.cast_succ,Nat.cast_succ]
          dsimp [B]
          linarith
    · have hd : (seq (m+1-t):ℝ) ≤ exp B * ε := by
        apply hu.trans
        apply le_trans _ (mul_le_mul_of_nonneg_left hk (exp_pos B).le)
        rw [← exp_add,exp_le_exp]
        dsimp [B]
        have htk : ((K:ℝ)+1) ≤ t := by exact_mod_cast (show K+1 ≤ t by omega)
        rw [Nat.cast_sub ht',Nat.cast_succ]
        nlinarith
      calc
        _ ≤ exp B * (ε+1) := by change (seq m:ℝ) + seq (m+1-t) ≤ _; linarith
        _ ≤ exp B * exp ε := mul_le_mul_of_nonneg_left (add_one_le_exp ε) (exp_pos B).le
        _ ≤ _ := by
          rw [← exp_add,exp_le_exp,Nat.cast_succ]
          have hm : (rare K m:ℝ) ≤ rare K (m+1) := by
            exact_mod_cast rare_mono K (Nat.le_succ m)
          dsimp [B]
          linarith

theorem eventually_below {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (seq n:ℝ) ≤ exp (c*n) := by
  have he := half_pos hc
  have he' : Tendsto (fun n : ℕ => exp (-(c/2*n))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop he)
  obtain ⟨K,hK⟩ := (he'.eventually (gt_mem_nhds he)).exists
  filter_upwards [small_delays K he] with n hn
  apply (majorant he K hK.le n).trans
  exact exp_le_exp.mpr (by linarith)

theorem subexponential {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (seq n:ℝ) / exp (c*n)) atTop (𝓝 0) := by
  have he := half_pos hc
  have he' : Tendsto (fun n : ℕ => exp (-(c/2*n))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop he)
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ he'
  filter_upwards [eventually_below he] with n hn
  rw [div_le_iff₀ (exp_pos _),← exp_add,show -(c/2*(n:ℝ)) + c*n = c/2*n by ring]
  exact hn

/-- The reported exponential fit actually overestimates by an unbounded factor. -/
theorem A320357 : Tendsto (fun n : ℕ => (seq n:ℝ) /
    (3.179662855437 * exp (0.3175*n))) atTop (𝓝 0) := by
  have h := (subexponential (c := 0.3175) (by norm_num)).div_const 3.179662855437
  rw [zero_div] at h
  apply h.congr
  intro n
  ring

theorem log_rate : Tendsto (fun n : ℕ => log (seq n) / (n:ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards with n
    have hs : (1:ℝ) ≤ seq n := by exact_mod_cast seq_pos n
    exact hb.trans_le (div_nonneg (log_nonneg hs) (by positivity))
  · intro b hb
    filter_upwards [eventually_below (half_pos hb),eventually_ge_atTop 1] with n hn h
    have hp : (0:ℝ) < n := by exact_mod_cast h
    have hq : (0:ℝ) < seq n := by exact_mod_cast seq_pos n
    apply (div_lt_iff₀ hp).mpr
    apply lt_of_le_of_lt ((log_le_iff_le_exp hq).mpr hn)
    exact mul_lt_mul_of_pos_right (half_lt_self hb) hp

theorem not_fit : ¬ Tendsto (fun n : ℕ => (seq n:ℝ) /
    (3.179662855437 * exp (0.3175*n))) atTop (𝓝 1) := by
  intro h
  exact zero_ne_one (tendsto_nhds_unique A320357 h)

#print axioms log_rate
#print axioms not_fit
#print axioms no_ratio_limit
#print axioms variance
#print axioms small_delays
#print axioms majorant
#print axioms subexponential
#print axioms A320357

end DivisorDelay
end
