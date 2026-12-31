/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The fixed-index part of OEIS A224069, with the ordering restricted to
  positive real roots. Nonreal roots occur in every sufficiently large row.
-/
module
public import BalaRoots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace BalaLimits

open Polynomial BalaRoots Set Filter
open scoped Topology
noncomputable section

variable {n k : ℕ} {x y z : ℝ}

def denom : ℕ → ℝ
  | 0 => 1
  | n+1 => - ((n:ℝ)+1)*2^n*denom n

private theorem dne (n : ℕ) : denom n ≠ 0 := by
  induction n with
  | zero => simp [denom]
  | succ n ih => rw [denom]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity))
      (by positivity)) ih

def u (n : ℕ) : ℝ[X] := C (denom n)⁻¹ * row n

def f (n : ℕ) (x : ℝ) := (u n).eval x

private theorem row_zero : row 0 = 1 := by simpa using recurrence 0

@[simp] theorem f_zero (x : ℝ) : f 0 x = 1 := by simp [f,u,denom,row_zero]

private theorem at_one (n : ℕ) : (row (n+1)).eval 1 = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [recurrence,eval_sub,eval_pow,eval_X,one_pow,eval_finsetSum]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [w,row_zero]
    · intro i hi hne
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [eval_mul,ih j (by have := Finset.mem_range.mp hi; omega),mul_zero]

@[simp] theorem f_one (n : ℕ) : f (n+1) 1 = 0 := by simp [f,u,at_one]

private theorem degree_u (n : ℕ) : (u n).natDegree ≤ n :=
  (natDegree_C_mul_le _ _).trans_eq (degree_row n)

private theorem weights (hk : k ≤ n) :
    w (n+1) (k+1) * ((k:ℝ)+1) * 2^k = ((n:ℝ)+1) * 2^n * w n k := by
  have ht : (((n+1).choose (k+1) : ℕ) : ℝ)*((k:ℝ)+1) = n.choose k*((n:ℝ)+1) := by
    exact_mod_cast (Nat.choose_succ_right_eq (n+1) k).trans (Nat.choose_mul_succ_eq n k).symm
  have hpow : (2:ℝ)^((k+1)*(n-k)) * 2^k = 2^n * 2^(k*(n-k)) := by
    rw [← pow_add, ← pow_add, add_mul, one_mul,add_assoc,
      Nat.sub_add_cancel hk, Nat.add_comm]
  unfold w
  rw [Nat.add_sub_add_right]
  calc
    _ = (((n+1).choose (k+1):ℕ):ℝ)*((k:ℝ)+1) * (2^((k+1)*(n-k)) * 2^k) := by ring
    _ = _ := by rw [ht,hpow]; ring

private theorem raw (n k : ℕ) :
    (u (n+1)).coeff (k+1) * ((k:ℝ)+1) = -(u n).coeff k / 2^k := by
  by_cases hk : k ≤ n
  · simp only [u,coeff_C_mul,coeff_row,entry,Nat.add_sub_add_right,denom]
    have hd := dne n
    field_simp
    linear_combination -(col (n-k)) * weights hk
  rw [coeff_eq_zero_of_natDegree_lt (show (u (n+1)).natDegree < k+1 from
    (degree_u _).trans_lt (by omega)), coeff_eq_zero_of_natDegree_lt
    (show (u n).natDegree < k from (degree_u _).trans_lt (by omega))]
  simp

theorem deriv_f (n : ℕ) (x : ℝ) : HasDerivAt (f (n+1)) (-f n (x/2)) x := by
  have he : (derivative (u (n+1))).eval x = -f n (x/2) := by
    have hd := (natDegree_derivative_le (u (n+1))).trans
      (Nat.sub_le_sub_right (degree_u _) 1)
    unfold f
    rw [eval_eq_sum_range' (n := n+1) (by omega : (derivative (u (n+1))).natDegree < n+1),
      eval_eq_sum_range' (n := n+1) (Nat.lt_succ_of_le (degree_u n)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_derivative,raw,div_pow]
    ring
  rw [← he]
  exact Polynomial.hasDerivAt _ _

private theorem fc (n : ℕ) : Continuous (f n) :=
  continuous_iff_continuousAt.mpr fun x => ((u n).hasDerivAt x).continuousAt

private theorem slope (n : ℕ) (h : x < y) :
    ∃ c ∈ Ioo x y, f (n+1) x - f (n+1) y = (y-x) * f n (c/2) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (f (n+1)) (fun z => -f n (z/2))
    h (fc _).continuousOn (fun z _ => deriv_f n z)
  have hr := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
  exact ⟨c,hc,by linarith⟩

theorem fpos (n : ℕ) (hx : x ∈ Ico (0:ℝ) 1) : 0 < f n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨c,⟨h₁,h₂⟩,he⟩ := slope n hx.2
    rw [f_one,sub_zero] at he
    have hx' := hx.1
    rw [he]
    exact mul_pos (sub_pos.mpr hx.2) (ih ⟨by linarith,by linarith⟩)

#print axioms deriv_f
#print axioms fpos

/-! ## Ratios on the first interval -/

def ratio (n : ℕ) (x : ℝ) := f (n+1) x / f n x

private theorem secant (n : ℕ) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ c ∈ Ioo x y, f (n+2) x - f (n+2) y =
      (f (n+1) x - f (n+1) y) * ratio n (c/2) := by
  obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (f (n+2)) (fun z => -f (n+1) (z/2)) hxy (fc _).continuousOn
    (fun z _ => deriv_f (n+1) z) (f (n+1)) (fun z => -f n (z/2))
    (fc _).continuousOn (fun z _ => deriv_f n z)
  have h₁ := hc.1
  have h₂ := hc.2
  have hp := fpos n (x := c/2) ⟨by linarith,by linarith⟩
  refine ⟨c,hc,?_⟩
  rw [ratio,← mul_div_assoc,eq_div_iff hp.ne']
  linarith

private theorem sample (n : ℕ) (hx : x ∈ Ico (0:ℝ) 1) :
    ∃ c ∈ Ioo x 1, ratio (n+1) x = ratio n (c/2) := by
  obtain ⟨c,hc,he⟩ := secant n hx.1 hx.2 le_rfl
  rw [f_one, f_one,sub_zero,sub_zero] at he
  refine ⟨c,hc,?_⟩
  rw [ratio, he, mul_div_cancel_left₀ _ (fpos _ hx).ne']

private theorem ratio_base (hx : x ∈ Ico (0:ℝ) 1) : ratio 0 x = 1-x := by
  obtain ⟨c,_,he⟩ := slope 0 hx.2
  simpa [ratio] using he

theorem antitone_ratio (n : ℕ) : AntitoneOn (ratio n) (Ico 0 1) := by
  induction n with
  | zero =>
    intro x hx y hy hxy
    rw [ratio_base hx,ratio_base hy]
    linarith
  | succ n ih =>
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|hxy
    · exact le_rfl
    obtain ⟨a,ha,he⟩ := secant n hx.1 hxy hy.2.le
    obtain ⟨b,hb,hb'⟩ := sample n hy
    have hx' := hx.1
    obtain ⟨h₁,h₂⟩ := ha
    obtain ⟨h₃,h₄⟩ := hb
    have hle : ratio (n+1) y ≤ ratio n (a/2) := by
      rw [hb']
      exact ih ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
    obtain ⟨c,hc,hc'⟩ := slope n hxy
    have hc1 := hc.1
    have hc2 := hc.2
    have hp : 0 ≤ f (n+1) x - f (n+1) y := by
      rw [hc']
      exact (mul_pos (sub_pos.mpr hxy)
        (fpos n ⟨by linarith,by linarith⟩)).le
    have hd : ratio (n+1) y * f (n+1) y = f (n+2) y :=
      div_mul_cancel₀ _ (fpos _ hy).ne'
    conv_rhs => unfold ratio
    rw [le_div_iff₀ (fpos _ hx)]
    linarith only [he,hd,mul_le_mul_of_nonneg_left hle hp]

private theorem half_bounds (n : ℕ) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    ratio n x ∈ Icc (1/2) 1 := by
  obtain ⟨h₁,h₂⟩ := hx
  induction n generalizing x with
  | zero =>
    rw [ratio_base ⟨h₁,by linarith⟩]
    exact ⟨by linarith,by linarith⟩
  | succ n ih =>
    obtain ⟨c,⟨hc,hc'⟩,he⟩ := sample n (x := x) ⟨h₁,by linarith⟩
    rw [he]
    exact ih (by linarith) (by linarith)

private theorem base_bounds (n : ℕ) : ratio n 0 ∈ Icc (1/2) 1 :=
  half_bounds n ⟨le_rfl,by norm_num⟩

def rate (n : ℕ) := (ratio n 0)⁻¹

theorem rate_bounds (n : ℕ) : rate n ∈ Icc 1 2 := by
  obtain ⟨hl,hu⟩ := base_bounds n
  have hp : 0 < ratio n 0 := by linarith
  unfold rate
  exact ⟨(le_inv_comm₀ (by norm_num) hp).mpr (by simpa using hu),
    (inv_le_comm₀ hp (by norm_num)).mpr (by simpa [one_div] using hl)⟩

def rateLimit := ⨆ n, rate n

theorem rate_converges : Tendsto rate atTop (𝓝 rateLimit) := by
  have hm : Monotone rate := by
    refine monotone_nat_of_le_succ fun n => ?_
    obtain ⟨c,⟨hc,hc'⟩,he⟩ := sample n (x := 0) ⟨le_rfl,by norm_num⟩
    have hp := (base_bounds (n+1)).1
    unfold rate
    rw [← one_div,← one_div]
    refine one_div_le_one_div_of_le (by linarith : 0 < ratio (n+1) 0) ?_
    · rw [he]
      exact antitone_ratio n ⟨le_rfl,by norm_num⟩
        ⟨by linarith,by linarith⟩ (by linarith)
  exact tendsto_atTop_ciSup hm ⟨2,by rintro _ ⟨n,rfl⟩;exact (rate_bounds n).2⟩

#print axioms antitone_ratio
#print axioms rate_bounds
#print axioms rate_converges

theorem limit_bounds : rateLimit ∈ Icc 1 2 :=
  isClosed_Icc.mem_of_tendsto rate_converges (Eventually.of_forall rate_bounds)

/-! ## Convergence of the normalized rows and their first derivatives. -/

def g (n : ℕ) (x : ℝ) := f n x / f n 0

theorem root_equiv (n : ℕ) (x : ℝ) : g n x = 0 ↔ (row n).eval x = 0 := by
  have hp := (fpos n (x := 0) ⟨le_rfl, zero_lt_one⟩).ne'
  rw [g, div_eq_zero_iff, or_iff_left hp]
  simp [f,u,dne]

private theorem f0pos (n : ℕ) : 0 < f n 0 := fpos n ⟨le_rfl,zero_lt_one⟩

@[simp] theorem g_zero (n : ℕ) : g n 0 = 1 := div_self (f0pos n).ne'
@[simp] theorem g_one (n : ℕ) : g (n+1) 1 = 0 := by simp [g]

theorem deriv_g (n : ℕ) (x : ℝ) :
    HasDerivAt (g (n+1)) (-(rate n) * g n (x/2)) x := by
  have he : -(rate n) * g n (x/2) = -f n (x/2) / f (n+1) 0 := by
    have h₀ := f0pos n
    have h₁ := f0pos (n+1)
    unfold rate ratio g
    field_simp
  rw [he]
  exact (deriv_f n x).div_const _

private theorem gc (n : ℕ) : Continuous (g n) := (fc n).div_const _

def a (n k : ℕ) := (u n).coeff k / f n 0

def b : ℕ → ℝ
  | 0 => 1
  | k+1 => -rateLimit * b k / (((k:ℝ)+1)*2^k)

private theorem coeff_zero (n : ℕ) : a n 0 = 1 := by
  unfold a
  rw [coeff_zero_eq_eval_zero]
  exact g_zero n

private theorem coeff_step (n k : ℕ) :
    a (n+1) (k+1) = -rate n * a n k / (((k:ℝ)+1)*2^k) := by
  have h₀ := f0pos n
  have h₁ := f0pos (n+1)
  have he := raw n k
  field_simp at he
  unfold rate ratio a
  field_simp
  linarith

theorem coeff_converges (k : ℕ) : Tendsto (fun n => a n k) atTop (𝓝 (b k)) := by
  induction k with
  | zero => simp [coeff_zero,b]
  | succ k ih =>
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [coeff_step,b]
    exact (rate_converges.neg.mul ih).div_const _

theorem coeff_bound (n k : ℕ) : |a n k| ≤ 2^k / (k.factorial:ℝ) := by
  induction k generalizing n with
  | zero => simp [coeff_zero]
  | succ k ih =>
    cases n with
    | zero =>
      have hd : a 0 (k+1) = 0 := by
        rw [a,coeff_eq_zero_of_natDegree_lt (by have := degree_u 0; omega),zero_div]
      rw [hd,abs_zero]
      positivity
    | succ n =>
      rw [coeff_step,abs_div,abs_mul,abs_neg,abs_of_pos (by positivity : (0:ℝ) < (k+1)*2^k)]
      have hb := rate_bounds n
      have hr : |rate n| ≤ 2 := by
        rw [abs_of_nonneg (zero_le_one.trans hb.1)]
        exact hb.2
      calc
        _ ≤ (2 * (2^k/(k.factorial:ℝ))) / (((k:ℝ)+1)*1) := by
          have h₂ : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
          gcongr
          exact ih n
        _ = _ := by
          rw [Nat.factorial_succ,pow_succ]
          push_cast
          field_simp

def limit (x : ℝ) : ℝ := ∑' k : ℕ, b k * x^k

private theorem expansion (n : ℕ) (x : ℝ) : g n x = ∑' k : ℕ, a n k * x^k := by
  rw [tsum_eq_sum (s := Finset.range (n+1)) (fun k hk => ?_)]
  · unfold g f a
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (degree_u n)) x, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by unfold f; ring
  · have hk' : n < k := by simpa using hk
    rw [a, coeff_eq_zero_of_natDegree_lt ((degree_u _).trans_lt hk'),zero_div,zero_mul]

private theorem dominated {ι : Type*} {l : Filter ι}
    {v : ι → ℝ} {c : ι → ℕ → ℝ} (hv : Tendsto v l (𝓝 x))
    (hc : ∀ k, Tendsto (fun i => c i k) l (𝓝 (b k)))
    (hb : ∀ i k, |c i k| ≤ 2^k / (k.factorial:ℝ)) :
    Tendsto (fun i => ∑' k, c i k * v i ^ k) l (𝓝 (limit x)) := by
  let M := |x|+1
  have hm : 0 < M := by unfold M; positivity
  apply tendsto_tsum_of_dominated_convergence (f := fun i k => c i k * v i ^ k)
    (g := fun k => b k * x^k) (Real.summable_pow_div_factorial (2*M))
    (fun k => (hc k).mul (hv.pow k))
  filter_upwards [hv.abs.eventually_lt_const (by unfold M; linarith : |x| < M)] with i hi
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, mul_div_right_comm]
  exact mul_le_mul (hb i k) (pow_le_pow_left₀ (abs_nonneg _) hi.le k)
    (by positivity) (by positivity)

theorem continuous_limit : Continuous limit := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact dominated (c := fun (_ : ℝ) => b) tendsto_id
    (fun _ => tendsto_const_nhds) (fun _ k => le_of_tendsto' (coeff_converges k).abs
      (fun n => coeff_bound n k))

theorem joint {ι : Type*} {l : Filter ι} {N : ι → ℕ} {v : ι → ℝ}
    (hn : Tendsto N l atTop) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => g (N i) (v i)) l (𝓝 (limit x)) := by
  simp only [expansion]
  exact dominated hv (fun k => (coeff_converges k).comp hn) (fun _ _ => coeff_bound _ _)

theorem converges (x : ℝ) : Tendsto (fun n => g n x) atTop (𝓝 (limit x)) :=
  joint tendsto_id tendsto_const_nhds

@[simp] theorem limit_zero : limit 0 = 1 := by
  simpa using tendsto_nhds_unique (converges 0)
    (tendsto_const_nhds.congr (fun n => (g_zero n).symm))

@[simp] theorem limit_one : limit 1 = 0 := by
  have h := (tendsto_add_atTop_iff_nat 1).mpr (converges 1)
  simp only [g_one] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

def speed (x : ℝ) := -rateLimit * limit (x/2)

private theorem velocity {ι : Type*} {l : Filter ι} {N : ι → ℕ} {v : ι → ℝ}
    (hn : Tendsto N l atTop) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => -rate (N i) * g (N i) (v i/2)) l (𝓝 (speed x)) :=
  (rate_converges.comp hn).neg.mul (joint hn (hv.div_const 2))

theorem deriv_limit (x : ℝ) : HasDerivAt limit (speed x) x := by
  have hs : Continuous speed :=
    continuous_const.mul (continuous_limit.comp (continuous_id.div_const 2))
  apply hasDerivAt_of_tendstoUniformlyOnFilter (l := atTop (α := ℕ))
    (f := fun n => g (n+1)) (f' := fun n y => -rate n * g n (y/2)) (g' := speed)
  · apply Metric.tendstoUniformlyOnFilter_iff.mpr
    intro ε hε
    have h₁ : Tendsto (fun v : ℕ × ℝ => speed v.2) (atTop ×ˢ 𝓝 x) (𝓝 (speed x)) :=
      (hs.tendsto x).comp tendsto_snd
    have h₂ := velocity (l := (atTop (α := ℕ)) ×ˢ 𝓝 x) tendsto_fst tendsto_snd
    exact (h₁.dist h₂).eventually_lt_const (by simpa)
  · exact Eventually.of_forall fun v => deriv_g v.1 v.2
  · exact Eventually.of_forall fun y => (tendsto_add_atTop_iff_nat 1).mpr (converges y)

#print axioms coeff_bound
#print axioms joint
#print axioms deriv_limit

/-! ## Rolle's theorem separates the positive zeros of the limit. -/

private theorem earlier (h : x < y) (hx : limit x = 0) (hy : limit y = 0) :
    ∃ c : ℝ, x/2 < c ∧ c < y/2 ∧ limit c = 0 := by
  obtain ⟨c,⟨h₁,h₂⟩,hc⟩ := exists_hasDerivAt_eq_zero (f := limit) (f' := speed) h
    continuous_limit.continuousOn (hx.trans hy.symm) (fun t _ => deriv_limit t)
  have hp : rateLimit ≠ 0 := by have := limit_bounds.1; linarith
  exact ⟨c/2,by linarith,by linarith,(mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr hp)⟩

theorem separated (hp : 0 < x) (h : x < y) (hx : limit x = 0) (hy : limit y = 0) :
    2*x < y := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 0 < limit t :=
    (continuous_limit.tendsto 0).eventually_const_lt (by simp)
  obtain ⟨δ, hd, ht⟩ := Metric.eventually_nhds_iff.mp he
  have aux (k : ℕ) : ∀ a b : ℝ, 0 < a → a < b → limit a = 0 → limit b = 0 →
      b < δ*2^k → 2*a < b := by
    induction k with
    | zero =>
      intro a b ha hab _ hb hb'
      rw [pow_zero,mul_one] at hb'
      have hu := ht (y := b) (by rw [Real.dist_eq,sub_zero,abs_of_pos (ha.trans hab)];exact hb')
      linarith
    | succ k ih =>
      intro a b ha hab h₁ h₂ hb
      by_contra! he
      obtain ⟨c,hac,hcb,hc⟩ := earlier hab h₁ h₂
      obtain ⟨d,hcd,hda,hd'⟩ := earlier (by linarith : c < a) hc h₁
      rw [pow_succ] at hb
      have := ih d c (by linarith) (by linarith) hd' hc (by linarith)
      linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (y/δ) (by norm_num : (1:ℝ) < 2)
  exact aux k x y hp h hx hy (by rw [mul_comm];exact (div_lt_iff₀ hd).mp hk)

theorem simple (hp : 0 < x) (hx : limit x = 0) : speed x ≠ 0 := by
  have hRate := limit_bounds.1
  intro he
  have hu : limit (x/2) = 0 := (mul_eq_zero.mp he).resolve_left (by linarith)
  have := separated (by linarith) (by linarith) hu hx
  linarith

#print axioms separated
#print axioms simple

private theorem before_one (hx : x ∈ Ioo (0:ℝ) 1) : 0 < limit x := by
  have hp (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : 0 ≤ limit y :=
    ge_of_tendsto' (converges y) fun n => (div_pos (fpos n ⟨hy.1.le,hy.2⟩) (f0pos n)).le
  refine (hp x hx).lt_of_ne fun he => ?_
  have ho : IsLocalMin limit x := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [← he]
    exact hp y hy
  exact simple hx.1 he.symm (ho.hasDerivAt_eq_zero (deriv_limit x))

private theorem limit_slope (h : x < y) :
    ∃ c ∈ Ioo x y, limit x - limit y = (y-x)*rateLimit*limit (c/2) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope limit speed h
    continuous_limit.continuousOn (fun z _ => deriv_limit z)
  have hr := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
  unfold speed at hr
  exact ⟨c,hc,by linarith⟩

/-- The limit cannot have constant sign on any final interval. -/
theorem unbounded (M : ℝ) : ∃ x : ℝ, M < x ∧ limit x = 0 := by
  by_contra! h
  let t := 4*|M| + 2
  have hm := le_abs_self M
  have ha := abs_nonneg M
  have ht : 1 < t := by unfold t;linarith
  have ht' : M < t/4 := by unfold t;linarith
  have hp (x : ℝ) (hx : M < x) : 0 < limit t * limit x := by
    have hu : limit t ≠ 0 := h t (by linarith)
    by_contra! he
    have hz : (0:ℝ) ∈ uIcc (limit t) (limit x) := by
      rcases hu.lt_or_gt with hu|hu
      · exact mem_uIcc_of_le hu.le (nonneg_of_mul_nonpos_right he hu)
      · exact mem_uIcc_of_ge (nonpos_of_mul_nonpos_right he hu) hu.le
    obtain ⟨z,hz,hz'⟩ := intermediate_value_uIcc continuous_limit.continuousOn hz
    exact h z ((lt_min (by linarith) hx).trans_le hz.1) hz'
  obtain ⟨c,⟨hc,hc'⟩,he⟩ := limit_slope (show t < 2*t by linarith)
  obtain ⟨d,⟨hd,hd'⟩,hf⟩ := limit_slope (show c/2 < t by linarith)
  have hr := limit_bounds.1
  have hr' : 0 < rateLimit := by linarith
  have hl : limit t * limit t < limit t * limit (c/2) := by
    rw [← sub_pos,← mul_sub,hf]
    have hx := hp (d/2) (by linarith)
    have hy : 0 < t - c/2 := by linarith
    rw [mul_left_comm]
    positivity
  have hs : (1:ℝ) ≤ (2*t-t)*rateLimit := one_le_mul_of_one_le_of_one_le (by linarith) hr
  have hle := le_mul_of_one_le_left (hp (c/2) (by linarith)).le hs
  have he' := congrArg (fun a => limit t * a) he
  linarith only [hp (2*t) (by linarith), hl,hle,he']

/-- The smallest positive zero following a given positive zero. -/
theorem successor (hp : 0 < x) (hx : limit x = 0) :
    ∃ y, 2*x < y ∧ limit y = 0 ∧ ∀ z ∈ Ioo x y, limit z ≠ 0 := by
  let S := Ici (2*x) ∩ limit ⁻¹' {0}
  have hc : IsClosed S := isClosed_Ici.inter (isClosed_singleton.preimage continuous_limit)
  obtain ⟨y,hy,hy'⟩ := unbounded (2*x)
  have hmin := hc.isLeast_csInf (show S.Nonempty from ⟨y,hy.le,hy'⟩)
    (show BddBelow S from ⟨2*x,fun _ hz => hz.1⟩)
  have hle : 2*x ≤ sInf S := hmin.1.1
  have he : limit (sInf S) = 0 := hmin.1.2
  refine ⟨sInf S, separated hp (by linarith) hx he, he, ?_⟩
  intro z hz hz'
  exact not_lt_of_ge (hmin.2 ⟨(separated hp hz.1 hx hz').le,hz'⟩) hz.2

#print axioms unbounded
#print axioms successor

/-! ## Stability of separated simple zeros -/

/-- Closed gaps in the limit contain no zeros of the normalized rows eventually. -/
private theorem persists {p q : ℝ} (h : ∀ t ∈ Icc p q, limit t ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc p q, g n t ≠ 0 := by
  by_contra h'
  rw [eventually_atTop] at h'
  push Not at h'
  choose N hn t ht he using h'
  obtain ⟨a,ha,φ,hφ,ht'⟩ := isCompact_Icc.tendsto_subseq ht
  have hh : Tendsto N atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hu := joint (hh.comp hφ.tendsto_atTop) ht'
  have hz : Tendsto (fun i => g (N (φ i)) (t (φ i))) atTop (𝓝 0) := by
    simp [he]
  exact h _ ha (tendsto_nhds_unique hu hz)

/-- Every neighborhood of a simple zero contains both signs. -/
private theorem near (hp : 0 < x) (hx : limit x = 0) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ y ∈ Ioo (x-δ) (x+δ), g n y = 0 := by
  let J := Ioo (x-δ) (x+δ)
  have hj : J ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hlo : ∃ p ∈ J, limit p < 0 := by
    by_contra! hh
    have hmin : IsLocalMin limit x := by
      filter_upwards [hj] with y hy
      rw [hx]
      exact hh y hy
    exact simple hp hx (hmin.hasDerivAt_eq_zero (deriv_limit x))
  have hhi : ∃ p ∈ J, 0 < limit p := by
    by_contra! hh
    have hmax : IsLocalMax limit x := by
      filter_upwards [hj] with y hy
      rw [hx]
      exact hh y hy
    exact simple hp hx (hmax.hasDerivAt_eq_zero (deriv_limit x))
  obtain ⟨p, h₁,h₂⟩ := hlo
  obtain ⟨q, h₃,h₄⟩ := hhi
  filter_upwards [(converges p).eventually_lt_const h₂,
    (converges q).eventually_const_lt h₄] with n hn₁ hn₂
  obtain ⟨z,hz,hz'⟩ := intermediate_value_uIcc (gc n).continuousOn
    (mem_uIcc_of_le hn₁.le hn₂.le)
  exact ⟨z,⟨(lt_min h₁.1 h₃.1).trans_le hz.1, hz.2.trans_lt (max_lt h₁.2 h₃.2)⟩,hz'⟩

private theorem local_regular (hp : 0 < x) (hx : limit x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Ioo (x-δ) (x+δ), deriv (g n) t ≠ 0 := by
  have hv := velocity (l := (atTop (α := ℕ)) ×ˢ 𝓝 x) tendsto_fst tendsto_snd
  obtain ⟨p,hn,q,hq,h⟩ := eventually_prod_iff.mp (hv.eventually_ne (simple hp hx))
  obtain ⟨δ,hd,ht⟩ := Metric.eventually_nhds_iff.mp hq
  refine ⟨δ,hd,?_⟩
  rw [eventually_atTop] at hn ⊢
  obtain ⟨N,hN⟩ := hn
  refine ⟨N+1,?_⟩
  intro n hh t ht'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [(deriv_g m t).deriv]
  apply h (hN m (by omega))
  apply ht
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [ht'.1],by linarith [ht'.2]⟩

private theorem regular_inj {p q : ℝ} {n : ℕ}
    (h : ∀ t ∈ Ioo p q, deriv (g n) t ≠ 0) : InjOn (g n) (Ioo p q) := by
  have aux {a b : ℝ} (ha : a ∈ Ioo p q) (hb : b ∈ Ioo p q) (hab : a < b) :
      g n a ≠ g n b := by
    intro he
    obtain ⟨c,hc,hc'⟩ := exists_deriv_eq_zero hab (gc n).continuousOn he
    exact h c ⟨ha.1.trans hc.1,hc.2.trans hb.2⟩ hc'
  intro a ha b hb he
  exact le_antisymm (le_of_not_gt fun h' => aux hb ha h' he.symm)
    (le_of_not_gt fun h' => aux ha hb h' he)

private structure Tracks (x : ℝ) (r : ℕ → ℝ) : Prop where
  tends : Tendsto r atTop (𝓝 x)
  root : ∀ᶠ n : ℕ in atTop, g n (r n) = 0 ∧ deriv (g n) (r n) ≠ 0
  alone : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ z ∈ Ioo (x-δ) (x+δ), g n z = 0 → z = r n

private theorem track (hp : 0 < x) (hx : limit x = 0) : ∃ r, Tracks x r := by
  obtain ⟨δ,hd,hu⟩ := local_regular hp hx
  let r (n : ℕ) := Classical.epsilon (fun t => t ∈ Ioo (x-δ) (x+δ) ∧ g n t = 0)
  have he : ∀ᶠ n : ℕ in atTop, r n ∈ Ioo (x-δ) (x+δ) ∧ g n (r n) = 0 := by
    filter_upwards [near hp hx hd] with n hn using Classical.epsilon_spec hn
  have ha : ∀ᶠ n : ℕ in atTop, ∀ z ∈ Ioo (x-δ) (x+δ), g n z = 0 → z = r n := by
    filter_upwards [he,hu] with n hn hu'
    intro z hz hz'
    exact regular_inj hu' hz hn.1 (hz'.trans hn.2.symm)
  refine ⟨r,?_,?_,δ,hd,ha⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [near hp hx (lt_min hε hd),ha] with n hn hm
    obtain ⟨t,⟨ht,ht'⟩,he'⟩ := hn
    have hc := min_le_left ε δ
    have hc' := min_le_right ε δ
    have hij := hm t ⟨by linarith,by linarith⟩ he'
    rw [← hij,Real.dist_eq,abs_lt]
    exact ⟨by linarith,by linarith⟩
  · filter_upwards [he,hu] with n hn hu' using ⟨hn.2,hu' _ hn.1⟩

private theorem between {r s : ℕ → ℝ} (hr : Tracks x r) (hs : Tracks y s)
    (hxy : x < y) (h : ∀ z ∈ Ioo x y, limit z ≠ 0) :
    ∀ᶠ n : ℕ in atTop, r n < s n ∧ ∀ z ∈ Ioo (r n) (s n), g n z ≠ 0 := by
  obtain ⟨a,ha,hr'⟩ := hr.alone
  obtain ⟨b,hb,hs'⟩ := hs.alone
  have mid : ∀ z ∈ Icc (x+a/2) (y-b/2), limit z ≠ 0 :=
    fun z hz => h z ⟨by linarith [hz.1],by linarith [hz.2]⟩
  filter_upwards [hr',hs',persists mid,hr.tends.eventually_lt hs.tends hxy,
    hr.tends.eventually_const_lt (show x-a < x by linarith),
    hs.tends.eventually_lt_const (show y < y+b by linarith)] with n hrn hsn hm hn h₁ h₂
  refine ⟨hn,?_⟩
  rintro z ⟨h₃,h₄⟩ he
  apply hm z _ he
  constructor
  · by_contra! hl
    exact h₃.ne' (hrn z ⟨by linarith,by linarith⟩ he)
  · by_contra! hl
    exact h₄.ne (hsn z ⟨by linarith,by linarith⟩ he)

/-- Index zero is the smallest positive zero. Each successor must be the
very next distinct positive zero, allowing no intervening zeros. -/
def Ordered (F : ℝ → ℝ) : ℕ → ℝ → Prop
  | 0, x => 0 < x ∧ F x = 0 ∧ ∀ z ∈ Ioo 0 x, F z ≠ 0
  | k+1, x => ∃ y, Ordered F k y ∧ y < x ∧ F x = 0 ∧ ∀ z ∈ Ioo y x, F z ≠ 0

theorem Ordered.root {F : ℝ → ℝ} (h : Ordered F k x) : 0 < x ∧ F x = 0 := by
  induction k generalizing x with
  | zero => exact ⟨h.1,h.2.1⟩
  | succ k ih =>
    obtain ⟨y,hy,hxy,he,_⟩ := h
    exact ⟨(ih hy).1.trans hxy,he⟩

private theorem gap_unique {F : ℝ → ℝ} {p : ℝ}
    (hx : p < x) (hy : p < y) (fx : F x = 0) (fy : F y = 0)
    (ax : ∀ t ∈ Ioo p x,F t ≠ 0) (ay : ∀ t ∈ Ioo p y,F t ≠ 0) : x = y :=
  le_antisymm (le_of_not_gt fun hh => ax y ⟨hy,hh⟩ fy) (le_of_not_gt fun hh => ay x ⟨hx,hh⟩ fx)

theorem Ordered.unique {F : ℝ → ℝ} (h : Ordered F k x) (h' : Ordered F k y) : x = y := by
  induction k generalizing x y with
  | zero => exact gap_unique h.1 h'.1 h.2.1 h'.2.1 h.2.2 h'.2.2
  | succ k ih =>
    obtain ⟨u,hu,hux,fx,ax⟩ := h
    obtain ⟨v,hv,hvy,fy,ay⟩ := h'
    obtain rfl := ih hu hv
    exact gap_unique hux hvy fx fy ax ay

private theorem ordered_rows (n k : ℕ) (x : ℝ) :
    Ordered (g n) k x ↔ Ordered (fun t => (row n).eval t) k x := by
  induction k generalizing x with
  | zero => simp [Ordered,root_equiv]
  | succ k ih => simp only [Ordered, ih, ne_eq, root_equiv]

private theorem regular_row (h : deriv (g n) x ≠ 0) :
    (derivative (row n)).eval x ≠ 0 := by
  intro hz
  have hd : HasDerivAt (g n) ((derivative (u n)).eval x / f n 0) x :=
    ((u n).hasDerivAt x).div_const _
  apply h
  rw [hd.deriv,u,derivative_C_mul,eval_mul,hz,mul_zero,zero_div]

private theorem tracked (k : ℕ) :
    ∃ x r, Ordered limit k x ∧ Tracks x r ∧
      ∀ᶠ n in atTop, Ordered (g n) k (r n) := by
  induction k with
  | zero =>
    obtain ⟨r,hr⟩ := track zero_lt_one limit_one
    refine ⟨1,r,⟨zero_lt_one,limit_one,fun _ hz => (before_one hz).ne'⟩,hr,?_⟩
    obtain ⟨δ,hd,ha⟩ := hr.alone
    filter_upwards [ha, eventually_gt_atTop 0] with n hn hn'
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
    have hu := hn 1 ⟨by linarith,by linarith⟩ (g_one m)
    rw [← hu,Ordered]
    refine ⟨zero_lt_one,g_one _,fun z hz => ?_⟩
    exact (div_pos (fpos _ ⟨hz.1.le,hz.2⟩) (f0pos (m+1))).ne'
  | succ k ih =>
    obtain ⟨x,r,hx,hr,ht⟩ := ih
    obtain ⟨hp,hz⟩ := hx.root
    obtain ⟨y,hl,hy,hgap⟩ := successor hp hz
    have hxy : x < y := by linarith
    obtain ⟨s,hs⟩ := track (hp.trans hxy) hy
    refine ⟨y,s,⟨x,hx,hxy,hy,hgap⟩,hs,?_⟩
    filter_upwards [ht,hs.root,between hr hs hxy hgap] with n hn he hb
    exact ⟨r n,hn,hb.1,he.1,hb.2⟩

/-- A signed version of the deformed exponential at q = 1/2. -/
def phi (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-x)^k / ((k.factorial:ℝ)*2^(k.choose 2))

private theorem b_formula (k : ℕ) :
    b k = (-rateLimit)^k / ((k.factorial:ℝ)*2^(k.choose 2)) := by
  induction k with
  | zero => simp [b]
  | succ k ih =>
    rw [b, ih, Nat.choose_succ_succ k 1, Nat.choose_one_right, Nat.factorial_succ, pow_add, pow_succ]
    push_cast
    field_simp
    rw [pow_add]
    ring

theorem limit_phi (x : ℝ) : limit x = phi (rateLimit*x) := by
  refine tsum_congr fun k => ?_
  rw [b_formula, ← neg_mul,mul_pow]
  ring

private theorem rate_pos : 0 < rateLimit := zero_lt_one.trans_le limit_bounds.1

private theorem scaled_gap {p q : ℝ} (h : ∀ t ∈ Ioo p q, limit t ≠ 0) :
    ∀ z ∈ Ioo (rateLimit*p) (rateLimit*q), phi z ≠ 0 := by
  intro z hz
  have ht : z / rateLimit ∈ Ioo p q := by
    rw [mem_Ioo,lt_div_iff₀ rate_pos, div_lt_iff₀ rate_pos]
    exact ⟨by rw [mul_comm]; exact hz.1,by rw [mul_comm];exact hz.2⟩
  have he := h _ ht
  rwa [limit_phi, mul_div_cancel₀ _ rate_pos.ne'] at he

theorem scaled_order (h : Ordered limit k x) : Ordered phi k (rateLimit*x) := by
  induction k generalizing x with
  | zero =>
    refine ⟨mul_pos rate_pos h.1, (limit_phi x).symm.trans h.2.1,?_⟩
    simpa only [mul_zero] using scaled_gap h.2.2
  | succ k ih =>
    obtain ⟨y,hy,hlt,hx,hz⟩ := h
    exact ⟨_,ih hy,mul_lt_mul_of_pos_left hlt rate_pos,(limit_phi x).symm.trans hx,
      scaled_gap hz⟩

/-- The first positive zero of phi is the limiting normalization constant. -/
theorem first_phi : Ordered phi 0 rateLimit := by
  have h : Ordered limit 0 1 := ⟨zero_lt_one,limit_one,fun _ hz => (before_one hz).ne'⟩
  simpa only [mul_one] using scaled_order h

/-- For each fixed index, the ordered positive root exists and is simple
eventually. Its limit is a ratio of two zeros of the deformed exponential.
Index 0 in Lean corresponds to index 1 in the question. -/
theorem fixed_index (k : ℕ) :
    ∃ ξ : ℝ, Ordered phi k ξ ∧ ∃ r : ℕ → ℝ,
      Tendsto r atTop (𝓝 (ξ/rateLimit)) ∧
      ∀ᶠ n in atTop, Ordered (fun t => (row n).eval t) k (r n) ∧
        (derivative (row n)).eval (r n) ≠ 0 := by
  obtain ⟨x,r,hx,hr,he⟩ := tracked k
  refine ⟨rateLimit*x,scaled_order hx,r,?_,?_⟩
  · rw [mul_div_cancel_left₀ _ rate_pos.ne']
    exact hr.tends
  filter_upwards [he,hr.root] with n hn hn'
  exact ⟨(ordered_rows n k _).mp hn,regular_row hn'.2⟩

theorem successive_limits (k : ℕ) {ξ η : ℝ} (h : Ordered phi k ξ)
    (h' : Ordered phi (k+1) η) : 2*ξ < η := by
  obtain ⟨x,_,hx,_,_⟩ := tracked (k+1)
  have hu := h'.unique (scaled_order hx)
  obtain ⟨y,hy,hlt,hx,_⟩ := hx
  rw [hu, h.unique (scaled_order hy),mul_left_comm]
  exact mul_lt_mul_of_pos_left (separated hy.root.1 hlt hy.root.2 hx) rate_pos

#print axioms Ordered.unique
#print axioms limit_phi
#print axioms first_phi
#print axioms fixed_index
#print axioms successive_limits

end
end BalaLimits
end
