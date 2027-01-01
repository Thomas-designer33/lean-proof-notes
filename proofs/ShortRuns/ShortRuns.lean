/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A319434. Shortening each run of Golomb's sequence by one
  preserves the leading asymptotic, including its constant.
-/
module
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace ShortRuns
open Finset Filter Real
open scoped Topology goldenRatio
noncomputable section

def total (u : ℕ → ℕ) (m : ℕ) := ∑ i ∈ range m, u (i+1)

theorem total_step (u : ℕ → ℕ) (m : ℕ) :
    total u (m+1) = total u m + u (m+1) := sum_range_succ _ _

theorem total_mono (u : ℕ → ℕ) : Monotone (total u) :=
  monotone_nat_of_le_succ fun m => by rw [total_step]; omega

/-- Use only previously determined terms. If all their block endpoints
are too small, take n itself. -/
def pick (n : ℕ) (u : ℕ → ℕ) : ℕ :=
  Nat.find (show ∃ m, n ≤ m ∨ n ≤ total u m from ⟨n,.inl le_rfl⟩)

def g (n : ℕ) : ℕ :=
  pick n (fun i => if _h : i < n then g i else 0)
termination_by n

theorem basic {n : ℕ} (hn : 0 < n) :
    0 < g n ∧ g n ≤ n ∧ total g (g n-1) < n ∧ (g n = n ∨ n ≤ total g (g n)) := by
  let u (i : ℕ) := if i < n then g i else 0
  have same (m : ℕ) (hm : m < n) : total u m = total g m := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    exact ite_eq_left (by omega : i+1 < n)
  have h : ∃ m, n ≤ m ∨ n ≤ total u m := ⟨n,.inl le_rfl⟩
  have eq : g n = Nat.find h := by rw [g]; rfl
  have hl : g n ≤ n := eq.le.trans (Nat.find_min' h (.inl le_rfl))
  have hu : n ≤ g n ∨ n ≤ total u (g n) := eq.symm ▸ Nat.find_spec h
  have hp : 0 < g n := by
    by_contra! bad
    have he : g n = 0 := by omega
    simp [he,total,hn.ne'] at hu
  refine ⟨hp,hl,?_,?_⟩
  · rw [← same _ (by omega)]
    have := Nat.find_min h (show g n-1 < Nat.find h by omega)
    omega
  · rcases lt_or_eq_of_le hl with hlt|he
    · rw [← same _ hlt]
      omega
    · exact Or.inl he

theorem total_ge (m : ℕ) : m ≤ total g m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [total_step]
    exact Nat.add_le_add ih (basic (Nat.succ_pos m)).1

theorem block {n : ℕ} (hn : 0 < n) :
    total g (g n-1) < n ∧ n ≤ total g (g n) := by
  obtain ⟨_,_,hl,he|he⟩ := basic hn
  · exact ⟨hl,by rw [he]; exact total_ge n⟩
  · exact ⟨hl,he⟩

theorem golomb {m n : ℕ} (hn : 0 < n) :
    g n = m ↔ total g (m-1) < n ∧ n ≤ total g m := by
  constructor
  · rintro rfl
    exact block hn
  · rintro ⟨hl,hu⟩
    have hh := block hn
    rcases lt_trichotomy (g n) m with h|h|h
    · have := total_mono g (show g n ≤ m-1 by omega)
      omega
    · exact h
    · have := total_mono g (show m ≤ g n-1 by omega)
      omega

theorem long_enough (n : ℕ) : n+(n+1) ≤ total g (n+1) := by
  have ho : g 1 = 1 := by have := basic (by norm_num : 0 < 1); omega
  have h1 : total g 1 = 1 := by simp [total,ho]
  induction n with
  | zero => exact h1.ge
  | succ n ih =>
    have hn := basic (show 0 < n+1+1 by omega)
    have hn' := block (show 0 < n+1+1 by omega)
    have hne : g (n+1+1) ≠ 1 := fun h => by rw [h,h1] at hn'; omega
    have hg : 2 ≤ g (n+1+1) := by omega
    rw [total_step g (n+1)]
    exact (show n.succ+(n.succ+1) ≤ n+(n+1)+2 by omega).trans (Nat.add_le_add ih hg)

/-- Shortened endpoints are total g m minus m. -/
def a (n : ℕ) := Nat.find (show ∃ m, n+m ≤ total g m from ⟨n+1,long_enough n⟩)

theorem short_block {n : ℕ} (hn : 0 < n) :
    total g (a n-1) < n+(a n-1) ∧ n+a n ≤ total g (a n) := by
  have h : ∃ m, n+m ≤ total g m := ⟨n+1,long_enough n⟩
  have hu : n+a n ≤ total g (a n) := Nat.find_spec h
  have hp : 0 < a n := by
    by_contra! bad
    have he : a n = 0 := by omega
    rw [he] at hu
    have : total g 0 = 0 := by simp [total]
    omega
  exact ⟨lt_of_not_ge (Nat.find_min h (show a n-1 < a n by omega)),hu⟩

theorem restore {n : ℕ} (hn : 0 < n) : g (n+a n) = a n := by
  have := short_block hn
  exact (golomb (by omega)).mpr ⟨by omega,this.2⟩


theorem shortened {m n : ℕ} (hn : 0 < n) :
    a n = m ↔ total g (m-1) - (m-1) < n ∧ n ≤ total g m - m := by
  have ht : Monotone (fun i => total g i - i) := by
    apply monotone_nat_of_le_succ
    intro i
    have hg := (basic (show 0 < i+1 by omega)).1
    rw [total_step]
    omega
  have ha := short_block hn
  constructor
  · rintro rfl
    omega
  · rintro ⟨hl,hu⟩
    rcases lt_trichotomy (a n) m with h|h|h
    · have hh := ht (show a n ≤ m-1 by omega)
      dsimp only at hh
      omega
    · exact h
    · have hh := ht (show m ≤ a n-1 by omega)
      dsimp only at hh
      omega

theorem width (m : ℕ) :
    total g (m+1) - (m+1) = total g m - m + (g (m+1)-1) := by
  rw [total_step]
  have hh := total_ge m
  have hp := (basic (show 0 < m+1 by omega)).1
  omega

/-- The profile F and its integral W are inverse functions. -/
def b : ℝ := φ - 1
def C : ℝ := φ ^ (1-b)
def F (x : ℝ) := C * x^b
def W (x : ℝ) := C / φ * x^φ

theorem bpos : 0 < b := sub_pos.mpr one_lt_goldenRatio
theorem bphi : φ*b = 1 := by unfold b; nlinarith [goldenRatio_sq]
theorem bsmall : b < 16/25 := by
  have hh : b^2+b = 1 := by unfold b; nlinarith [goldenRatio_sq]
  nlinarith [bpos]
theorem copos : 1 ≤ C :=
  Real.one_le_rpow one_lt_goldenRatio.le (by linarith [bsmall])
theorem cpos : 0 < C := lt_of_lt_of_le one_pos copos
theorem cle : C ≤ 2 := by
  exact (Real.rpow_le_self_of_one_le one_lt_goldenRatio.le
    (show 1-b ≤ 1 by linarith [bpos])).trans goldenRatio_lt_two.le

theorem Fmono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : F x ≤ F y :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h bpos.le) cpos.le

theorem Fpos {x : ℝ} (hx : 0 < x) : 0 < F x :=
  mul_pos cpos (Real.rpow_pos_of_pos hx _)

theorem Fge {x : ℝ} (hx : 1 ≤ x) : 1 ≤ F x :=
  one_le_mul_of_one_le_of_one_le copos (Real.one_le_rpow hx bpos.le)

theorem Wnonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ W x :=
  mul_nonneg (div_nonneg cpos.le goldenRatio_pos.le) (Real.rpow_nonneg hx _)

theorem inverse {x : ℝ} (hx : 0 ≤ x) : F (W x) = x := by
  have hr : C / φ = φ^(-b) := by
    unfold C
    rw [show -b = (1-b)-1 by ring,Real.rpow_sub goldenRatio_pos (1-b) 1,Real.rpow_one]
  have hc : C * (C/φ)^b = 1 := by
    rw [hr,← Real.rpow_mul goldenRatio_pos.le,C,← Real.rpow_add goldenRatio_pos]
    rw [show (1-b)+ -b*b = 0 by unfold b; nlinarith [goldenRatio_sq],Real.rpow_zero]
  rw [F,W,Real.mul_rpow (div_nonneg cpos.le goldenRatio_pos.le) (Real.rpow_nonneg hx _),
    ← Real.rpow_mul hx,bphi,Real.rpow_one,← mul_assoc,hc,one_mul]

theorem shift {x k r : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k) (hr : 0 ≤ r) :
    F (k*x+r) ≤ k^b * F x + F r := by
  have h := Real.rpow_add_le_add_rpow (mul_nonneg hk hx) hr bpos.le
    (show b ≤ 1 by linarith [bsmall])
  unfold F
  rw [Real.mul_rpow hk hx] at h
  linarith only [mul_le_mul_of_nonneg_left h cpos.le]

theorem delta {x : ℝ} (hx : 0 ≤ x) :
    F x ≤ W (x+1)-W x ∧ W (x+1)-W x ≤ F (x+1) := by
  have hd (t : ℝ) : HasDerivAt W (F t) t := by
    have ht := (Real.hasDerivAt_rpow_const (x:=t) (p:=φ)
      (Or.inr one_lt_goldenRatio.le)).const_mul (C/φ)
    have he : (C/φ)*(φ*t^(φ-1)) = F t := by
      rw [← mul_assoc,div_mul_cancel₀ _ goldenRatio_ne_zero]
      rfl
    rw [he] at ht
    exact ht
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope W F (show x < x+1 by linarith)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  rw [show x+1-x=1 by ring,div_one] at he
  rw [← he]
  exact ⟨Fmono hx ht.1.le,Fmono (hx.trans ht.1.le) ht.2.le⟩

def approx (K : ℝ) (n : ℕ) : Prop :=
  (g n:ℝ) ≤ K * F n ∧ F n ≤ K * (g n:ℝ)

def bounds (K r : ℝ) (m : ℕ) : Prop :=
  (total g m:ℝ) ≤ K * W (m+1:ℝ) + r ∧ W m ≤ K * (total g m:ℝ) + r

theorem advance {K r : ℝ} {m : ℕ} (hk : 0 ≤ K) (hm : bounds K r m)
    (ha : approx K (m+1)) : bounds K r (m+1) := by
  have h1 := (delta (x:=(m:ℝ)+1) (by positivity)).1
  have h2 := (delta (x:=(m:ℝ)) (by positivity)).2
  unfold approx at ha
  unfold bounds at *
  rw [total_step,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  rw [Nat.cast_add,Nat.cast_one] at ha
  constructor
  · linarith only [hm.1,ha.1,mul_le_mul_of_nonneg_left h1 hk]
  · linarith only [hm.2,ha.2,h2]

theorem upper {K r : ℝ} {n : ℕ} (hn : 0 < n) (hk : 0 ≤ K) (hr : 0 ≤ r)
    (hs : bounds K r (g n-1)) :
    (g n:ℝ) ≤ K^b * F n + F r + 1 := by
  have hl : (total g (g n-1):ℝ) < n := by exact_mod_cast (block hn).1
  have hh : W ((g n-1:ℕ):ℝ) ≤ K*n + r :=
    hs.2.trans (by gcongr)
  have hh' := (Fmono (Wnonneg (by positivity)) hh).trans (shift (by positivity) hk hr)
  rw [inverse (by positivity),Nat.cast_sub (basic hn).1,Nat.cast_one] at hh'
  linarith

theorem lower {K r : ℝ} {n : ℕ} (hn : 0 < n) (hk : 0 ≤ K) (hr : 0 ≤ r)
    (hs : bounds K r (g n)) :
    F n ≤ K^b * ((g n:ℝ)+1) + F r := by
  have hh : (n:ℝ) ≤ total g (g n) := by exact_mod_cast (block hn).2
  have hl := (Fmono (by positivity) (hh.trans hs.1)).trans
    (shift (Wnonneg (by positivity)) hk hr)
  rwa [inverse (by positivity)] at hl

theorem F_zero : F 0 = 0 := by simp [F,Real.zero_rpow bpos.ne']

/-- Start with one uniform factor. The exponent b sends 8 below 4. -/
theorem coarse {n : ℕ} (hn : 0 < n) : approx 8 n := by
  have hc : (8:ℝ)^b ≤ 4 := by
    calc
      (8:ℝ)^b = ((2:ℝ)^(3:ℝ))^b := by norm_num
      _ ≤ (2:ℝ)^(2:ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [bsmall])
      _ = 4 := by norm_num
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have all (m : ℕ) (hm : m < n) : bounds 8 0 m := by
      induction m with
      | zero =>
        have hw : W 0 = 0 := by simp [W,Real.zero_rpow goldenRatio_ne_zero]
        have hh := Wnonneg (show (0:ℝ) ≤ 1 by norm_num)
        simp [bounds,total,hw,hh]
      | succ m im =>
        exact advance (by norm_num) (im (by omega)) (ih _ hm (Nat.succ_pos _))
    have hg := basic hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (1:ℝ) ≤ g n := by exact_mod_cast hg.1
    constructor
    · have hu := upper hn (show (0:ℝ) ≤ 8 by norm_num) le_rfl (all (g n-1) (by omega))
      rw [F_zero] at hu
      have hf := Fge hn'
      nlinarith
    · rcases lt_or_eq_of_le hg.2.1 with hl|he
      · have hu := lower hn (show (0:ℝ) ≤ 8 by norm_num) le_rfl (all _ hl)
        rw [F_zero] at hu
        nlinarith
      · rw [he,F]
        have := Real.rpow_le_self_of_one_le hn' (show b ≤ 1 by linarith [bsmall])
        nlinarith [cle,Real.rpow_nonneg (show (0:ℝ) ≤ n by positivity) b]

theorem g_tends : Tendsto g atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_gt_atTop (total g m)] with n hn
  by_contra! h
  have h1 := (block (show 0 < n by omega)).2
  have h2 := total_mono g h.le
  omega

theorem profile_tends : Tendsto (fun n : ℕ => F n) atTop atTop :=
  ((tendsto_rpow_atTop bpos).comp tendsto_natCast_atTop_atTop).const_mul_atTop cpos

def factors : Set ℝ := {K | 1 ≤ K ∧ ∀ᶠ n in atTop, approx K n}

theorem inhabited : factors.Nonempty :=
  ⟨8,by norm_num,(eventually_gt_atTop 0).mono fun _ h => coarse h⟩

theorem bounded : BddBelow factors := ⟨1,fun _ h => h.1⟩

/-- An eventual multiplicative error K improves to every factor
strictly above K^b. Finite initial terms only add one constant. -/
theorem improve {K J : ℝ} (h : K ∈ factors) (hj : K^b < J) : J ∈ factors := by
  have hk : 0 ≤ K := le_trans zero_le_one h.1
  refine ⟨(Real.one_le_rpow h.1 bpos.le).trans hj.le,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.2
  let r := (total g N:ℝ) + W N
  have hnw := Wnonneg (x:=(N:ℝ)) (by positivity)
  have hr : 0 ≤ r := add_nonneg (by positivity) hnw
  have all (m : ℕ) (hm : N ≤ m) : bounds K r m := by
    induction m,hm using Nat.le_induction with
    | base =>
      have h0 := mul_nonneg hk (Wnonneg (show 0 ≤ (N:ℝ)+1 by positivity))
      have h1 := mul_nonneg hk (show (0:ℝ) ≤ total g N by positivity)
      unfold bounds r
      constructor <;> linarith
    | succ m hm ih => exact advance hk ih (hN _ (by omega))
  have hd := sub_pos.mpr hj
  have gt : Tendsto (fun n => (g n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp g_tends
  filter_upwards [eventually_gt_atTop 0,g_tends.eventually (eventually_gt_atTop N),
    profile_tends.eventually (eventually_ge_atTop ((F r+1)/(J-K^b))),
    gt.eventually (eventually_ge_atTop ((F r+K^b)/(J-K^b)))] with n hn hm h1 h2
  have hu := upper hn hk hr (all _ (by omega))
  have hl := lower hn hk hr (all _ hm.le)
  constructor
  · linarith only [hu,(div_le_iff₀ hd).mp h1]
  · linarith only [hl,(div_le_iff₀ hd).mp h2]

theorem best : sInf factors = 1 := by
  have h1 : 1 ≤ sInf factors := le_csInf inhabited fun _ h => h.1
  have hp : (sInf factors)^φ ≤ sInf factors := by
    apply le_csInf inhabited
    intro K h
    have hl : sInf factors ≤ K^b := by
      by_contra! hlt
      obtain ⟨J,hj,hj'⟩ := exists_between hlt
      exact hj'.not_ge (csInf_le bounded (improve h hj))
    have hk : 0 ≤ K := zero_le_one.trans h.1
    have he := Real.rpow_le_rpow (zero_le_one.trans h1) hl goldenRatio_pos.le
    rwa [← Real.rpow_mul hk,mul_comm b,bphi,Real.rpow_one] at he
  by_contra! hne
  have hh := Real.rpow_lt_rpow_of_exponent_lt (lt_of_le_of_ne h1 (Ne.symm hne))
    one_lt_goldenRatio
  rw [Real.rpow_one] at hh
  exact hh.not_ge hp

theorem relative : Tendsto (fun n => (g n:ℝ) / F n) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    by_cases hp : 0 < l
    · have hlt : sInf factors < 1/l := by rw [best,lt_div_iff₀ hp]; linarith
      obtain ⟨K,hk,he⟩ := exists_lt_of_csInf_lt inhabited hlt
      filter_upwards [hk.2,eventually_gt_atTop 0] with n h hn
      have hfp := Fpos (show (0:ℝ) < n by exact_mod_cast hn)
      have hgp : (0:ℝ) < g n := by exact_mod_cast (basic hn).1
      rw [lt_div_iff₀ hfp]
      have he' := (lt_div_iff₀ hp).mp he
      linarith only [mul_le_mul_of_nonneg_left h.2 hp.le,mul_lt_mul_of_pos_right he' hgp]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hfp := Fpos (show (0:ℝ) < n by exact_mod_cast hn)
      have hgp : (0:ℝ) < g n := by exact_mod_cast (basic hn).1
      exact lt_of_le_of_lt (not_lt.mp hp) (div_pos hgp hfp)
  · intro u hu
    obtain ⟨K,hk,he⟩ := exists_lt_of_csInf_lt inhabited (show sInf factors < u by rwa [best])
    filter_upwards [hk.2,eventually_gt_atTop 0] with n h hn
    have hfp := Fpos (show (0:ℝ) < n by exact_mod_cast hn)
    exact lt_of_le_of_lt ((div_le_iff₀ hfp).mpr h.1) he

theorem fine : Tendsto (fun n => (g n:ℝ) / (n:ℝ)^b) atTop (𝓝 C) := by
  have hh := relative.mul_const C
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [F]
  have hc := cpos
  have hp : 0 < (n:ℝ)^b := Real.rpow_pos_of_pos (by positivity) _
  field_simp

theorem faster {u : ℕ → ℕ} (h : Tendsto (fun n => (u n:ℝ)/(n:ℝ)^b) atTop (𝓝 C))
    {p : ℝ} (hp : b < p) : Tendsto (fun n => (u n:ℝ)/(n:ℝ)^p) atTop (𝓝 0) := by
  have hz := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh := h.mul hz
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (u n:ℝ)/(n:ℝ)^b*(n:ℝ)^(-(p-b)) = _
  have hpos : 0 < (n:ℝ) := by positivity
  rw [neg_sub,Real.rpow_sub hpos]
  have h1 := Real.rpow_pos_of_pos hpos b
  have h2 := Real.rpow_pos_of_pos hpos p
  field_simp

theorem ends : Tendsto (fun n => n+a n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right n (a n)) tendsto_id

theorem remaining :
    Tendsto (fun n : ℕ => (n:ℝ)/((n+a n:ℕ):ℝ)) atTop (𝓝 1) := by
  have h := (faster fine (show b < 1 by linarith [bsmall])).comp ends
  have hh := h.const_sub 1
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change 1 - (g (n+a n):ℝ)/((n+a n:ℕ):ℝ)^(1:ℝ) = _
  rw [restore hn,Real.rpow_one,Nat.cast_add]
  have hd : (0:ℝ) < (n:ℝ)+a n := by positivity
  field_simp
  ring

/-- Removing one copy per run preserves both exponent and constant. -/
theorem A319434 : Tendsto (fun n => (a n:ℝ)/(n:ℝ)^b) atTop (𝓝 C) := by
  have hh := (fine.comp ends).div (remaining.rpow_const (p:=b) (Or.inl one_ne_zero))
    (show (1:ℝ)^b ≠ 0 by simp)
  rw [Real.one_rpow,div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (g (n+a n):ℝ)/((n+a n:ℕ):ℝ)^b / ((n:ℝ)/((n+a n:ℕ):ℝ))^b = _
  rw [restore hn,Real.div_rpow (by positivity) (by positivity)]
  have h1 : 0 < (n:ℝ)^b := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < ((n+a n:ℕ):ℝ)^b := Real.rpow_pos_of_pos (by positivity) _
  field_simp

theorem estimate_0640 :
    Tendsto (fun n => (a n:ℝ)/(n:ℝ)^(16/25:ℝ)) atTop (𝓝 0) :=
  faster A319434 bsmall

#print axioms golomb
#print axioms short_block
#print axioms shortened
#print axioms width
#print axioms restore
#print axioms inverse
#print axioms delta
#print axioms coarse
#print axioms improve
#print axioms best
#print axioms fine
#print axioms remaining
#print axioms A319434
#print axioms estimate_0640

end
end ShortRuns
end
