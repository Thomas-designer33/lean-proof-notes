/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A leading constant for Wagner Martins's A364090.
  Weighted differences squeeze the relative increments. A second
  contraction then identifies the leading term, including its constant.
-/
module
public import MartinsGrowth
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace MartinsAsymptotic
open MartinsGrowth Filter
open scoped Topology goldenRatio
noncomputable section

/-- All sufficiently late terms belong to every open enlargement of [a,b]. -/
def Trap (f : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∀ l < a, ∀ h > b, ∀ᶠ n in atTop, l ≤ f n ∧ f n ≤ h

variable {f g x y : ℕ → ℝ} {a₀ b c d : ℝ}

theorem Trap.of_le (h : ∀ n, a₀ ≤ f n ∧ f n ≤ b) : Trap f a₀ b := by
  intro l ll u uu
  exact Eventually.of_forall fun n => ⟨ll.le.trans (h n).1, (h n).2.trans uu.le⟩

theorem Trap.comp {r : ℕ → ℕ} (h : Trap f a₀ b) (hr : Tendsto r atTop atTop) :
    Trap (fun n => f (r n)) a₀ b :=
  fun l hl u hu => hr.eventually (h l hl u hu)

theorem Trap.congr (h : Trap f a₀ b) (eq : f =ᶠ[atTop] g) : Trap g a₀ b := by
  intro l hl u hu
  filter_upwards [h l hl u hu,eq] with n hn he
  rwa [← he]

/-- Stabilizing affine reweighting of an interval. -/
theorem Trap.affine (h : Trap f a₀ b) (hx : Tendsto x atTop (𝓝 c)) (hc : 0 < c)
    (hy : Tendsto y atTop (𝓝 d)) :
    Trap (fun n => f n * x n + y n) (a₀*c+d) (b*c+d) := by
  intro l hl u hu
  have l' : (l-d)/c < a₀ := (div_lt_iff₀ hc).mpr (by linarith)
  have u' : b < (u-d)/c := (lt_div_iff₀ hc).mpr (by linarith)
  obtain ⟨p,hp,hpa⟩ := exists_between l'
  obtain ⟨q,hbq,hq⟩ := exists_between u'
  have t : l < p*c+d := by linarith [(div_lt_iff₀ hc).mp hp]
  have s : q*c+d < u := by linarith [(lt_div_iff₀ hc).mp hq]
  filter_upwards [h p hpa q hbq, hx.eventually (lt_mem_nhds hc),
    ((hx.const_mul p).add hy).eventually (lt_mem_nhds t),
    ((hx.const_mul q).add hy).eventually (gt_mem_nhds s)] with n hn hn0 h1 h2
  change 0 < x n at hn0
  change l < p*x n+y n at h1
  change q*x n+y n < u at h2
  exact ⟨h1.le.trans (by gcongr; exact hn.1), le_trans (by gcongr; exact hn.2) h2.le⟩

private theorem quotient_below {l a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : l < a / b) : ∃ p q, p < a ∧ b < q ∧ 0 < p ∧ l*q < p := by
  obtain ⟨p,hp,hpa⟩ := exists_between (show max 0 (l*b) < a from
    max_lt ha ((lt_div_iff₀ hb).mp h))
  have ht : Tendsto (fun z : ℝ => l*z) (𝓝[>] b) (𝓝 (l*b)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  have hi : ∀ᶠ z : ℝ in 𝓝[>] b, b < z := self_mem_nhdsWithin
  obtain ⟨q,hq,hs⟩ := (hi.and
    (ht.eventually (gt_mem_nhds (lt_of_le_of_lt (le_max_right _ _) hp)))).exists
  exact ⟨p,q,hpa,hq,lt_of_le_of_lt (le_max_left _ _) hp,hs⟩

theorem Trap.div (hf : Trap f a₀ b) (hg : Trap g c d)
    (ha : 0 < a₀) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Trap (fun n => f n / g n) (a₀ / d) (b / c) := by
  intro l hl u hu
  obtain ⟨p,q,hpa,hdq,hp,h⟩ := quotient_below ha hd hl
  have up : 0 < u := (div_pos hb hc).trans hu
  obtain ⟨s, hs, hsc⟩ := exists_between ((div_lt_iff₀ hc).mp hu |>
    fun e => (div_lt_iff₀ up).mpr (show b < c*u by linarith))
  have hsp := (div_pos hb up).trans hs
  have hb' : b < u*s := by linarith [(div_lt_iff₀ up).mp hs]
  filter_upwards [hf p hpa (u*s) hb',hg s hsc q hdq] with n h1 h2
  have gn := hsp.trans_le h2.1
  refine ⟨(le_div_iff₀ gn).mpr ?_, (div_le_iff₀ gn).mpr ?_⟩
  · by_cases t : 0 ≤ l
    · exact (mul_le_mul_of_nonneg_left h2.2 t).trans (h.le.trans h1.1)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge t) gn.le).trans (hp.le.trans h1.1)
  · exact h1.2.trans (mul_le_mul_of_nonneg_left h2.1 up.le)

/-- An eventual lower bound for the ratios of differences passes to the
    ratio of totals, allowing an arbitrarily small loss. -/
private theorem sweep {l p : ℝ} (hl : l < p) (hx : Tendsto x atTop atTop)
    (step : ∀ᶠ n in atTop, p * (x (n+1) - x n) ≤ y (n+1) - y n) :
    ∀ᶠ n in atTop, l * x n ≤ y n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 step
  have bound (m : ℕ) (hm : N ≤ m) : p * x m - y m ≤ p * x N - y N := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => linarith only [hN m hm, ih]
  filter_upwards [eventually_ge_atTop N, hx.eventually (eventually_ge_atTop
    ((p * x N - y N) / (p-l)))] with m hm h
  linarith only [bound m hm,(div_le_iff₀ (sub_pos.mpr hl)).mp h]

theorem Trap.average (h : Trap f a₀ b) (hx : Tendsto x atTop atTop) (mono : Monotone x)
    (step : ∀ᶠ n in atTop, y (n+1) - y n = f n * (x (n+1) - x n)) :
    Trap (fun n => y n / x n) a₀ b := by
  intro l hl u hu
  obtain ⟨p,lp,pa⟩ := exists_between hl
  obtain ⟨q,bq,qu⟩ := exists_between hu
  have e := h p pa q bq
  have h₁ : ∀ᶠ n in atTop, l*x n ≤ y n := by
    apply sweep lp hx
    filter_upwards [step,e] with n hn hne
    rw [hn]
    exact mul_le_mul_of_nonneg_right hne.1 (sub_nonneg.mpr (mono (Nat.le_succ n)))
  have h₂ : ∀ᶠ n in atTop, -u*x n ≤ -y n := by
    apply sweep (y := fun n => -y n) (neg_lt_neg qu) hx
    filter_upwards [step,e] with n hn hne
    have hle := mul_le_mul_of_nonneg_right hne.2 (sub_nonneg.mpr (mono (Nat.le_succ n)))
    linarith only [hn,hle]
  filter_upwards [h₁,h₂,hx.eventually (eventually_gt_atTop 0)] with n lo hi hp
  exact ⟨(le_div_iff₀ hp).mpr lo,(div_le_iff₀ hp).mpr (by linarith only [hi])⟩

theorem Trap.limit (h : Trap f b b) : Tendsto f atTop (𝓝 b) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨p,lp,pb⟩ := exists_between hl
    filter_upwards [h p pb (b+1) (by linarith)] with n hn
    exact lp.trans_le hn.1
  · intro u hu
    obtain ⟨p,bp,pu⟩ := exists_between hu
    filter_upwards [h (b-1) (by linarith) p bp] with n hn
    exact hn.2.trans_lt pu

private theorem shrink (ha : 1 ≤ a₀) (hb : a₀ ≤ b) :
    (1 + b / (1+a₀)) - (1 + a₀ / (1+b)) ≤ 3/4 * (b-a₀) := by
  have p : 0 < 1+a₀ := by linarith
  have q : 0 < 1+b := by linarith
  have h : 0 ≤ 3*a₀*b-a₀-b-1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (ha.trans hb)), ha, hb]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hb) h]

private theorem phi_fixed : 1 + φ / (1 + φ) = φ := by
  have h : φ / (1 + φ) = φ - 1 := by
    apply (div_eq_iff (by linarith [Real.goldenRatio_pos])).mpr
    linarith only [Real.goldenRatio_sq]
  rw [h]
  ring

/-- An interval [a,b] containing φ is replaced by
    [1 + a/(1+b), 1 + b/(1+a)]. Its width contracts by at least a quarter. -/
private theorem trap_phi (M : ℝ) (init : Trap f 1 M) (hM : φ ≤ M)
    (step : ∀ l r : ℝ, 1 ≤ l → l ≤ r → Trap f l r →
      Trap f (1+l/(1+r)) (1+r/(1+l))) : Tendsto f atTop (𝓝 φ) := by
  have iter (n : ℕ) : ∃ l r, 1 ≤ l ∧ l ≤ φ ∧ φ ≤ r ∧ Trap f l r ∧
      r-l ≤ (3/4)^n * (M-1) := by
    induction n with
    | zero => exact ⟨1,M,le_rfl,Real.one_lt_goldenRatio.le,hM,init,by simp⟩
    | succ n ih =>
      obtain ⟨l,r,hl,hp,hq,t,w⟩ := ih
      have hr := hp.trans hq
      have hphi := Real.goldenRatio_pos
      have p : 0 < l := by linarith
      have q : 0 < r := by linarith
      refine ⟨_,_, ?_,?_,?_,step l r hl hr t,?_⟩
      · exact le_add_of_nonneg_right (by positivity)
      · calc
          _ ≤ 1 + φ / (1 + φ) := by gcongr
          _ = _ := phi_fixed
      · calc
          φ = 1 + φ / (1 + φ) := phi_fixed.symm
          _ ≤ _ := by gcongr
      · rw [pow_succ',mul_assoc]
        exact (shrink hl hr).trans (mul_le_mul_of_nonneg_left w (by norm_num))
  have lim : Tendsto (fun n : ℕ => (3/4:ℝ)^n * (M-1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3/4:ℝ))
      (by norm_num) (by norm_num)).mul_const (M-1)
  apply Trap.limit
  intro l hl u hu
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds
    (show 0 < min (φ-l) (u-φ) from lt_min (by linarith) (by linarith)))).exists
  obtain ⟨p,q,_,pφ,φq,h,w⟩ := iter n
  obtain ⟨d,e⟩ := lt_min_iff.mp hn
  exact h l (by linarith) u (by linarith)

/-- Real-valued terms, positions and block totals. -/
def A (n : ℕ) : ℝ := u n
def P (n : ℕ) : ℝ := ↑(n + 1 : ℕ)
def H (k : ℕ) : ℝ := 2 + (S k : ℝ)
def B (k : ℕ) : ℝ := 1 + (T k : ℝ)

@[simp] theorem p_succ (n : ℕ) : P (n+1) = P n + 1 := by simp [P]
theorem h_succ (k : ℕ) : H (k+1) = H k + A k := by simp [H,A,S_next,add_assoc]
theorem b_succ (k : ℕ) : B (k+1) = B k + A k ^ 2 := by simp [B,A,T_next,add_assoc]

theorem a_one (n : ℕ) : 1 ≤ A n := by unfold A; exact_mod_cast one_le n
theorem ap (n : ℕ) : 0 < A n := zero_lt_one.trans_le (a_one n)
theorem pp (n : ℕ) : 0 < P n := by unfold P; positivity
theorem hp (n : ℕ) : 0 < H n := by unfold H; positivity
theorem bp (n : ℕ) : 0 < B n := by unfold B; positivity

theorem h_mono : Monotone H := by
  apply monotone_nat_of_le_succ
  intro n
  rw [h_succ]
  exact le_add_of_nonneg_right (ap n).le

theorem b_mono : Monotone B := by
  apply monotone_nat_of_le_succ
  intro n
  rw [b_succ]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem p_top : Tendsto P atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  unfold P
  exact_mod_cast Nat.le_succ n

theorem h_top : Tendsto H atTop atTop := by
  apply tendsto_atTop_mono _ p_top
  intro n
  induction n with
  | zero => norm_num [P,H,S]
  | succ n ih => rw [h_succ,p_succ]; exact add_le_add ih (a_one _)

theorem b_top : Tendsto B atTop atTop := by
  apply tendsto_atTop_mono _ p_top
  intro n
  induction n with
  | zero => norm_num [P,B,T]
  | succ n ih =>
    rw [b_succ,p_succ]
    exact add_le_add ih (one_le_pow₀ (a_one _))

theorem pos_block (n : ℕ) (hn : 0 < n) :
    ∃ r : ℝ, 0 ≤ r ∧ r < A (idx n) ∧ P n = H (idx n) + r ∧
      A n = B (idx n) + r * A (idx n) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨h,e,w⟩ := cursor_spec n
    rw [idx]
    refine ⟨↑(cursor n).used, Nat.cast_nonneg _, ?_, ?_, ?_⟩
    · unfold A
      exact_mod_cast h
    · unfold P H
      exact_mod_cast (show n+1+1 = 2 + S (cursor n).k + (cursor n).used by omega)
    · unfold A B
      exact_mod_cast w

theorem idx_top : Tendsto idx atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_gt_atTop 0, p_top.eventually (eventually_ge_atTop (H k))] with n hn h
  obtain ⟨r, _, hr, e, _⟩ := pos_block n hn
  by_contra hc
  have v := h_mono (show idx n + 1 ≤ k by omega)
  rw [h_succ] at v
  linarith

/-- E is the relative increment. V and W compare two pairs of block totals. -/
def E (n : ℕ) := P n * A (idx n) / A n
def V (n : ℕ) := P n * A n / H (n+1)
def W (n : ℕ) := H n * A n / B n

theorem a_succ (n : ℕ) (hn : 0 < n) : A (n+1) = A n + A (idx n) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold A
    rw [idx, u, Nat.cast_add]

theorem ep (n : ℕ) : 0 < E n := div_pos (mul_pos (pp _) (ap _)) (ap _)
theorem vp (n : ℕ) : 0 < V n := div_pos (mul_pos (pp _) (ap _)) (hp _)

theorem e_one (n : ℕ) : 1 ≤ E n := by
  rw [E,le_div_iff₀ (ap _),one_mul]
  unfold A P
  exact_mod_cast term_le n

private theorem log_e (n : ℕ) : Real.log (E n) = X n + Y (idx n) - Y n := by
  rw [E, Real.log_div (mul_pos (pp _) (ap _)).ne' (ap _).ne',
    Real.log_mul (pp _).ne' (ap _).ne']
  rfl

theorem e_bound (n : ℕ) : E n ≤ Real.exp (50 * L 2) := by
  rw [← Real.log_le_log_iff (ep n) (Real.exp_pos _),Real.log_exp,log_e]
  have h := mul_le_mul_of_nonneg_left (idx_log n) Real.goldenRatio_pos.le
  have t : φ * β = φ - 1 := by unfold β; linarith only [Real.goldenRatio_sq]
  rw [mul_add, ← mul_assoc, t] at h
  linarith only [h,log_lower n, log_upper (idx n),
    mul_le_mul_of_nonneg_right Real.goldenRatio_lt_two.le
      (show 0 ≤ L 2 from Real.log_natCast_nonneg _)]


private theorem initial : Trap E 1 (Real.exp (50*L 2) + 2) :=
  Trap.of_le (fun n => ⟨e_one n, (e_bound n).trans (by linarith)⟩)

private theorem small_div {q z : ℕ → ℝ} {l r : ℝ} (h : Trap q l r)
    (hq : ∀ n, 0 ≤ q n) (hz : Tendsto z atTop atTop) :
    Tendsto (fun n => q n / z n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := r+1)).div_atTop hz) ?_ ?_
  · filter_upwards [hz.eventually (eventually_gt_atTop 0)] with n hn
    exact div_nonneg (hq n) hn.le
  · filter_upwards [hz.eventually (eventually_gt_atTop 0),h (l-1) (by linarith) (r+1)
      (by linarith)] with n hn hs
    exact div_le_div_of_nonneg_right hs.2 hn.le

theorem slow_ratio : Tendsto (fun n => A n / A (n+1)) atTop (𝓝 1) := by
  have h := small_div initial (fun n => (ep n).le) p_top
  have ht : Tendsto (fun n => (1:ℝ)/(E n / P n + 1)) atTop (𝓝 1) := by
    simpa only [one_div, zero_add, inv_one, Pi.inv_def] using (h.add_const 1).inv₀ (by norm_num)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hu := ap n
  have hv := pp n
  have he : E n / P n + 1 = A (n+1) / A n := by
    rw [E,a_succ _ hn]
    field_simp
    ring
  rw [he,one_div,inv_div]

private theorem v_delta (n : ℕ) (hn : 0 < n) :
    P (n+1)*A (n+1) - P n*A n =
    (E n * (A n / A (n+1)) + 1) * (H (n+1+1) - H (n+1)) := by
  rw [h_succ (n+1),add_sub_cancel_left,p_succ,E]
  have x := ap n
  have z := ap (n+1)
  field_simp
  rw [a_succ n hn]
  ring

private theorem w_delta (n : ℕ) (hn : 0 < n) :
    H (n+1)*A (n+1) - H n*A n =
    (E n / V n + 1) * (B (n+1) - B n) := by
  rw [b_succ,add_sub_cancel_left,E,V,h_succ,a_succ n hn]
  have x := ap n
  have z := pp n
  have t := hp n
  field_simp
  ring

theorem v_trap (h : Trap E a₀ b) : Trap V (1+a₀) (1+b) := by
  have h' : Trap (fun n => E n * (A n / A (n+1)) + 1) (1+a₀) (1+b) := by
    simpa only [mul_one,add_comm a₀,add_comm b] using
      h.affine slow_ratio zero_lt_one (tendsto_const_nhds (x := (1:ℝ)))
  have top : Tendsto (fun n => H (n+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => h_mono (Nat.le_succ n)) h_top
  exact h'.average (y := fun n => P n * A n) top (fun _ _ h => h_mono (Nat.succ_le_succ h))
    ((eventually_gt_atTop 0).mono v_delta)

theorem w_trap (h : Trap E a₀ b) (ha : 1 ≤ a₀) (hb : a₀ ≤ b) :
    Trap W (1+a₀/(1+b)) (1+b/(1+a₀)) := by
  have d := h.div (v_trap h) (by linarith) (by linarith) (by linarith) (by linarith)
  have ht : Trap (fun n => E n / V n + 1) (1+a₀/(1+b)) (1+b/(1+a₀)) := by
    simpa only [mul_one,add_comm (a₀/(1+b)),add_comm (b/(1+a₀))] using
      d.affine (tendsto_const_nhds (x := (1:ℝ))) zero_lt_one (tendsto_const_nhds (x := (1:ℝ)))
  exact ht.average (y := fun n => H n * A n) b_top b_mono ((eventually_gt_atTop 0).mono w_delta)

private theorem a_h (m : ℕ) : A m ≤ H m := by
  induction m with
  | zero => norm_num [A,H,S,u]
  | succ m ih =>
    rw [h_succ]
    have h : idx m ≤ m := by
      cases m with
      | zero => exact le_rfl
      | succ m => exact (idx_lt _).le
    have t : A (m+1) ≤ A m + A m := by
      unfold A
      exact_mod_cast (step m).trans (Nat.add_le_add_left (u_mono h) _)
    linarith only [t,ih]

private theorem part (n : ℕ) (hn : 0 < n) :
    H (idx n) ≤ P n ∧ P n ≤ H (idx n + 1) ∧ H (idx n + 1) ≤ 2 * P n := by
  obtain ⟨r,hr,hs,e,_⟩ := pos_block n hn
  rw [h_succ]
  have := a_h (idx n)
  constructor
  · linarith
  · constructor <;> linarith

private theorem thin : Tendsto (fun n => A (idx n) / P n) atTop (𝓝 0) := by
  have t := (small_div (v_trap initial) (fun n => (vp n).le) p_top).comp idx_top
  have h : Tendsto (fun n => 2 * (V (idx n) / P (idx n))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using t.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => (div_pos (ap _) (pp _)).le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have w := (part n hn).2.2
  have eq : V (idx n) / P (idx n) = A (idx n) / H (idx n + 1) := by
    have x := pp (idx n)
    have y := hp (idx n + 1)
    rw [V]
    field_simp
  rw [eq]
  have x := pp n
  have y := hp (idx n + 1)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left w (ap (idx n)).le]

/-- The fraction of the present value contributed by the partial block. -/
def loss (n : ℕ) := (P n - H (idx n)) / P n * E n

theorem loss_zero : Tendsto loss atTop (𝓝 0) := by
  have lim : Tendsto (fun n => A (idx n) / P n * Real.exp (50*L 2)) atTop (𝓝 0) := by
    simpa using thin.mul_const (Real.exp (50*L 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (part n hn).1) (pp n).le) (ep n).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := (part n hn).2.1
    rw [h_succ] at h
    exact mul_le_mul (div_le_div_of_nonneg_right (by linarith only [h]) (pp n).le)
      (e_bound n) (ep n).le (div_pos (ap _) (pp _)).le

theorem within_block (n : ℕ) (hn : 0 < n) :
    W (idx n) * (1 - loss n) + loss n = E n := by
  obtain ⟨r,_,_,e,a⟩ := pos_block n hn
  have p := pp n
  have b := bp (idx n)
  have t := ap n
  unfold W loss E
  field_simp
  rw [e,a]
  ring

theorem relative_increments : Tendsto E atTop (𝓝 φ) := by
  apply trap_phi _ initial (by linarith [Real.goldenRatio_lt_two, Real.exp_pos (50*L 2)])
  intro l r hl hr h
  have hx : Tendsto (fun n => 1 - loss n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub loss_zero
  have t := ((w_trap h hl hr).comp idx_top).affine hx zero_lt_one loss_zero
  simp only [mul_one,add_zero] at t
  exact t.congr ((eventually_gt_atTop 0).mono within_block)

theorem relative_mass : Tendsto V atTop (𝓝 (1+φ)) := by
  have h : Trap E φ φ := by
    intro l hl u hu
    filter_upwards [relative_increments.eventually (lt_mem_nhds hl),
      relative_increments.eventually (gt_mem_nhds hu)] with n a b
    exact ⟨a.le,b.le⟩
  exact (v_trap h).limit


/-- Relative mass at the actual position in the block. -/
def D (n : ℕ) := P (idx n) * A (idx n) / P n

private theorem at_block : Tendsto (fun n => H (idx n+1) / P n) atTop (𝓝 1) := by
  have h : Tendsto (fun n => A (idx n) / P n + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using thin.add_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (pp _),one_mul]
    exact (part n hn).2.1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (pp _), add_mul, div_mul_cancel₀ _ (pp _).ne', one_mul,h_succ]
    linarith only [(part n hn).1]

theorem position_limit : Tendsto D atTop (𝓝 (1+φ)) := by
  have h := (relative_mass.comp idx_top).mul at_block
  rw [mul_one] at h
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  change V (idx n) * (H (idx n+1) / P n) = D n
  rw [V,D,div_mul_div_cancel₀ (hp _).ne']

private theorem log_d (n : ℕ) : Real.log (D n) = X (idx n) + Y (idx n) - X n := by
  rw [D, Real.log_div (mul_pos (pp _) (ap _)).ne' (pp _).ne',
    Real.log_mul (pp _).ne' (ap _).ne']
  rfl

/-- Centering cancels the constant term in the logarithmic recursion. -/
def Z (n : ℕ) := Y n - φ * X n - β * Real.log φ
def err (n : ℕ) := (φ-1) * Real.log (D n) - Real.log (E n) + (β-1) * (β * Real.log φ)

theorem noise : Tendsto err atTop (𝓝 0) := by
  have h := (((position_limit.log (by linarith [Real.goldenRatio_pos])).const_mul (φ-1)).sub
    (relative_increments.log Real.goldenRatio_pos.ne')).add_const ((β-1)*(β*Real.log φ))
  have dl : Real.log (1+φ) = 2 * Real.log φ := by
    rw [show 1+φ=φ^2 by linarith [Real.goldenRatio_sq], Real.log_pow]
    norm_num
  have eq : (φ-1)*Real.log (1+φ) - Real.log φ + (β-1)*(β*Real.log φ) = 0 := by
    rw [dl]
    unfold β
    linarith only [congrArg (· * Real.log φ) Real.goldenRatio_sq]
  rw [eq] at h
  exact h

theorem phase (n : ℕ) : Z (idx n) * β + err n = Z n := by
  unfold Z err
  rw [log_d,log_e]
  unfold β
  linarith only [congrArg (· * X (idx n)) Real.goldenRatio_sq]


theorem centered_limit : Tendsto Z atTop (𝓝 0) := by
  let M := 26 * L 2 + |β * Real.log φ|
  have hp₀ : 0 < β := sub_pos.mpr Real.goldenRatio_lt_two
  have hq : β < 1 := by unfold β; linarith [Real.one_lt_goldenRatio]
  have iter : ∀ j : ℕ, Trap Z (-(M * β^j)) (M * β^j) := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, mul_one]
      apply Trap.of_le
      intro n
      unfold Z M
      have h := neg_le_abs (β * Real.log φ)
      have h' := le_abs_self (β * Real.log φ)
      constructor <;> linarith only [log_lower n, log_upper n, h, h',
        (show 0 ≤ L 2 from Real.log_natCast_nonneg _)]
    | succ j ih =>
      have ht := ((ih.comp idx_top).affine (tendsto_const_nhds (x := β))
        hp₀ noise).congr (Eventually.of_forall phase)
      simpa only [add_zero, neg_mul, pow_succ, mul_assoc] using ht
  have lim : Tendsto (fun j : ℕ => M * β^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp₀.le hq).const_mul M
  apply Trap.limit
  intro l hl u hu
  obtain ⟨j,hj⟩ := (lim.eventually
    (gt_mem_nhds (show 0 < min (-l) u from lt_min (neg_pos.mpr hl) hu))).exists
  change M * β^j < min (-l) u at hj
  exact iter j l (by linarith [(lt_min_iff.mp hj).1]) u (lt_min_iff.mp hj).2

theorem power_ratio : Tendsto (fun n => A n / (P n)^φ) atTop (𝓝 (φ^β)) := by
  have t := (centered_limit.add_const (β * Real.log φ)).rexp
  rw [zero_add,mul_comm β,← Real.rpow_def_of_pos Real.goldenRatio_pos] at t
  apply t.congr'
  refine Eventually.of_forall fun n => ?_
  have eq : Z n + β * Real.log φ = Real.log (A n) - Real.log (P n) * φ := by
    change Y n - φ * X n - β * Real.log φ + β * Real.log φ = Y n - X n * φ
    ring
  change Real.exp (Z n + Real.log φ * β) = A n / (P n)^φ
  rw [mul_comm (Real.log φ) β,eq,Real.exp_sub,Real.exp_log (ap _), Real.rpow_def_of_pos (pp _)]

/-- The sharp asymptotic equivalent in the one-based indexing of A364090. -/
theorem martins_asymptotic :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)^φ) atTop (𝓝 (φ^((2:ℝ)-φ))) := by
  have sh : Tendsto (fun n : ℕ => n-1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    omega
  apply (power_ratio.comp sh).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_def, a, A, P, Nat.sub_add_cancel hn]

#print axioms relative_increments
#print axioms relative_mass
#print axioms position_limit
#print axioms phase
#print axioms centered_limit
#print axioms martins_asymptotic

end
end MartinsAsymptotic
end
