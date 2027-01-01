/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  First missing triangle count, following Brendan McKay's data in the
  discussion of MathOverflow 107944. Optimize the exact spectrum over
  two triangular intervals, including ties.
-/
module
public import TriangleSpectrum
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace FirstMissing
noncomputable section
open TriangleSpectrum TriangleWindow

variable {i j e w r M n k : ℕ}

theorem index_ge (h : T i ≤ w) : i ≤ index w := by
  by_contra! hn
  exact (index_bounds w).2.not_ge ((Tmono hn).trans h)

theorem index_le (h : w < T (i+1)) : index w ≤ i := by
  by_contra! hn
  exact h.not_ge ((Tmono hn).trans (index_bounds w).1)

theorem index_eq (hi : T i ≤ w) (hu : w < T (i+1)) : index w = i :=
  Nat.le_antisymm (index_le hu) (index_ge hi)

theorem index_pos (w : ℕ) : 1 ≤ index w := index_ge (by simp [T])

theorem index_rem (w : ℕ) : w - T (index w) < index w := by
  obtain ⟨lo, hi⟩ := index_bounds w
  rw [Tstep] at hi
  omega

/-- The fewest extra edges for the residual r, and the first residual
at which exactly j extra edges are needed. -/
def J (r : ℕ) := if r = 0 then 0 else index (r-1)

def L (j : ℕ) := if j = 0 then 0 else T j + 1

theorem J_le : J r ≤ j ↔ r ≤ T (j+1) := by
  by_cases hr : r = 0
  · simp [J, hr]
  rw [J, ite_eq_right hr]
  constructor
  · intro h
    have := (index_bounds (r-1)).2.trans_le (Tmono (Nat.add_le_add_right h 1))
    omega
  · intro h
    exact index_le (by omega)

theorem J_mono (h : i ≤ j) : J i ≤ J j :=
  J_le.mpr (h.trans (J_le.mp le_rfl))

theorem J_self (r : ℕ) : J r ≤ r := J_le.mpr (by rw [Tstep]; omega)

theorem L_le : L j ≤ r ↔ j ≤ J r := by
  by_cases hj : j = 0
  · simp [L, hj]
  by_cases hr : r = 0
  · simp [L, J, hr, hj]
  rw [L, ite_eq_right hj, J, ite_eq_right hr]
  constructor
  · intro h
    exact index_ge (by omega)
  · intro h
    have := (Tmono h).trans (index_bounds (r-1)).1
    omega

theorem onset (r : ℕ) : L (J r) ≤ r ∧ J (L (J r)) = J r := by
  have h : L (J r) ≤ r := L_le.mpr le_rfl
  exact ⟨h, le_antisymm (J_mono h) (L_le.mp le_rfl)⟩

/-- Exact minimum edge budget for a given correction w. -/
def cost (w : ℕ) := index w + J (w - T (index w))

theorem cost_iff : cost w ≤ e ↔ Fits e (index w) w := by
  unfold cost Fits
  have h := (J_le (r := w-T (index w)) (j := e-index w))
  omega

theorem cost_le (w : ℕ) : cost w ≤ w+1 := by
  have h : ∀ m, m ≤ T m + 1 := by
    intro m
    cases m with
    | zero => omega
    | succ m => rw [Tstep]; omega
  have := h (index w)
  have := (index_bounds w).1
  have := J_self (w - T (index w))
  unfold cost
  omega

/-- The first correction on the last plateau of a block ending at T i + r. -/
def onsetAt (i r : ℕ) := T i + L (J r)

theorem block (hr : r < i) :
    onsetAt i r ≤ T i + r ∧ cost (onsetAt i r) = i + J r := by
  obtain ⟨hl, hj⟩ := onset r
  have h : index (onsetAt i r) = i := by
    apply index_eq
    · exact Nat.le_add_right _ _
    · rw [Tstep]
      unfold onsetAt
      omega
  rw [cost, h]
  unfold onsetAt
  rw [Nat.add_sub_cancel_left, hj]
  omega

theorem in_block (hi : index w ≤ i) (hr : w - T (index w) ≤ r) :
    cost w ≤ i + J r ∧ (cost w = i + J r → onsetAt i r ≤ w) := by
  have hj := J_mono hr
  unfold cost
  refine ⟨by omega, fun he => ?_⟩
  have hi' : index w = i := by omega
  rw [hi'] at he
  have hl : L (J r) ≤ w - T i := L_le.mpr (by omega)
  have ht := (index_bounds w).1
  rw [hi'] at ht
  unfold onsetAt
  omega

#print axioms cost_iff


/-- Prefer larger costs. For equal costs prefer the earlier correction. -/
def Leads (x y : ℕ) : Prop := cost y ≤ cost x ∧ (cost y = cost x → x ≤ y)

theorem Leads.trans {x y z : ℕ} (h : Leads x y) (h' : Leads y z) : Leads x z := by
  unfold Leads at *
  omega

def prefer (x y : ℕ) := if cost y ≤ cost x then x else y

theorem prefer_both {x y : ℕ} (h : x ≤ y) :
    x ≤ prefer x y ∧ prefer x y ≤ y ∧ Leads (prefer x y) x ∧ Leads (prefer x y) y := by
  unfold prefer Leads
  split <;> omega

/-- Only the final complete block and the last (possibly partial) block matter. -/
def peakAt (a r : ℕ) := prefer (onsetAt (a-1) (a-2)) (onsetAt a r)

def peak (M : ℕ) := peakAt (index (M-1)) ((M-1)-T (index (M-1)))

theorem peakAt_spec {a r : ℕ} (ha : 2 ≤ a) (hr : r < a) :
    peakAt a r ≤ T a+r ∧
    max (a-1+J (a-2)) (a+J r) = cost (peakAt a r) ∧
    ∀ w ≤ T a+r, Leads (peakAt a r) w := by
  obtain ⟨hle, hcost⟩ := block (show a-2 < a-1 by omega)
  obtain ⟨hle', hcost'⟩ := block hr
  have ht : T a = T (a-1) + (a-1) := by rw [← Tstep, show a-1+1 = a by omega]
  have hsep : onsetAt (a-1) (a-2) ≤ onsetAt a r := by
    have : T a ≤ onsetAt a r := Nat.le_add_right _ _
    omega
  obtain ⟨_, hup, left, right⟩ := prefer_both hsep
  unfold peakAt
  refine ⟨hup.trans hle', ?_, fun w hw => ?_⟩
  · unfold prefer
    split <;> omega
  · by_cases h : w < T a
    · apply left.trans
      unfold Leads
      rw [hcost]
      have hi := index_le (i := a-1) (by rw [show a-1+1 = a by omega]; exact h)
      exact in_block hi (by have := index_rem w; omega)
    · apply right.trans
      unfold Leads
      rw [hcost']
      have hi : index w = a := index_eq (by omega) (by rw [Tstep]; omega)
      exact in_block hi.le (by rw [hi]; omega)

theorem last_index (h : 2 ≤ M) : 2 ≤ index (M-1) :=
  index_ge (by rw [show T 2 = 1 by rfl]; omega)

theorem peak_spec (h : 2 ≤ M) :
    peak M < M ∧ 2 ≤ cost (peak M) ∧ ∀ w < M, Leads (peak M) w := by
  have ha := last_index h
  have hs := peakAt_spec ha (index_rem (M-1))
  rw [Nat.add_sub_of_le (index_bounds (M-1)).1] at hs
  obtain ⟨h1,h2,h3⟩ := hs
  unfold peak
  exact ⟨by omega, by omega, fun w hw => h3 w (by omega)⟩

/-- Two short bounds on the peak cost. -/
theorem peak_cost (h : 2 ≤ M) :
    let a := index (M-1)
    a-1 + J (a-2) ≤ cost (peak M) ∧ cost (peak M) ≤ a + J (a-1) := by
  let a := index (M-1)
  let r := M-1-T a
  have ha := last_index h
  have hr : r < a := index_rem (M-1)
  have hs := (peakAt_spec (a := a) ha hr).2.1
  have h1 : J (a-2) ≤ J (a-1) := J_mono (by omega)
  have h2 : J r ≤ J (a-1) := J_mono (by omega)
  change a-1 + J (a-2) ≤ cost (peakAt a r) ∧ cost (peakAt a r) ≤ a + J (a-1)
  rw [← hs]
  omega

#print axioms peak_spec


/-- A deficit has a unique representation eM−w with 0 ≤ w < M. -/
theorem budget_unique {D e' w' : ℕ} (hw : w < M) (hw' : w' < M)
    (h : D+w = e*M) (h' : D+w' = e'*M) : e = e' ∧ w = w' := by
  have he : e = e' := by
    rcases lt_trichotomy e e' with hl | he | hg
    · have := Nat.mul_le_mul_right M (show e+1 ≤ e' from hl)
      rw [add_mul, one_mul] at this
      omega
    · exact he
    · have := Nat.mul_le_mul_right M (show e'+1 ≤ e from hg)
      rw [add_mul, one_mul] at this
      omega
  subst e'
  omega

theorem cost_test {D : ℕ} (hn : 3 ≤ n) (hD : 0 < D) (hk : k+D = n.choose 3)
    (hw : w < n-2) (h : D+w = e*(n-2)) : Realizes n k ↔ cost w ≤ e := by
  obtain ⟨he, hz, hw'⟩ := budget_spec hn hD
  obtain ⟨rfl, rfl⟩ := budget_unique hw' hw hz h
  rw [cost_iff]
  constructor
  · intro ha
    obtain ⟨G, hG⟩ := realizes_iff.mp ha
    have ht := tri G (Finset.range n)
    rw [Finset.card_range, hG] at ht
    have hZ : Z G (Finset.range n) = D := by omega
    apply necessity (G := G) (s := Finset.range n) he _ _ (index_bounds _).1 (index_bounds _).2
    · rw [Finset.card_range, hZ]
      exact hz
    · rwa [Finset.card_range]
  · intro hf
    apply (support n k).mpr
    rw [show n.choose 3 - k = D by omega]
    exact ⟨by omega, .inr (.inr hf)⟩

/-- Largest deficit giving a missing count, with M = n−2. -/
def delta (M : ℕ) := (cost (peak M)-1) * M - peak M

theorem delta_spec (h : 2 ≤ M) :
    0 < delta M ∧ delta M + peak M = (cost (peak M)-1)*M ∧ delta M ≤ M*M := by
  obtain ⟨hw, hc, _⟩ := peak_spec h
  have hu := cost_le (peak M)
  have h1 := Nat.mul_le_mul_right M (show 1 ≤ cost (peak M)-1 by omega)
  rw [one_mul] at h1
  have h2 := Nat.mul_le_mul_right M (show cost (peak M)-1 ≤ M by omega)
  unfold delta
  omega

theorem delta_max {D : ℕ} (hm : 2 ≤ M) (hw : w < M)
    (he : e < cost w) (hd : D+w = e*M) : D ≤ delta M := by
  obtain ⟨hp, _, hlead⟩ := peak_spec hm
  obtain ⟨hc, ht⟩ := hlead w hw
  have h := (delta_spec hm).2.1
  rcases hc.eq_or_lt with hl | hl
  · have := ht hl
    have := Nat.mul_le_mul_right M (show e ≤ cost (peak M)-1 by omega)
    omega
  · have := Nat.mul_le_mul_right M (show e+1 ≤ cost (peak M)-1 by omega)
    rw [add_mul, one_mul] at this
    omega

/-- First unavailable count on n vertices. -/
def first (n : ℕ) := n.choose 3 - delta (n-2)

theorem first_spec (hn : 4 ≤ n) :
    ¬ Realizes n (first n) ∧ ∀ k < first n, Realizes n k := by
  have hm : 2 ≤ n-2 := by omega
  obtain ⟨hD, hz, hmax⟩ := delta_spec hm
  obtain ⟨hw, hc, _⟩ := peak_spec hm
  have ht := two_steps (n-2)
  rw [show n-2+2 = n by omega] at ht
  have hf : first n + delta (n-2) = n.choose 3 := by unfold first; omega
  constructor
  · rw [cost_test (by omega) hD hf hw hz]
    omega
  · intro k hk
    let D := n.choose 3 - k
    have hD' : 0 < D := by dsimp [D]; omega
    obtain ⟨_, hz', hw'⟩ := budget_spec (show 3 ≤ n by omega) hD'
    rw [cost_test (by omega) hD' (by dsimp [D]; omega) hw' hz']
    by_contra! h
    have := delta_max hm hw' h hz'
    dsimp [D] at this
    omega

#print axioms cost_test
#print axioms first_spec


/-- Write the peak cost as a+l. The final, incomplete block supplies
the lower bound a even when its only residual is zero. -/
theorem cost_components (h : 2 ≤ M) :
    ∃ a l : ℕ, a = index (M-1) ∧ 2 ≤ a ∧ cost (peak M) = a+l ∧
    T a < M ∧ M ≤ T (a+1) ∧ a ≤ T (l+2)+2 ∧
    T l + 1 ≤ a-1 ∧ (l=0 → M = T a+1) := by
  let a := index (M-1)
  let r := M-1-T a
  have ha : 2 ≤ a := last_index h
  have hr : r < a := index_rem (M-1)
  have hc : max (a-1+J (a-2)) (a+J r) = cost (peak M) := (peakAt_spec ha hr).2.1
  obtain ⟨lo, hi⟩ := (show T a ≤ M-1 ∧ M-1 < T (a+1) from index_bounds _)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show a ≤ cost (peak M) by omega)
  have hb := J_le.mp (show J (a-2) ≤ l+1 by omega)
  change a-2 ≤ T (l+2) at hb
  have hr' := J_mono (show r ≤ a-1 by omega)
  have ha' := J_mono (show a-2 ≤ a-1 by omega)
  have hu := L_le.mpr (show l ≤ J (a-1) by omega)
  refine ⟨a, l, rfl, ha, hl, by omega, by omega, by omega, ?_, ?_⟩
  · by_cases h0 : l = 0
    · rw [h0, show T 0 = 0 by rfl]
      omega
    · rwa [L, ite_eq_right h0] at hu
  · intro h0
    have hJ := J_le.mp (show J r ≤ 0 by omega)
    rw [show T (0+1) = 0 by rfl] at hJ
    dsimp [r] at hJ
    omega

theorem parameters (h : 2 ≤ M) :
    ∃ a l : ℕ, 2 ≤ a ∧ cost (peak M) = a+l ∧
      a*a+2 ≤ 2*M+a ∧ 2*M ≤ a*a+a ∧ 2*a ≤ l*l+3*l+6 ∧
      l*l+4 ≤ 2*a+l ∧ (l=0 → 2*M ≤ a*a) := by
  obtain ⟨a,l,_,ha,hc,h1,h2,h3,h4,h5⟩ := cost_components h
  refine ⟨a, l, ha, hc, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [twice_pairs a]
  · linarith [twice_pairs (a+1)]
  · linarith [twice_pairs (l+2)]
  · have he : a-1+1 = a := by omega
    linarith [twice_pairs l]
  · intro h0
    linarith [h5 h0, twice_pairs a]



/-- Two nested square roots capture both leading terms. -/
def scale (M : ℕ) : ℝ := Real.sqrt (2*(M : ℝ)) + Real.sqrt (2*Real.sqrt (2*(M : ℝ)))

theorem root_bounds (h : 2 ≤ M) :
    scale M ≤ (cost (peak M) : ℝ) + 3 ∧ (cost (peak M) : ℝ) ≤ scale M + 1 := by
  obtain ⟨a,l,ha,hc,h1,h2,h3,h4,h5⟩ := parameters h
  let s := Real.sqrt (2*(M : ℝ))
  let t := Real.sqrt (2*s)
  have hm : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs2 : s^2 = 2*(M : ℝ) := Real.sq_sqrt (by linarith)
  have ht2 : t^2 = 2*s := Real.sq_sqrt (by linarith)
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hl' : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
  have h1' : (a : ℝ)*a+2 ≤ 2*M+a := by exact_mod_cast h1
  have h2' : 2*(M : ℝ) ≤ (a : ℝ)*a+a := by exact_mod_cast h2
  have h3' : 2*(a : ℝ) ≤ (l : ℝ)*l+3*l+6 := by exact_mod_cast h3
  have h4' : (l : ℝ)*l+4 ≤ 2*(a : ℝ)+l := by exact_mod_cast h4
  have au : (a : ℝ)-1/2 ≤ s := by
    apply (sq_le_sq₀ (by linarith) hs).mp
    linarith
  have al : s ≤ (a : ℝ)+1/2 := by
    apply (sq_le_sq₀ hs (by linarith)).mp
    linarith
  have tu : (l : ℝ)-1/2 ≤ t := by
    rcases le_total ((l : ℝ)-1/2) 0 with hh | hh
    · exact hh.trans ht
    · apply (sq_le_sq₀ hh ht).mp
      linarith
  have tl : t ≤ (l : ℝ)+5/2 := by
    apply (sq_le_sq₀ ht (by linarith)).mp
    by_cases hl : l = 0
    · have h5' : 2*(M : ℝ) ≤ (a : ℝ)*a := by exact_mod_cast h5 hl
      have hh : s ≤ (a : ℝ) := (sq_le_sq₀ hs (by linarith)).mp (by linarith)
      have hz : (l : ℝ) = 0 := by exact_mod_cast hl
      rw [hz] at h3' ⊢
      linarith
    · have : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
      linarith
  rw [hc, Nat.cast_add]
  change s+t ≤ (a : ℝ)+l+3 ∧ (a : ℝ)+l ≤ s+t+1
  constructor <;> linarith

/-- Explicit uniform linear error in the two-term expansion. -/
theorem two_term (h : 2 ≤ M) :
    (scale M - 5) * M < (delta M : ℝ) ∧ (delta M : ℝ) ≤ scale M * M := by
  obtain ⟨hl,hu⟩ := root_bounds h
  have hp : (peak M : ℝ) < (M : ℝ) := by exact_mod_cast (peak_spec h).1
  have hm : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have h0 : 0 ≤ (peak M : ℝ) := Nat.cast_nonneg _
  have hi := (delta_spec h).2.1
  have hc := (peak_spec h).2.1
  have he : delta M + peak M + M = cost (peak M)*M := by
    rw [hi, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have he' : (delta M : ℝ) + peak M + M = (cost (peak M) : ℝ)*M := by exact_mod_cast he
  constructor
  · linarith only [he', hp, mul_le_mul_of_nonneg_right hl hm]
  · linarith only [he', h0, mul_le_mul_of_nonneg_right hu hm]

#print axioms two_term


open Filter Topology

/-- The tentative quadratic scale suggested by small orders is transient. -/
theorem subquadratic :
    Tendsto (fun n : ℕ => (delta (n-2) : ℝ) / (n : ℝ)^2) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt (8/ε^2)
  refine ⟨N+4, fun n hn => ?_⟩
  let M := n-2
  have hm : 2 ≤ M := by dsimp [M]; omega
  have hem : 8/ε^2 < (M : ℝ) :=
    lt_trans hN (by exact_mod_cast (show N < M by dsimp [M]; omega))
  have hM : 2 ≤ (M : ℝ) := by exact_mod_cast hm
  have hM0 : 0 < (M : ℝ) := by linarith
  have hN0 : (M : ℝ) ≤ n := by exact_mod_cast (show M ≤ n by dsimp [M]; omega)
  have hn0 : 0 < (n : ℝ) := hM0.trans_le hN0
  let s := Real.sqrt (2*(M : ℝ))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 2*(M : ℝ) := Real.sq_sqrt (by linarith)
  have hs1 : 2 ≤ s := (sq_le_sq₀ (by norm_num) hs).mp (by linarith)
  have ht : Real.sqrt (2*s) ≤ s :=
    Real.sqrt_le_iff.mpr ⟨hs, by nlinarith⟩
  have hlim : 2*s < ε*M := by
    apply (sq_lt_sq₀ (by linarith) (mul_pos hε hM0).le).mp
    have hh := (div_lt_iff₀ (pow_pos hε 2)).mp hem
    linarith only [hs2, mul_lt_mul_of_pos_right hh hM0]
  have hp : scale M < ε*M := by
    change s + Real.sqrt (2*s) < ε*M
    linarith
  change dist ((delta M : ℝ) / (n : ℝ)^2) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
  apply (div_lt_iff₀ (pow_pos hn0 2)).mpr
  calc
    _ ≤ scale M * M := (two_term hm).2
    _ < ε*M*M := mul_lt_mul_of_pos_right hp hM0
    _ = ε*(M:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hM0.le hn0.le).mpr hN0) hε.le

#print axioms subquadratic

end
end FirstMissing
end
