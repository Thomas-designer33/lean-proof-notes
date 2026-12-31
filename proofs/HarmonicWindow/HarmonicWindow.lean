/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A227586. A window of harmonic sums has one or two positions,
  with both the strict and the first-crossing conventions.
-/
module
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace HarmonicWindow
open Real Filter
open scoped Topology
noncomputable section

def H (n : ℕ) : ℝ := harmonic n

theorem step (n : ℕ) : H (n+1) = H n + 1/((n:ℝ)+1) := by
  simp [H, one_div]

/-- The midpoint logarithm pays for the next reciprocal. -/
theorem midpoint (n : ℕ) :
    H (n+1) - log ((n:ℝ)+1+1/2) ≤ H n - log ((n:ℝ)+1/2) := by
  have h := le_log_one_add_of_nonneg (show 0 ≤ 1 / ((n:ℝ)+1/2) by positivity)
  have h₁ : 2 * (1 / ((n:ℝ)+1/2)) / (1 / ((n:ℝ)+1/2) + 2) = 1 / ((n:ℝ)+1) := by
    field_simp
    ring
  have h₂ : 1 + 1 / ((n:ℝ)+1/2) = ((n:ℝ)+1+1/2)/((n:ℝ)+1/2) := by
    field_simp
    ring
  rw [h₁, h₂, log_div (by positivity) (by positivity)] at h
  rw [step]
  linarith

theorem threshold : log (3/2) ≤ 1 - eulerMascheroniConstant ∧
    1 - eulerMascheroniConstant < 1/2 := by
  refine ⟨?_, by linarith [one_half_lt_eulerMascheroniConstant]⟩
  have ha : Antitone fun n : ℕ => H n - log ((n:ℝ)+1/2) := by
    apply antitone_nat_of_succ_le
    intro n
    simpa only [Nat.cast_add, Nat.cast_one] using midpoint n
  suffices h : eulerMascheroniConstant ≤ 1 - log (3/2) by linarith
  apply le_of_tendsto tendsto_eulerMascheroniSeq
  filter_upwards [eventually_ge_atTop 1] with n hn
  calc
    eulerMascheroniSeq n ≤ H n - log ((n:ℝ)+1/2) := by
      exact sub_le_sub_left (log_le_log (by positivity) (by linarith)) _
    _ ≤ H 1 - log ((1:ℕ)+1/2 : ℝ) := ha hn
    _ = _ := by norm_num [H, show (1:ℝ)+1/2=3/2 by norm_num]

def window (n k : ℕ) : ℝ := H (n+k) - H n

theorem right_step (n k : ℕ) :
    window n (k+1) = window n k + 1 / ((n:ℝ)+k+1) := by
  unfold window
  rw [← Nat.add_assoc, step, Nat.cast_add]
  ring

theorem slide (k : ℕ) : Antitone (fun n => window n k) := by
  apply antitone_nat_of_succ_le
  intro n
  change window (n+1) k ≤ window n k
  unfold window
  rw [Nat.add_right_comm n 1 k, step (n+k), step n, Nat.cast_add]
  have h : 1 / ((n:ℝ)+k+1) ≤ 1 / ((n:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  linarith

/-- At 2k the window has already closed. -/
theorem closed {k : ℕ} (hk : 0 < k) : window (2*k) k < log (3/2) := by
  have h := strictAnti_eulerMascheroniSeq' (show 2*k < 2*k+k by omega)
  simp only [eulerMascheroniSeq', show 2*k+k ≠ 0 by omega, show 2*k ≠ 0 by omega,
    ↓reduceIte] at h
  have he : (((2*k+k:ℕ):ℝ) / (↑(2*k:ℕ) : ℝ)) = 3/2 := by
    push_cast
    field_simp
    ring
  rw [← he, log_div (by positivity) (by positivity)]
  unfold window H
  linarith

#print axioms threshold
#print axioms closed

theorem grow (n : ℕ) : StrictMono (window n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [right_step]
  exact lt_add_of_pos_right _ (by positivity)

private theorem lower (n k : ℕ) :
    (k:ℝ) / ((n:ℝ)+k) ≤ window n k := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    rw [right_step, Nat.cast_succ, ← add_assoc, add_div]
    refine add_le_add (le_trans ?_ ih) le_rfl
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- Shifting once while extending by one gains more than is lost. -/
theorem one_shift {n k : ℕ} (h : k ≤ n) : window n k < window (n+1) (k+1) := by
  unfold window
  rw [show n+1+(k+1) = n+k+1+1 by omega, step (n+k+1), step (n+k), step n]
  push_cast
  have hk : (k:ℝ) ≤ n := by exact_mod_cast h
  have h₁ := one_div_lt_one_div_of_lt (by positivity : 0 < (n:ℝ)+k+1)
    (by linarith : (n:ℝ)+k+1 < 2*(n+1))
  have h₂ := one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+k+1+1)
    (by linarith : (n:ℝ)+k+1+1 ≤ 2*(n+1))
  rw [show 1 / (2*((n:ℝ)+1)) = 1 / ((n:ℝ)+1) / 2 by field_simp] at h₁ h₂
  linarith

/-- Shifting twice while extending by one loses at least what is gained. -/
theorem two_shifts {n k : ℕ} (h : n < 2*k) :
    window (n+2) (k+1) ≤ window n k := by
  have hk : (n:ℝ)+1 ≤ 2*k := by exact_mod_cast (show n+1 ≤ 2*k by omega)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have h₁ : 3 / ((n:ℝ)+k+1) ≤ 2/(n+1) := by
    field_simp
    linarith
  have h₂ : 3 / ((n:ℝ)+k+2) ≤ 1/(n+1) + 1/(n+2) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hk hn]
  have h₃ : 3 / ((n:ℝ)+k+3) ≤ 2/(n+2) := by
    field_simp
    linarith
  unfold window
  rw [show n+2+(k+1) = n+k+1+1+1 by omega, step (n+k+1+1), step (n+k+1), step (n+k),
    step (n+1), step n]
  push_cast
  rw [show (n:ℝ)+k+1+1=(n:ℝ)+k+2 by ring, show (n:ℝ)+k+2+1=(n:ℝ)+k+3 by ring,
    show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
  simp only [div_eq_mul_inv] at *
  linarith

theorem hits {c : ℝ} (lo : log (3/2) ≤ c) (hi : c < 1/2) (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ window n k < c ∧ c < window n (k+1) := by
  have h : ∃ n : ℕ, 0 < n ∧ window n k < c := by
    refine ⟨2*(k+1), by omega, ?_⟩
    exact (grow _ k.lt_succ_self).trans ((closed (Nat.succ_pos k)).trans_le lo)
  let n := Nat.find h
  obtain ⟨hn, hl⟩ : 0 < n ∧ window n k < c := Nat.find_spec h
  have hk : k < n := by
    by_contra! ha
    have h₀ : 1/2 ≤ (k:ℝ)/(n+k) := by
      have h₁ : (n:ℝ) ≤ k := by exact_mod_cast ha
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact (h₀.trans (lower n k)).not_gt (hl.trans hi)
  refine ⟨n, hn, hl, ?_⟩
  by_cases hs : n = 1
  · have he : 1/2 ≤ window 1 1 := by
      have hw := lower 1 1
      norm_num at hw
      exact hw
    rw [hs]
    exact hi.trans_le (he.trans ((grow 1).monotone (by omega)))
  have hm : c ≤ window (n-1) k := le_of_not_gt fun hh =>
    Nat.find_min h (show n-1 < n by omega) ⟨by omega, hh⟩
  simpa only [Nat.sub_add_cancel hn] using hm.trans_lt
    (one_shift (n := n-1) (k := k) (by omega))

#print axioms one_shift
#print axioms two_shifts
#print axioms hits

/-- Either a singleton or a pair of consecutive positive integers. -/
def OneOrTwo (s : Set ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ (s = {a} ∨ s = {a, a+1})

/-- The proof is insensitive to equality at the shorter window. -/
theorem window_theorem {c : ℝ} (lo : log (3/2) ≤ c) (hi : c < 1/2) (k : ℕ)
    (s : Set ℕ)
    (h₁ : ∀ n : ℕ, 0 < n → window n k < c → c < window n (k+1) → n ∈ s)
    (h₂ : ∀ n ∈ s, 0 < n ∧ window n k ≤ c ∧ c < window n (k+1)) :
    OneOrTwo s := by
  classical
  have ne : ∃ n : ℕ, n ∈ s := by
    obtain ⟨n, hn, hl, hr⟩ := hits lo hi k
    exact ⟨n, h₁ n hn hl hr⟩
  let a := Nat.find ne
  have ha : a ∈ s := Nat.find_spec ne
  have small (n : ℕ) (hn : n ∈ s) : a ≤ n ∧ n ≤ a+1 := by
    refine ⟨Nat.find_min' ne hn, ?_⟩
    by_contra! h
    have hn' : n < 2*(k+1) := by
      by_contra! hh
      have hu : window n (k+1) ≤ window (2*(k+1)) (k+1) := slide _ hh
      exact ((h₂ n hn).2.2.trans_le hu).not_ge ((closed k.succ_pos).le.trans lo)
    have hu : window n (k+1) ≤ window (a+2) (k+1) := slide _ (by omega)
    exact (h₂ n hn).2.2.not_ge (hu.trans ((two_shifts (by omega : a < 2*k)).trans (h₂ a ha).2.1))
  refine ⟨a, (h₂ a ha).1, ?_⟩
  by_cases ht : a+1 ∈ s
  · right
    ext n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hn
      have := small n hn
      omega
    · rintro (rfl | rfl) <;> assumption
  · left
    ext n
    rw [Set.mem_singleton_iff]
    constructor
    · intro hn
      have := small n hn
      have hne : n ≠ a+1 := fun he => ht (he ▸ hn)
      omega
    · rintro rfl
      exact ha

#print axioms window_theorem

/-- The two strict inequalities as stated in the comment of A227586. -/
theorem strict_solutions (k : ℕ) (hk : 0 < k) :
    OneOrTwo {n : ℕ | 0 < n ∧
      H n - H (n+k) < eulerMascheroniConstant - 1 ∧
      eulerMascheroniConstant - 1 < H n - H (n+k-1)} := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply window_theorem threshold.1 threshold.2 j
  · intro n hn hl hu
    unfold window at hl hu
    refine ⟨hn, ?_, ?_⟩
    · linarith
    · rw [show n+j.succ-1=n+j by omega]
      linarith
  · intro n h
    obtain ⟨hn, h₁, h₂⟩ := h
    rw [show n+j.succ-1=n+j by omega] at h₂
    unfold window
    exact ⟨hn, by linarith, by linarith⟩

/-- For the least-index convention the interval of thresholds is sharp. -/
def block (c : ℝ) (k : ℕ) : Set ℕ :=
  {n | 0 < n ∧ window n k ≤ c ∧ c < window n (k+1)}

theorem block_iff (n k : ℕ) (c : ℝ) :
    n ∈ block c k ↔ 0 < n ∧ IsLeast {i : ℕ | c < window n i} (k+1) := by
  constructor
  · rintro ⟨hn, hl, hu⟩
    refine ⟨hn, hu, ?_⟩
    intro i hi
    by_contra! h
    have hw := (grow n).monotone (show i ≤ k by omega)
    exact (show c < window n i from hi).not_ge (hw.trans hl)
  · rintro ⟨hn, hu, hm⟩
    exact ⟨hn, le_of_not_gt fun hh => (Nat.not_succ_le_self k) (hm hh), hu⟩

private theorem separated {s : Set ℕ} (hs : OneOrTwo s) (n : ℕ) (hn : n ∈ s) :
    n+2 ∉ s := by
  obtain ⟨a, _, h | h⟩ := hs
  all_goals
    rw [h] at hn ⊢
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢
    omega

/-- If no level is repeated three times, the diagonal stays below the threshold. -/
theorem diagonal {c : ℝ} (h : ∀ k, OneOrTwo (block c k)) (hc : 0 ≤ c) (k : ℕ) :
    window (2*k+1) k ≤ c := by
  induction k with
  | zero => simpa [window] using hc
  | succ k ih =>
    by_contra! h'
    rw [show 2*(k+1)+1=2*k+1+2 by omega] at h'
    have h₁ : 2*k+1 ∈ block c k :=
      ⟨by omega, ih, h'.trans_le (slide _ (by omega))⟩
    have h₂ : 2*k+1+2 ∈ block c k :=
      ⟨by omega, (slide _ (by omega : 2*k+1 ≤ 2*k+1+2)).trans ih, h'⟩
    exact separated (h k) _ h₁ h₂

private theorem near_diagonal {c : ℝ} (hc : c < log (3/2)) :
    ∃ k : ℕ, c < window (2*k+1) k := by
  have hl : exp c < 3/2 := (lt_log_iff_exp_lt (by norm_num)).mp hc
  have hd : 0 < 3 - 2*exp c := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * exp c / (3-2*exp c))
  have hp : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk' : 0 < k := by exact_mod_cast hp
  have hu := (div_lt_iff₀ hd).mp hk
  have hlog : c < log ((((2*k+1+k:ℕ):ℝ)+1) / (↑(2*k+1:ℕ)+1 : ℝ)) := by
    rw [lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by positivity)]
    push_cast
    linarith
  rw [log_div (by positivity) (by positivity)] at hlog
  have hs := strictMono_eulerMascheroniSeq (show 2*k+1 < 2*k+1+k by omega)
  unfold eulerMascheroniSeq at hs
  refine ⟨k, ?_⟩
  unfold window H
  linarith

theorem sharp (c : ℝ) :
    (∀ k : ℕ, OneOrTwo (block c k)) ↔ log (3/2) ≤ c ∧ c < 1/2 := by
  constructor
  · intro h
    obtain ⟨n, hn, hh⟩ := h 0
    have h₀ : n ∈ block c 0 := by rcases hh with h|h <;> simp [h]
    obtain ⟨_, hl, hu⟩ := h₀
    have hc : 0 ≤ c := by simpa [window] using hl
    refine ⟨?_, hu.trans_le ((slide 1 hn).trans ?_)⟩
    · by_contra! hh
      obtain ⟨k, hk⟩ := near_diagonal hh
      exact hk.not_ge (diagonal h hc k)
    · norm_num [window, H]
  · rintro ⟨hl, hu⟩ k
    exact window_theorem hl hu k _ (fun _ hn h₁ h₂ => ⟨hn, h₁.le, h₂⟩) fun _ h => h

#print axioms block_iff
#print axioms sharp

/-- The array uses the first strict crossing, so equality at the previous
index must be allowed. This argument needs no irrationality assertion. -/
theorem row_one (k : ℕ) (hk : 0 < k) :
    OneOrTwo {n : ℕ | 0 < n ∧ IsLeast
      {j : ℕ | H 1 + H n - H (n+j) < eulerMascheroniConstant} k} := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he : {n : ℕ | 0 < n ∧ IsLeast
      {i : ℕ | H 1 + H n - H (n+i) < eulerMascheroniConstant} j.succ} =
      block (1-eulerMascheroniConstant) j := by
    ext n
    rw [block_iff, Set.mem_ofPred_eq]
    have hf : {i : ℕ | H 1 + H n - H (n+i) < eulerMascheroniConstant} =
        {i : ℕ | 1-eulerMascheroniConstant < window n i} := by
      ext i
      have h₁ : H 1 = 1 := by norm_num [H]
      simp only [Set.mem_ofPred_eq, window]
      constructor <;> intro h <;> linarith
    rw [hf]
  rw [he]
  exact (sharp _).mpr threshold j

#print axioms strict_solutions
#print axioms row_one

end
end HarmonicWindow
end
