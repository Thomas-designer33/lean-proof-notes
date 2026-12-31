/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A278703. Sort the pairs (sin(2*pi*i/N), i) in ascending order.
  Rounding ties in opposite directions is forced by the second coordinate.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace SineEndpoints
open Real

def val (N i : ℕ) := sin (2*π*i/N)
def top (N : ℕ) := (N+2)/4
def dist (N i : ℕ) := |4*(i:ℝ)-N|
def step (N : ℕ) := π/(2*N)

theorem scale {N : ℕ} (hn : 0 < N) (i : ℕ) :
    val N i = cos (step N * dist N i) := by
  have hp : 0 < step N := by unfold step; positivity
  rw [val, ← cos_sub_pi_div_two, dist, ← abs_of_pos hp, ← abs_mul, Real.cos_abs]
  unfold step
  congr 1
  field_simp
  ring

theorem reflect {N i : ℕ} (hn : 0 < N) (hi : i ≤ N) : val N (N-i) = -val N i := by
  unfold val
  rw [Nat.cast_sub hi, ← Real.sin_two_pi_sub]
  congr 1
  field_simp

theorem nearest (N i : ℕ) :
    dist N (top N) ≤ dist N i ∧ (dist N (top N) = dist N i → i ≤ top N) := by
  have a : 4*(top N:ℝ) ≤ (N:ℝ)+2 := by exact_mod_cast (show 4*top N ≤ N+2 by unfold top; omega)
  have b : (N:ℝ) < 4*(top N:ℝ)+2 := by exact_mod_cast (show N < 4*top N+2 by unfold top; omega)
  have k : dist N (top N) ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  rcases lt_trichotomy i (top N) with h|h|h
  · have u : (i:ℝ)+1 ≤ top N := by exact_mod_cast h
    have t : 2 ≤ dist N i := by
      unfold dist
      linarith [neg_le_abs (4*(i:ℝ)-N)]
    exact ⟨k.trans t, fun _ => h.le⟩
  · subst i; exact ⟨le_rfl,fun _ => le_rfl⟩
  · have u : (top N:ℝ)+1 ≤ i := by exact_mod_cast h
    have t : 2 < dist N i := by
      unfold dist
      linarith [le_abs_self (4*(i:ℝ)-N)]
    exact ⟨k.trans t.le,fun e => ((k.trans_lt t).ne e).elim⟩

theorem between {N i : ℕ} (h : 2 ≤ N) (hi : 2*i ≤ N) :
    0 ≤ step N * dist N i ∧ step N * dist N i ≤ π/2 := by
  have b : 2*(i:ℝ) ≤ N := by exact_mod_cast hi
  have u : dist N i ≤ (N:ℝ) := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i],by linarith⟩
  have hp : 0 < step N := by unfold step; positivity
  have e : step N * N = π/2 := by unfold step; field_simp
  exact ⟨mul_nonneg hp.le (abs_nonneg _), (mul_le_mul_of_nonneg_left u hp.le).trans_eq e⟩

theorem maximum {N i : ℕ} (h : 2 ≤ N) (hi : i < N) :
    val N i ≤ val N (top N) ∧ (val N i = val N (top N) → i ≤ top N) := by
  have hn : 0 < N := by omega
  have ht : 2*top N ≤ N := by unfold top; omega
  have a := between h ht
  have hp : 0 < step N := by unfold step; positivity
  by_cases hi' : 2*i ≤ N
  · have b := between h hi'
    have t := nearest N i
    rw [scale hn i, scale hn (top N)]
    have l := mul_le_mul_of_nonneg_left t.1 hp.le
    have u : step N * dist N i ≤ π := by linarith [b.2, Real.pi_pos]
    refine ⟨cos_le_cos_of_nonneg_of_le_pi a.1 u l, fun e => t.2 ?_⟩
    apply le_antisymm t.1
    by_contra! k
    exact (cos_lt_cos_of_nonneg_of_le_pi a.1 u (mul_lt_mul_of_pos_left k hp)).ne e
  · have pos : 0 < val N (N-i) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · have : 0 < N-i := by omega
        positivity
      · rw [div_lt_iff₀ (by positivity : (0:ℝ) < N)]
        have z : 2*((N-i:ℕ):ℝ) < N := by exact_mod_cast (show 2*(N-i)<N by omega)
        nlinarith [mul_lt_mul_of_pos_left z Real.pi_pos]
    rw [reflect hn hi.le] at pos
    have u : 0 ≤ val N (top N) := by
      rw [scale hn]
      exact cos_nonneg_of_mem_Icc ⟨by linarith [a.1, Real.pi_pos], a.2⟩
    have k : val N i < val N (top N) := by linarith
    exact ⟨k.le,fun e => (k.ne e).elim⟩

def Last (n j : ℕ) := 1 ≤ j ∧ j ≤ n ∧ ∀ i, 1 ≤ i → i ≤ n →
  val (n+1) i ≤ val (n+1) j ∧ (val (n+1) i = val (n+1) j → i ≤ j)

def First (n j : ℕ) := 1 ≤ j ∧ j ≤ n ∧ ∀ i, 1 ≤ i → i ≤ n →
  val (n+1) j ≤ val (n+1) i ∧ (val (n+1) i = val (n+1) j → j ≤ i)

theorem last (n : ℕ) (hn : 1 ≤ n) : Last n ((n+3)/4) := by
  refine ⟨by omega,by omega,fun i _ hi => ?_⟩
  exact maximum (N:=n+1) (i:=i) (by omega) (by omega)

theorem first (n : ℕ) (hn : 1 ≤ n) : First n ((3*n+4)/4) := by
  rw [show (3*n+4)/4 = n+1 - top (n+1) by unfold top; omega]
  have a : top (n+1) ≤ n := by unfold top; omega
  have b : 1 ≤ top (n+1) := by unfold top; omega
  refine ⟨by omega,by omega,fun i hi hi' => ?_⟩
  have h := maximum (N:=n+1) (i:=n+1-i) (by omega) (by omega)
  rw [reflect (by omega) (by omega : i ≤ n+1)] at h
  rw [reflect (by omega) (show top (n+1) ≤ n+1 by omega)]
  refine ⟨by linarith [h.1], fun e => ?_⟩
  have := h.2 (by linarith)
  omega

#print axioms nearest
#print axioms maximum
#print axioms last
#print axioms first
end SineEndpoints
end
