/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A227012. Correct and prove the proposed quadratic and cubic recurrences
  for the ordinary harmonic mean. We use PolynomialBlocks for the exact
  sign of the remainder on integer boundaries.
-/
module
public import PolynomialBlocks
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
namespace MidpointBlocks
open Polynomial PolynomialBlocks Filter
noncomputable section

/-- Twice the midpoint of the progression in scaled coordinates. -/
def center (Y L : ℤ[X]) (D : ℤ) := 2*Y-L+C D

private def smallG (Y L : ℤ[X]) (D : ℤ) : ℤ[X] :=
  -300*C D^3 + 210*C D^2*L - 60*C D*L^2 - 168*C D*Y^2 + 6*L^3 +
    Y*(340*C D^2-96*C D*L+20*L^2)

private def smallF (Y L : ℤ[X]) (D : ℤ) : ℤ[X] :=
  300*C D^4 - 510*C D^3*L + 270*C D^2*L^2 + 4*C D^2*Y^2 - 66*C D*L^3 + 6*L^4 +
    Y*(-28*C D^3+4*C D^2*L+28*C D*L^2)

set_option maxHeartbeats 800000 in
private theorem fourth (Y L P : ℤ[X]) (D c : ℤ) :
    let M := center Y L D
    let Z := C c*M - 2*C D*P
    2 * remPoly c P (F Y D 4) (G Y L D D 4) =
      4*(3*M*Z - C c*L^2)*Y*(Y+L) + Z*smallG Y L D + C c*smallF Y L D := by
  unfold remPoly center smallG smallF
  norm_num [F, G, W, Nat.factorial, map_mul, map_add]
  ring

variable {Y L P : ℤ[X]} {d : ℕ} {D c : ℤ}

private theorem smallG_degree (hd : 2 ≤ d) (hY : Y.natDegree = d)
    (hL : L.natDegree < d) (D : ℤ) : (smallG Y L D).natDegree ≤ 3*d-2 := by
  unfold smallG
  compute_degree; omega

private theorem smallF_degree (hd : 2 ≤ d) (hY : Y.natDegree = d)
    (hL : L.natDegree < d) (D : ℤ) : (smallF Y L D).natDegree ≤ 4*d-4 := by
  unfold smallF
  compute_degree; omega

private theorem rem_small (hd : 2 ≤ d) (hd' : d ≤ 3) (hY : Y.natDegree = d)
    (hL : L.natDegree < d)
    (hZ : (C c * center Y L D - 2*C D *P).natDegree ≤ d-2)
    (hr : (3*center Y L D * (C c*center Y L D - 2*C D*P)-C c*L^2).natDegree < d) :
    (remPoly c P (F Y D 4) (G Y L D D 4)).natDegree < 3*d := by
  let Z := C c*center Y L D - 2*C D*P
  let R := 3*center Y L D*Z-C c*L^2
  change Z.natDegree ≤ d-2 at hZ
  change R.natDegree < d at hr
  have h₁ : (4*R*Y*(Y+L)).natDegree < 3*d := by compute_degree; omega
  have h₂ : (Z*smallG Y L D).natDegree < 3*d := by
    apply natDegree_mul_le.trans_lt
    have := smallG_degree hd hY hL D
    omega
  have h₃ : (C c*smallF Y L D).natDegree < 3*d := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_C]
    have := smallF_degree hd hY hL D
    omega
  rw [← natDegree_C_mul (by norm_num : (2:ℤ) ≠ 0), map_ofNat, fourth]
  exact (natDegree_add_le ..).trans_lt (max_lt
    ((natDegree_add_le ..).trans_lt (max_lt h₁ h₂)) h₃)

def Rounded (f : ℕ → ℝ) (P : ℤ[X]) (c : ℤ) : Prop :=
  ∃ t : ℤ, (t=0 ∨ t=1) ∧ ∀ᶠ n : ℕ in atTop, ⌊f n⌋ = (P.eval (n:ℤ)-t)/c

private theorem certificate {ℓ : ℕ → ℕ} (b : Blocks Y L D D ℓ)
    (hc : 0 < c) (hd : 2 ≤ d) (hd' : d ≤ 3)
    (hY : Y.natDegree = d) (hP : P.natDegree = d)
    (hZ : (C c * center Y L D - 2*C D *P).natDegree ≤ d-2)
    (hr : (3*center Y L D * (C c*center Y L D - 2*C D*P)-C c*L^2).natDegree < d) :
    Rounded (values Y D D ℓ) P c := by
  have hL := b.gap.trans_eq hY
  obtain ⟨h₁,h₂⟩ := G_shape b.gap b.lead D b.hU 3
  rw [hY] at h₁
  have hm := rem_small hd hd' hY hL hZ hr
  have he : (E L D 4).natDegree < 3*d := by
    norm_num [E,W,Nat.factorial]
    compute_degree; omega
  have hn := nearby (b.bounds 4) hc h₂ (hm.trans_eq h₁.symm) (he.trans_eq h₁.symm)
  have hdiv (x : ℝ) : ⌊x⌋ = ⌊(c:ℝ)*x⌋ / c := by
    rw [← Int.floor_div_cast_of_nonneg hc.le, mul_div_cancel_left₀ _ (by positivity)]
  rcases b.side hc (hP.trans hY.symm) with h|h
  · refine ⟨0, Or.inl rfl, ?_⟩
    filter_upwards [hn,h] with n h₀ ht
    rw [hdiv, sub_zero]
    exact congrArg (· / c) (Int.floor_eq_iff.mpr
      ⟨sub_nonneg.mp ht, by unfold ev at h₀; linarith⟩)
  · refine ⟨1, Or.inr rfl, ?_⟩
    filter_upwards [hn,h] with n h₀ ht
    rw [hdiv]
    apply congrArg (· / c)
    rw [Int.floor_eq_iff]
    unfold ev at h₀ ht
    push_cast
    constructor <;> linarith

def ordinary (g : ℕ → ℕ) : ℕ → ℝ := blockMean g 1 1 0

private theorem scale_model (g : ℕ → ℕ) (hg : StrictMono g)
    (hD : 0 < D) (gap : L.natDegree < Y.natDegree)
    (hy : ∀ n : ℕ, ev Y n = D*(g (n+1):ℝ))
    (hs : ∀ n : ℕ, ev L n = D*((g (n+1):ℝ)-g n)) :
    Blocks Y L D D (fun n => g (n+1)-g n) ∧
      ordinary g = values Y D D (fun n => g (n+1)-g n) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  constructor
  · refine ⟨hD,hD,gap,Eventually.of_forall fun n => ?_⟩
    have hlt : g n < g (n+1) := hg n.lt_succ_self
    refine ⟨Nat.sub_pos_of_lt hlt, by rw [hs, Nat.cast_sub hlt.le], ?_⟩
    intro j hj
    rw [hy, ← mul_sub]
    exact mul_pos hd (sub_pos.mpr (by exact_mod_cast (show j < g (n+1) by omega)))
  · funext n
    unfold ordinary blockMean values mean
    have he : Finset.Ioc (g n) (g (n+1)) = Finset.Ico (g n+1) (g (n+1)+1) := by
      ext i
      rw [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [he, Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right,
      ← Finset.sum_range_reflect (fun j => (1:ℤ) / ((1:ℤ)*((g n+1+j:ℕ):ℝ)+(0:ℤ))),
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show g n+1+(g (n+1)-g n-1-j) = g (n+1)-j by omega, weight, hy,
      Nat.cast_sub (show j ≤ g (n+1) by omega), ← mul_sub]
    push_cast
    rw [one_mul, add_zero, ← mul_div_assoc, mul_div_mul_left _ _ hd.ne']

/-! ## Twice a quadratic endpoint -/

def Y₂ (a b c : ℤ) : ℤ[X] := C a*(X+1)^2 + C b*(X+1) + C c
def L₂ (a b : ℤ) : ℤ[X] := 2*C a*X + C a + C b

/-- Twelve times the polynomial part of the ordinary block mean. -/
def P₂ (a b c : ℤ) : ℤ[X] :=
  6*C a*X^2 + 6*(C a+C b)*X + C a + 3*C b + 6*C c + 6

def Quad (g : ℕ → ℕ) (a b c : ℤ) : Prop :=
  ∀ n : ℕ, 2*(g n:ℤ) = a*(n:ℤ)^2 + b*n + c

theorem quadratic_form {a b c : ℤ} {g : ℕ → ℕ} (hg : StrictMono g)
    (h : Quad g a b c) (ha : 0 < a) : Rounded (ordinary g) (P₂ a b c) 12 := by
  have hy : (Y₂ a b c).natDegree = 2 := by
    unfold Y₂
    compute_degree!
    exact ha.ne'
  have hp : (P₂ a b c).natDegree = 2 := by
    unfold P₂
    compute_degree!
    positivity
  have hl : (L₂ a b).natDegree < 2 := by unfold L₂; compute_degree; norm_num
  have hev (n : ℕ) : (2:ℝ) * g n = (a:ℝ)*(n:ℝ)^2 + (b:ℝ)*n + c := by
    exact_mod_cast h n
  have he (n : ℕ) : ev (Y₂ a b c) n = ((2:ℤ):ℝ) * g (n+1) := by
    rw [Int.cast_ofNat, hev]
    simp [ev, Y₂]
  have he' (n : ℕ) : ev (L₂ a b) n = ((2:ℤ):ℝ) * ((g (n+1):ℝ)-g n) := by
    rw [Int.cast_ofNat, mul_sub, hev, hev]
    simp [ev, L₂]
    ring
  obtain ⟨hb,hval⟩ := scale_model g hg (by norm_num) (hl.trans_eq hy.symm) he he'
  rw [hval]
  apply certificate hb (by norm_num) (d := 2) (by norm_num) (by norm_num) hy hp
  · have hz : C (12:ℤ)*center (Y₂ a b c) (L₂ a b) 2 - 2*C 2*P₂ a b c = 8*C a := by
      norm_num [center, Y₂, L₂, P₂]
      ring
    rw [hz]
    compute_degree
  · have hr : 3*center (Y₂ a b c) (L₂ a b) 2 *
        (C (12:ℤ)*center (Y₂ a b c) (L₂ a b) 2 - 2*C 2*P₂ a b c) -
        C 12*(L₂ a b)^2 =
        12*C a^2 + 48*C a*C c + 48*C a - 12*C b^2 := by
      norm_num [center, Y₂, L₂, P₂]
      ring
    rw [hr]
    compute_degree
    norm_num

#print axioms quadratic_form

/-! ## Cubic endpoints -/

def Y₃ (a b c f : ℤ) : ℤ[X] :=
  C a*(X+1)^3 + C b*(X+1)^2 + C c*(X+1) + C f

def L₃ (a b c : ℤ) : ℤ[X] :=
  C a*(3*X^2+3*X+1) + C b*(2*X+1) + C c

/-- Exactly 8 g(n+1/2) + 4. -/
def P₃ (a b c f : ℤ) : ℤ[X] :=
  C a*(2*X+1)^3 + 2*C b*(2*X+1)^2 + 4*C c*(2*X+1) + 8*C f + 4

def Cubic (g : ℕ → ℕ) (a b c f : ℤ) : Prop :=
  ∀ n : ℕ, (g n:ℤ) = a*(n:ℤ)^3 + b*(n:ℤ)^2 + c*n + f

private theorem cubic_defect (a b c f : ℤ) :
    C (8:ℤ)*center (Y₃ a b c f) (L₃ a b c) 1 - 2*C 1*P₃ a b c f =
    12*C a*X + 6*C a + 4*C b := by
  norm_num [center, Y₃, L₃, P₃]
  ring

private theorem cubic_residual (a b c f : ℤ) :
    (3*center (Y₃ a b c f) (L₃ a b c) 1 *
      (C (8:ℤ)*center (Y₃ a b c f) (L₃ a b c) 1 - 2*C 1*P₃ a b c f) -
      C 8*(L₃ a b c)^2).natDegree < 3 := by
  rw [cubic_defect]
  let A := C a
  let B := C b
  let J := C c
  let K := C f
  have he : 3*center (Y₃ a b c f) (L₃ a b c) 1 * (12*C a*X + 6*C a + 4*C b) -
      C 8*(L₃ a b c)^2 =
      (42*A^2+24*A*J-8*B^2)*X^2 +
      (42*A^2+28*A*B+24*A*J+72*A*K+36*A-8*B^2-8*B*J)*X +
      (10*A^2+14*A*B+2*A*J+36*A*K+18*A+4*B^2-4*B*J+24*B*K+12*B-8*J^2) := by
    norm_num [center, Y₃, L₃, A, B, J, K]
    ring
  rw [he]
  unfold A B J K
  compute_degree
  norm_num

theorem cubic_form {a b c f : ℤ} {g : ℕ → ℕ} (hg : StrictMono g)
    (h : Cubic g a b c f) (ha : 0 < a) : Rounded (ordinary g) (P₃ a b c f) 8 := by
  have hy : (Y₃ a b c f).natDegree = 3 := by
    unfold Y₃
    compute_degree!
    exact ha.ne'
  have hp : (P₃ a b c f).natDegree = 3 := by
    unfold P₃
    compute_degree!
    positivity
  have hl : (L₃ a b c).natDegree < 3 := by unfold L₃; compute_degree; norm_num
  have hev (n : ℕ) : (g n:ℝ) = (a:ℝ)*(n:ℝ)^3 + (b:ℝ)*(n:ℝ)^2 + (c:ℝ)*n + f := by
    exact_mod_cast h n
  have he (n : ℕ) : ev (Y₃ a b c f) n = ((1:ℤ):ℝ) * g (n+1) := by
    rw [hev]
    simp [ev, Y₃]
  have he' (n : ℕ) : ev (L₃ a b c) n = ((1:ℤ):ℝ) * ((g (n+1):ℝ)-g n) := by
    rw [hev, hev]
    simp [ev, L₃]
    ring
  obtain ⟨hb,hval⟩ := scale_model g hg (by norm_num) (hl.trans_eq hy.symm) he he'
  rw [hval]
  apply certificate hb (by norm_num) (d := 3) (by norm_num) (by norm_num) hy hp
  · rw [cubic_defect]
    compute_degree
  · exact cubic_residual a b c f

#print axioms cubic_form

/-! ## Exact shifts after rounding -/

def term (g : ℕ → ℕ) (n : ℕ) : ℤ := ⌊ordinary g n⌋

private theorem shift {g : ℕ → ℕ} (h : Rounded (ordinary g) P c) (hc : 0 < c)
    (k : ℕ) (q : ℕ → ℤ)
    (hq : ∀ n : ℕ, P.eval (↑(n+k:ℕ):ℤ) = P.eval (n:ℤ) + c*q n) :
    ∀ᶠ n : ℕ in atTop, term g (n+k) = term g n + q n := by
  obtain ⟨t,_,ht⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold term
  rw [hN _ (show N ≤ n+k by omega), hN _ hn, hq, add_sub_right_comm,
    Int.add_mul_ediv_left _ _ hc.ne']

theorem integer_shift {g : ℕ → ℕ} {a b c : ℤ} (hg : StrictMono g)
    (h : ∀ n : ℕ, (g n:ℤ) = a*(n:ℤ)^2 + b*n + c) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, term g (n+1) = term g n + (2*a*n + 2*a + b) := by
  have hq : Quad g (2*a) (2*b) (2*c) := by
    intro n
    rw [h]
    ring
  refine shift (quadratic_form hg hq (by positivity)) (by norm_num) 1
    (fun n => 2*a*n + 2*a + b) ?_
  intro n
  simp [P₂]
  ring

theorem half_shift {g : ℕ → ℕ} {a b c : ℤ} (hg : StrictMono g)
    (h : Quad g a b c) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, term g (n+2) = term g n + (2*a*n + 3*a + b) := by
  refine shift (quadratic_form hg h ha) (by norm_num) 2 (fun n => 2*a*n + 3*a + b) ?_
  intro n
  simp [P₂]
  ring

def jump (a b c : ℤ) (n : ℕ) : ℤ :=
  3*a*(2*(n:ℤ)+1)^2 + (24*a+4*b)*(2*n+1) + 64*a + 16*b + 4*c

theorem cubic_shift {g : ℕ → ℕ} {a b c f : ℤ} (hg : StrictMono g)
    (h : Cubic g a b c f) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, term g (n+4) = term g n + jump a b c n := by
  refine shift (cubic_form hg h ha) (by norm_num) 4 (jump a b c) ?_
  intro n
  simp [P₃, jump]
  ring

theorem integer_recurrence {g : ℕ → ℕ} {a b c : ℤ} (hg : StrictMono g)
    (h : ∀ n : ℕ, (g n:ℤ) = a*(n:ℤ)^2 + b*n + c) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      term g (n+3) = 3*term g (n+2) - 3*term g (n+1) + term g n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (integer_shift hg h ha)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h₀ := hN n hn
  have h₁ := hN (n+1) (by omega)
  have h₂ := hN (n+2) (by omega)
  push_cast at h₁ h₂
  linear_combination h₂ - 2*h₁ + h₀

theorem half_recurrence {g : ℕ → ℕ} {a b c : ℤ} (hg : StrictMono g)
    (h : Quad g a b c) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      term g (n+4) = 2*term g (n+3) - 2*term g (n+1) + term g n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (half_shift hg h ha)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h₀ := hN n hn
  have h₁ := hN (n+1) (by omega)
  have h₂ := hN (n+2) (by omega)
  push_cast at h₁ h₂
  linear_combination h₂ - 2*h₁ + h₀

theorem cubic_recurrence {g : ℕ → ℕ} {a b c f : ℤ} (hg : StrictMono g)
    (h : Cubic g a b c f) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      term g (n+7) = 3*term g (n+6) - 3*term g (n+5) + term g (n+4)
        + term g (n+3) - 3*term g (n+2) + 3*term g (n+1) - term g n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cubic_shift hg h ha)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h₀ := hN n hn
  have h₁ := hN (n+1) (by omega)
  have h₂ := hN (n+2) (by omega)
  have h₃ := hN (n+3) (by omega)
  unfold jump at h₀ h₁ h₂ h₃
  push_cast at h₁ h₂ h₃
  linear_combination h₃ - 3*h₂ + 3*h₁ - h₀

#print axioms integer_shift
#print axioms half_shift
#print axioms cubic_shift
#print axioms integer_recurrence
#print axioms half_recurrence
#print axioms cubic_recurrence


/-- The list (2,0,-1,2), if read literally, cannot hold even on a tail.
Subtract the valid recurrence at two consecutive indices. -/
theorem literal_fails {g : ℕ → ℕ} {a b c : ℤ} (hg : StrictMono g)
    (h : Quad g a b c) (ha : 0 < a) :
    ¬(∀ᶠ n : ℕ in atTop, term g (n+4) = 2*term g (n+3) - term g (n+1) + 2*term g n) := by
  intro he
  have hp : ∀ᶠ n : ℕ in atTop, term g (n+1) + term g n = 0 := by
    filter_upwards [he, half_recurrence hg h ha] with n hn hm
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.and (half_shift hg h ha))
  obtain ⟨h₀,s₀⟩ := hN N le_rfl
  obtain ⟨h₁,s₁⟩ := hN (N+1) (by omega)
  have h₂ := (hN (N+2) (by omega)).1
  push_cast at s₁
  linarith

#print axioms literal_fails

end
end MidpointBlocks
end
