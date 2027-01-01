/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A362293. Abel's binomial identity turns the published recurrence into
  a shifted diagonal. The first index of the periodic tail then changes.
-/
module
public import BalaPeriod
import all BalaPeriod
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section
namespace BalaOnset
open BalaPeriod Finset Nat

/-- A shifted diagonal, including the separate initial term. -/
def b (n : ℕ) := F n (n-1)
def weight (k : ℕ) := (3*k+1)^k * cycles k

theorem a362292 (k : ℕ) :
    (weight k : ℚ) = ((k:ℚ)+1/3)^k * (3*k).factorial / k.factorial := by
  rw [← factorial_cycles,weight,show (k:ℚ)+1/3=(3*k+1)/3 by ring,div_pow]
  push_cast
  have hk : (0:ℚ) < k.factorial := by exact_mod_cast factorial_pos k
  field_simp



/-- The Abel polynomial evaluated at a natural number. -/
def B : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, x => x * (x+3*(r+1))^r

section PolynomialProof
open Polynomial
noncomputable section

private def bp : ℕ → ℚ[X]
  | 0 => 1
  | r+1 => X * (X + ((3*(r+1) : ℕ) : ℚ[X]))^r

private theorem bp_eval (r x : ℕ) : (bp r).eval (x:ℚ) = (B r x : ℚ) := by
  cases r <;> simp [bp,B]

private theorem bp_d (r : ℕ) :
    derivative (bp (r+1)) = (↑(r+1 : ℕ) : ℚ[X]) * (bp r).comp (X+3) := by
  cases r with
  | zero => simp [bp]
  | succ i =>
    rw [bp,derivative_mul,derivative_X,derivative_pow_succ,derivative_add,derivative_X,
      derivative_natCast,bp,mul_comp,X_comp,pow_comp,add_comp,X_comp,natCast_comp]
    push_cast
    rw [map_add,map_one,C_eq_natCast]
    rw [show (X : ℚ[X]) + 3 * ((i:ℚ[X])+1+1) = X+3+3*((i:ℚ[X])+1) by ring]
    ring

variable (c : ℕ)

private def part (m k : ℕ) := m.choose k * (3*k+c)^k
private def lhs (m : ℕ) := ∑ k ∈ range (m+1), (part c m k : ℚ[X]) * bp (m-k)
private def rhs (m : ℕ) := ((X : ℚ[X]) + ((3*m+c : ℕ) : ℚ[X]))^m

private theorem lhs_d (m : ℕ) :
    derivative (lhs c (m+1)) = (↑(m+1 : ℕ) : ℚ[X]) * (lhs c m).comp (X+3) := by
  unfold lhs
  rw [sum_range_succ,derivative_add,Nat.sub_self,bp,mul_one,derivative_natCast,add_zero,
    derivative_sum,Polynomial.sum_comp, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have h := mem_range.mp hk
  have e : part c (m+1) k * (m-k+1) = (m+1) * part c m k := by
    have t := Nat.choose_mul_succ_eq m k
    rw [show m+1-k=m-k+1 by omega] at t
    unfold part
    calc
      _ = ((m+1).choose k * (m-k+1)) * (3*k+c)^k := by ring
      _ = _ := by rw [← t]; ring
  rw [derivative_natCast_mul,show m+1-k=m-k+1 by omega,bp_d,mul_comp,natCast_comp,
    ← mul_assoc,← Nat.cast_mul,e,Nat.cast_mul,mul_assoc]

private theorem rhs_d (m : ℕ) :
    derivative (rhs c (m+1)) = (↑(m+1 : ℕ) : ℚ[X]) * (rhs c m).comp (X+3) := by
  unfold rhs
  rw [derivative_pow_succ,derivative_add,derivative_X,derivative_natCast,
    pow_comp,add_comp,X_comp,natCast_comp]
  push_cast
  rw [map_add,map_one,C_eq_natCast]
  rw [show (X : ℚ[X]) + (3*((m:ℚ[X])+1)+(c:ℚ[X]))= X+3+(3*(m:ℚ[X])+(c:ℚ[X])) by ring]
  ring

private theorem same_value (m : ℕ) : (lhs c m).eval 0 = (rhs c m).eval 0 := by
  rw [lhs,eval_finsetSum,sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_self _))]
  · simp [bp,part,rhs]
  · intro k hk hne
    obtain ⟨r,e⟩ := Nat.exists_eq_succ_of_ne_zero
      (show m-k ≠ 0 by have := mem_range.mp hk; omega)
    simp [e,bp]

private theorem polynomials (m : ℕ) : lhs c m = rhs c m := by
  induction m with
  | zero => simp [lhs,rhs,part,bp]
  | succ m ih =>
    have h : derivative (lhs c (m+1) - rhs c (m+1)) = 0 := by
      rw [map_sub,lhs_d,ih,rhs_d,sub_self]
    apply sub_eq_zero.mp
    rw [eq_C_of_derivative_eq_zero h,coeff_zero_eq_eval_zero,eval_sub,same_value,
      sub_self,map_zero]

/-- A form of Abel's binomial identity with the shift equal to three. -/
theorem abel (m x : ℕ) :
    (∑ k ∈ range (m+1), m.choose k * (3*k+c)^k * B (m-k) x) = (x+(3*m+c))^m := by
  have e := congrArg (fun p : ℚ[X] => p.eval (x:ℚ)) (polynomials c m)
  change (lhs c m).eval (x:ℚ) = (rhs c m).eval (x:ℚ) at e
  rw [lhs,eval_finsetSum,rhs,eval_pow,eval_add,eval_X,eval_natCast] at e
  simp only [eval_mul,eval_natCast,bp_eval,part] at e
  exact_mod_cast e

end
end PolynomialProof


/-- Definition via the OEIS formula for a(n+1), indexed from a(0). -/
def Manyama (c : ℕ → ℕ) : Prop := c 0 = 1 ∧ ∀ n : ℕ,
  c (n+1) = ∑ k ∈ range (n/3+1), weight k * n.choose (3*k) * c (n-3*k)

private theorem expansion (n : ℕ) :
    b n = ∑ k ∈ range (n/3+1), wt n k * B k (n-3*k) := by
  cases n with
  | zero => simp [b,wt,B,cycles]
  | succ n =>
    unfold b
    rw [Nat.add_sub_cancel,longer (n+1) n ((n+1)/3) (by omega)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    cases k with
    | zero => simp [term,wt,B,cycles]
    | succ k =>
      rw [term,wt,B,Nat.sub_add_cancel (by omega : 3*(k+1) ≤ n+1),pow_succ]
      calc
        _ = (n.choose (3*(k+1))*(n+1)) * cycles (k+1) * (n+1)^k := by ring
        _ = _ := by rw [Nat.choose_mul_succ_eq]; ring

private def piece (n i j : ℕ) :=
  weight i * n.choose (3*i) * (wt (n-3*i) j * B j (n-3*i-3*j))

private theorem diagonal (n j : ℕ) (h : 3*j ≤ n) :
    (∑ i ∈ range (j+1), piece n i (j-i)) = term (n+1) n j := by
  calc
    _ = wt n j * ∑ i ∈ range (j+1), j.choose i * (3*i+1)^i * B (j-i) (n-3*j) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i hi
      have t : i ≤ j := by have := mem_range.mp hi; omega
      rw [piece,weight,show n-3*i-3*(j-i) = n-3*j by omega,
          ← mul_assoc (wt n j),← mul_assoc (wt n j), mark t h]
      unfold wt
      ring
    _ = term (n+1) n j := by
      rw [abel 1,show n-3*j+(3*j+1)=n+1 by omega]
      rfl

theorem recurrence : Manyama b := by
  refine ⟨F0 _, fun n => ?_⟩
  calc
    b (n+1) = ∑ j ∈ range (n/3+1), ∑ i ∈ range (j+1), piece n i (j-i) := by
      rw [b,Nat.add_sub_cancel,F]
      exact Finset.sum_congr rfl fun j hj => (diagonal n j (by have := mem_range.mp hj; omega)).symm
    _ = _ := by
      rw [sum_range_diag_flip (n/3+1) (piece n)]
      apply sum_congr rfl
      intro i hi
      have t := mem_range.mp hi
      rw [expansion, Finset.mul_sum,show n/3+1-i=(n-3*i)/3+1 by omega]
      rfl

/-- The published recurrence pins down the shifted diagonal uniquely. -/
theorem identify {c : ℕ → ℕ} (h : Manyama c) : c = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact h.1.trans recurrence.1.symm
    | succ n =>
      rw [h.2,recurrence.2]
      apply sum_congr rfl
      intro i _
      rw [ih (n-3*i) (by omega)]


/-! At the shifted diagonal the two middle contributions acquire extra factors. -/
theorem block_first (q : ℕ) : ExactThree (2*q) (b (9*q+1)) := by
  obtain ⟨g,h⟩ := scaled_exists q (3*q)
  refine ⟨g 0,h.2.1,?_⟩
  rw [b,Nat.add_sub_cancel,pow_mul,show (3:ℕ)^2=9 by norm_num]
  simpa only [add_zero,show 1+3*(3*q)=9*q+1 by ring] using h.1 0

theorem block_middle (q : ℕ) : 3^(2*q+2) ∣ b (9*q+4) := by
  obtain ⟨g,h⟩ := scaled_exists q (3*q+1)
  have t : 9 ∣ g 3 := by
    have e := h.2.2.2
    rw [← ZMod.natCast_eq_natCast_iff] at e
    rw [← ZMod.natCast_eq_zero_iff,norm_step h 0]
    push_cast
    rw [e]
    ring_nf
    reduce_mod_char
  have u := h.1 3
  rw [show 1+3*(3*q+1)=9*q+4 by ring] at u
  rw [b,show 9*q+4-1=9*q+3 by omega,u,pow_add,pow_mul,show (3:ℕ)^2=9 by norm_num]
  exact Nat.mul_dvd_mul (dvd_refl _) t

theorem block_last (q : ℕ) : 3^(2*q+3) ∣ b (9*q+7) := by
  obtain ⟨g,h⟩ := scaled_exists q (3*q+2)
  obtain ⟨a4,a7,_,_⟩ := norm_window h
  have v : 3*g 4 ≡ 3*(6*(3*q+2)*g 0) [MOD 27] := a4.mul_left' 3
  rw [← ZMod.natCast_eq_natCast_iff] at a7 v
  have t : 27 ∣ g 6 := by
    have e := congrArg (Nat.cast : ℕ → ZMod 27) (norm_step h 4)
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at a7 v e
    linear_combination (norm := (ring_nf; reduce_mod_char))
      a7 - e - ((3*(q : ZMod 27)+2)*(9*q+5)*(1+3*(3*q+2)))*v
  have u := h.1 6
  rw [show 1+3*(3*q+2)=9*q+7 by ring] at u
  rw [b,show 9*q+7-1=9*q+6 by omega,u,pow_add,pow_mul,show (3:ℕ)^2=9 by norm_num]
  exact Nat.mul_dvd_mul (dvd_refl _) t

/-- For a positive power 3^(e+1), the last exceptional index is one less
than this number. -/
def cut (e : ℕ) := 2 + 9*(e/2)

theorem tail_zero (e n : ℕ) (hn : n ≡ 1 [MOD 3]) (h : cut e ≤ n) :
    3^(e+1) ∣ b n := by
  unfold cut at h
  unfold Nat.ModEq at hn
  let q := n/9
  rcases (show n=9*q+1 ∨ n=9*q+4 ∨ n=9*q+7 by unfold q; omega) with r|r|r
  · rw [r,(block_first q).test]
    omega
  · rw [r]
    exact (pow_dvd_pow 3 (by omega : e+1 ≤ 2*q+2)).trans (block_middle q)
  · rw [r]
    exact (pow_dvd_pow 3 (by omega : e+1 ≤ 2*q+3)).trans (block_last q)

theorem last_exception (e : ℕ) : ¬ 3^(e+1) ∣ b (cut e - 1) := by
  rw [show cut e-1=9*(e/2)+1 by unfold cut; omega,(block_first _).test]
  omega



/-! Formal generating functions. The tree function T is characterized here by
T = X exp(T) and T(0) = 0, i.e. T(X) = -LambertW(-X) at the origin. -/
section FormalSeries
open PowerSeries
noncomputable section

abbrev S := PowerSeries ℚ

def den (j : ℕ) : ℚ := 3^j * (j.factorial : ℚ)
def V (t : ℕ) : S := PowerSeries.mk fun j => (B j t : ℚ) / den j
private def W (c : ℕ) : S := PowerSeries.mk fun j => (((3*j+c)^j : ℕ) : ℚ) / den j

private theorem den_pos (j : ℕ) : 0 < den j := by unfold den; positivity

private theorem den_mul {j n : ℕ} (h : j ≤ n) :
    den n = (n.choose j : ℚ) * den j * den (n-j) := by
  unfold den
  have a : (n.choose j : ℚ) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have t : (3:ℚ)^n = 3^j * 3^(n-j) := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [t,← a]
  ring

private theorem V0 (t : ℕ) : constantCoeff (V t) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,V,coeff_mk]
  simp [B,den]

private theorem q_sum_div {s : Finset ℕ} {f : ℕ → ℚ} (d : ℚ) :
    (∑ i ∈ s, f i) / d = ∑ i ∈ s, f i / d := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

private theorem v_w (t c : ℕ) : V t * W c = W (t+c) := by
  ext n
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (W c) * coeff j (V t)) n]
  simp only [V,W,coeff_mk]
  rw [show 3*n+(t+c)=t+(3*n+c) by omega,← abel c n t, Nat.cast_sum,q_sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have h : k ≤ n := by have := mem_range.mp hk; omega
  have a : (0:ℚ) < n.choose k := by exact_mod_cast Nat.choose_pos h
  have b₁ := den_pos k
  have b₂ := den_pos (n-k)
  rw [den_mul h]
  push_cast
  field_simp

private theorem dV (t : ℕ) : derivative (V t) = C ((t:ℚ)/3) * W (t+3) := by
  ext n
  rw [coeff_derivative,coeff_C_mul,V,W,coeff_mk,coeff_mk, B]
  rw [show t+3*(n+1)=3*n+(t+3) by omega]
  unfold den
  rw [factorial_succ,pow_succ]
  push_cast
  have p : (0:ℚ) < n.factorial := by exact_mod_cast factorial_pos n
  field_simp

private theorem derive_ext {f g : S} (h0 : constantCoeff f = constantCoeff g)
    (h : derivative f = derivative g) : f = g := by
  ext n
  cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using h0
  | succ n =>
    have e := congrArg (coeff n) h
    rw [coeff_derivative,coeff_derivative] at e
    exact mul_right_cancel₀ (by positivity : (n:ℚ)+1 ≠ 0) e

private theorem v_add (r t : ℕ) : V r * V t = V (r+t) := by
  apply derive_ext
  · rw [map_mul,V0,V0,V0,mul_one]
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dV,dV,dV]
  rw [mul_left_comm (V r),v_w,mul_left_comm (V t),v_w,
    show t+(r+3)=r+(t+3) by omega,← add_assoc r t 3,← add_mul,← map_add]
  push_cast
  rw [← add_div,add_comm (t:ℚ)]

def tree : PowerSeries ℚ := X * V 3
def root : PowerSeries ℚ := X * PowerSeries.expand 3 (by norm_num) (V 1)
def series : PowerSeries ℚ := PowerSeries.mk fun n => (b n : ℚ) / n.factorial

theorem root_cube : root ^ 3 = PowerSeries.expand 3 (by norm_num) tree := by
  rw [root,tree,map_mul,PowerSeries.expand_X,mul_pow,← map_pow,pow_succ (V 1) 2,sq,v_add,v_add]

private theorem dTree : derivative tree = W 3 := by
  ext n
  rw [tree,coeff_derivative,coeff_succ_X_mul,V,W,coeff_mk,coeff_mk]
  cases n with
  | zero => simp [B]
  | succ n =>
    rw [B,show 3+3*(n+1)=3*(n+1)+3 by omega]
    push_cast
    ring

private theorem solve_exp {f p : S} (hf : constantCoeff f = 1) (hp : constantCoeff p = 0)
    (h : derivative f = f * derivative p) : f = (exp ℚ).subst p := by
  let g : S := (exp ℚ).subst p
  have hg : constantCoeff g = 1 := by
    unfold g
    rw [constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero hp,
      constantCoeff_exp,map_one]
  have hd : derivative g = g * derivative p := by
    unfold g
    rw [derivative_subst (hg := HasSubst.of_constantCoeff_zero hp),derivative_exp]
  change f = g
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,hf,hg]
    | succ n =>
      apply mul_right_cancel₀ (by positivity : (n:ℚ)+1 ≠ 0)
      rw [← coeff_derivative,← coeff_derivative,h,hd,coeff_mul,coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have := Finset.mem_antidiagonal.mp hij
      rw [ih ij.1 (by omega)]

theorem lambert : constantCoeff tree = 0 ∧ tree = X * (exp ℚ).subst tree := by
  have e : constantCoeff tree = 0 := by simp [tree]
  refine ⟨e,?_⟩
  have t : V 3 = (exp ℚ).subst tree := by
    apply solve_exp (V0 3) e
    rw [dV,dTree,v_w]
    norm_num
  exact congrArg (X * ·) t

private theorem dRoot : derivative root = PowerSeries.expand 3 (by norm_num) (W 1) := by
  ext n
  rw [root,coeff_derivative,coeff_succ_X_mul,coeff_expand,coeff_expand]
  split_ifs with h
  · obtain ⟨k,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 3),V,W,coeff_mk,coeff_mk]
    cases k with
    | zero => simp [B]
    | succ k =>
      rw [B,show 1+3*(k+1)=3*(k+1)+1 by omega]
      push_cast
      ring
  · rw [zero_mul]

private theorem dRoot_coeff (k : ℕ) :
    coeff (3*k) (derivative root) = (weight k : ℚ) / (3*k).factorial := by
  rw [dRoot,coeff_expand_mul,W,coeff_mk,weight,← factorial_cycles,den]
  have t : (0:ℚ) < cycles k := by
    have hh : (0:ℕ) < 3^k * k.factorial * cycles k := by rw [factorial_cycles]; positivity
    exact_mod_cast Nat.pos_of_ne_zero (show cycles k ≠ 0 by
        intro hc; rw [hc,mul_zero] at hh; omega)
  push_cast
  field_simp

private theorem product_sum (n : ℕ) :
    coeff n (derivative root * series) = ∑ k ∈ range (n/3+1),
      (weight k : ℚ) / (3*k).factorial * ((b (n-3*k) : ℚ) / (n-3*k).factorial) := by
  let s := (range (n/3+1)).image (fun i : ℕ => 3*i)
  have hs : s ⊆ range (n+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact mem_range.mpr (by have := mem_range.mp hi; omega)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (derivative root) * coeff j series) n]
  rw [← Finset.sum_subset hs]
  · unfold s
    rw [sum_image (by intro a _ b _ h; change 3*a = 3*b at h; omega : Set.InjOn (fun i : ℕ => 3*i) ↑(range (n/3+1)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dRoot_coeff,series,coeff_mk]
  · intro i hi h
    have h3 : ¬ 3 ∣ i := by
      rintro ⟨j,rfl⟩
      exact h (Finset.mem_image.mpr ⟨j,mem_range.mpr (by have := mem_range.mp hi; omega),rfl⟩)
    rw [dRoot,coeff_expand_of_not_dvd _ _ _ h3,zero_mul]

theorem egf : series = (exp ℚ).subst root := by
  apply solve_exp
  · rw [← coeff_zero_eq_constantCoeff_apply,series,coeff_mk,recurrence.1]
    norm_num
  · simp [root]
  rw [mul_comm]
  ext n
  rw [coeff_derivative,product_sum,series,coeff_mk,recurrence.2,factorial_succ,
    Nat.cast_sum,q_sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hj : 3*k ≤ n := by have := mem_range.mp hk; omega
  have t : (n.choose (3*k) : ℚ) * (3*k).factorial * (n-3*k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hp : (0:ℚ) < n.choose (3*k) := by exact_mod_cast Nat.choose_pos hj
  push_cast
  rw [← t]
  field_simp

theorem formal_description :
    constantCoeff tree = 0 ∧ tree = X * (exp ℚ).subst tree ∧
    root ^ 3 = PowerSeries.expand 3 (by norm_num) tree ∧
    coeff 1 root = 1 ∧
    ∀ n, (b n : ℚ) = (n.factorial : ℚ) * coeff n ((exp ℚ).subst root) := by
  refine ⟨lambert.1,lambert.2,root_cube,?_,?_⟩
  · rw [root,coeff_succ_X_mul 0,coeff_zero_eq_constantCoeff_apply,constantCoeff_expand,V0]
  · intro n
    rw [← egf,series,coeff_mk,mul_div_cancel₀ _ (by positivity)]
end
end FormalSeries


/-- Positive periods will be considered separately from the start index. -/
def Repeats (c : ℕ → ℕ) (m p N : ℕ) := ∀ n ≥ N, c (n+p) ≡ c n [MOD m]

theorem Repeats.multiple {m p N : ℕ} {c : ℕ → ℕ} (h : Repeats c m p N) (i : ℕ) :
    Repeats c m (p*i) N := by
  intro n hn
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    rw [mul_add,mul_one,← add_assoc]
    exact (h (n+p*i) (by omega)).trans ih

private theorem zero_parameter (n : ℕ) : F 0 n = 1 := by
  induction n using induction3 with
  | h0 | h1 | h2 => simp
  | hs n _ h => rw [step,h]; simp

theorem coprime_period (m : ℕ) (hm : m.Coprime 3) : Repeats b m m 0 := by
  intro n _
  have h : n+m ≡ n [MOD m] := by simp [Nat.ModEq]
  unfold b
  apply (parameter h _).trans
  cases n with
  | zero => rw [zero_parameter,zero_parameter]
  | succ n =>
    rw [show n+1+m-1=m+n by omega,Nat.add_sub_cancel]
    apply (shift (n+1) m n).trans
    simpa only [one_mul] using (coprime_base (n+1) m hm).mul_right (F (n+1) n)

private theorem stable_unit (e n : ℕ) (hn : ¬ n ≡ 1 [MOD 3]) :
    b (n+2*3^(e+1)) ≡ b n [MOD 3^(e+1)] := by
  have h : n+2*3^(e+1) ≡ n [MOD 3^(e+1)] := by simp [Nat.ModEq]
  unfold b
  apply (parameter h _).trans
  cases n with
  | zero => rw [zero_parameter,zero_parameter]
  | succ n =>
    rw [show n+1+2*3^(e+1)-1=2*3^(e+1)+n by omega,Nat.add_sub_cancel]
    exact double_shift (n+1) _ n (sq_power (n+1) e hn)

theorem period_pow (e : ℕ) : Repeats b (3^(e+1)) (2*3^(e+1)) (cut e) := by
  intro n h
  by_cases hn : n ≡ 1 [MOD 3]
  · have t : 3 ∣ 2*3^(e+1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
    have hs := ((t.modEq_zero_nat).add_left n).trans hn
    exact (tail_zero e _ hs (by omega)).modEq_zero_nat.trans (tail_zero e n hn h).zero_modEq_nat
  · exact stable_unit e n hn

theorem period_mixed (e d : ℕ) (hd : d.Coprime 3) :
    Repeats b (3^(e+1)*d) (2*(3^(e+1)*d)) (cut e) := by
  intro n hn
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (hd.symm.pow_left (e+1))]
  constructor
  · rw [← mul_assoc]
    exact (period_pow e).multiple d n hn
  · rw [← mul_assoc,mul_comm (2*3^(e+1)) d]
    exact (coprime_period d hd).multiple _ n (by omega)

theorem first_index {e d p N : ℕ} (hp : 0 < p) (h : Repeats b (3^(e+1)*d) p N) :
    cut e ≤ N := by
  by_contra! hn
  have t : cut e - 1 + p*3 ≡ 1 [MOD 3] := by unfold Nat.ModEq cut; omega
  have v := tail_zero e _ t (by omega)
  have s := (h.multiple 3 (cut e-1) (by omega)).of_dvd (dvd_mul_right (3^(e+1)) d)
  exact last_exception e (Nat.modEq_zero_iff_dvd.mp (s.symm.trans v.modEq_zero_nat))

theorem general {c : ℕ → ℕ} (h : Manyama c) (m : ℕ) (hm : 0 < m) :
    ∃ N, Repeats c m (2*m) N ∧ ∀ p S, 0 < p → Repeats c m p S → N ≤ S := by
  rw [identify h]
  obtain ⟨s,d,hd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 3 (by norm_num)
  have co := (Nat.prime_three.coprime_iff_not_dvd.mpr hd).symm
  cases s with
  | zero =>
    rw [pow_zero,one_mul,mul_comm 2 d]
    exact ⟨0,(coprime_period d co).multiple 2,fun _ _ _ _ => Nat.zero_le _⟩
  | succ e => exact ⟨cut e,period_mixed e d co,fun _ _ hp h => first_index hp h⟩


private theorem probe_two (m : ℕ) (hm : 3 ∣ m) (hp : 3 ≤ m) :
    (b (m+2) : ZMod (3*m)) = (1+2*(m : ZMod (3*m))) * F (m+2) m := by
  have h : F (m+2) (m-2) ≡ F (m+2) (m-3) [MOD 3] := by
    have e : (↑(m-3) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
    rw [← ZMod.natCast_eq_natCast_iff,show m-2=m-3+1 by omega,jump,e]
    simp
  have hs := shift (m+2) 3 (m-3)
  rw [show 3+(m-3)=m by omega,step (m+2) 0,F2,F0] at hs
  have h' : 2 * F (m+2) m ≡ F (m+2) (m-3) [MOD 3] := by
    apply (hs.mul_left 2).trans
    rw [← mul_assoc]
    have r : 2*(1+(0+2)*(0+1)*(m+2)*1) ≡ 1 [MOD 3] := by
      unfold Nat.ModEq
      simp only [zero_add,mul_one]
      omega
    simpa only [one_mul] using r.mul_right (F (m+2) (m-3))
  have e := mul3 (m := m) (h.trans h'.symm)
  rw [b,show m+2-1=m+1 by omega,jump]
  push_cast at e ⊢
  obtain ⟨t,q⟩ := vanish3 hm
  linear_combination ((m : ZMod (3*m))-1)*(m+2)*e +
    2*((m : ZMod (3*m))+1)*F (m+2) m*q - 2*(F (m+2) m : ZMod (3*m))*t

private theorem probe_five (m : ℕ) (hm : 3 ∣ m) (hp : 3 ≤ m) :
    (b (m+5) : ZMod (3*m)) = 41 * (F (m+5) m : ZMod (3*m)) := by
  have h := plus_five m (m+5) hm hp
  rw [step (m+5) (m+2)] at h
  push_cast at h
  rw [plus_two m (m+5) hm hp] at h
  rw [b,show m+5-1=m+4 by omega]
  obtain ⟨t,q⟩ := vanish3 hm
  linear_combination h - 9*(F (m+5) m : ZMod (3*m))*t -
    (12+(m : ZMod (3*m)))*F (m+5) m*q

theorem two_positions (p : ℕ) (h : 3 ∣ p) (hp : 3 ≤ p) :
    b (p+5) ≡ (41+p)*b (p+2) [MOD 3*p] := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,probe_five p h hp,
    probe_two p h hp,weight_link p h hp]
  push_cast
  obtain ⟨t,q⟩ := vanish3 h
  linear_combination -(F (p+2) p : ZMod (3*p))*(14*t+2*q)

private theorem div_three {e p N : ℕ} (h : Repeats b (3^(e+1)) p N) : 3 ∣ p := by
  by_contra h3
  let n := 3*N+4
  have hn : n ≡ 1 [MOD 3] := by unfold n Nat.ModEq; omega
  have hn' : ¬ n+p ≡ 1 [MOD 3] := by unfold Nat.ModEq at hn ⊢; omega
  have he := (h n (by unfold n; omega)).of_dvd (show 3 ∣ 3^(e+1) from
    dvd_pow_self 3 (Nat.succ_ne_zero _))
  have s : 3 ∣ b n := tail_zero 0 n hn (by unfold n cut; omega)
  have t := ((he.trans s.modEq_zero_nat).pow 2).symm.trans (unit_three (n+p) (n+p-1) hn')
  norm_num [Nat.ModEq] at t

private theorem repeat_unit {n : ℕ} (hn : ¬ n ≡ 1 [MOD 3]) (e r : ℕ) :
    b (n+2*3^(e+1)*r) ≡ b n [MOD 3^(e+1)] := by
  induction r with
  | zero => simp [Nat.ModEq]
  | succ r ih =>
    rw [mul_add,mul_one,← add_assoc]
    have d : 3 ∣ 2*3^(e+1)*r :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _) _
    have g : n+2*3^(e+1)*r ≡ n [MOD 3] := d.modEq_zero_nat.add_left _
    exact (stable_unit e _ (fun a => hn (g.symm.trans a))).trans ih

private theorem pull_back {e p N : ℕ} (h : Repeats b (3^(e+1)) p N)
    (n : ℕ) (hn : ¬ n ≡ 1 [MOD 3]) : b (p+n) ≡ b n [MOD 3^(e+1)] := by
  have hp := div_three h
  have hs : ¬ p+n ≡ 1 [MOD 3] := by unfold Nat.ModEq at hn ⊢; omega
  have e1 : N ≤ 2*3^(e+1)*N := Nat.le_mul_of_pos_left N (by positivity)
  have g := h (n+2*3^(e+1)*N) (by omega)
  rw [show n+2*3^(e+1)*N+p=p+n+2*3^(e+1)*N by ring] at g
  exact (repeat_unit hs e N).symm.trans (g.trans (repeat_unit hn e N))

private theorem two_five : b 2 = 1 ∧ b 5 = 41 := by
  constructor
  · exact F1 _
  · change F 5 4 = 41
    rw [step 5 1,step 5 0,F2,F1,F0]

theorem div_least {e p N : ℕ} (hp : 0 < p) (h : Repeats b (3^(e+1)) p N) :
    2*3^(e+1) ∣ p := by
  have v := div_three h
  have e2 := pull_back h 2 (by norm_num [Nat.ModEq])
  have e5 := pull_back h 5 (by norm_num [Nat.ModEq])
  rw [two_five.1] at e2
  rw [two_five.2] at e5
  have witness' := two_positions p v (by omega)
  have dv (j : ℕ) (hj : j ≤ e+1) : 3^j ∣ p := by
    induction j with
    | zero => simp
    | succ j ih =>
      have d := ih (by omega)
      have w : 3^(j+1) ∣ 3*p := by rw [pow_succ']; exact Nat.mul_dvd_mul_left 3 d
      have k := pow_dvd_pow 3 hj
      have eq := ((e5.of_dvd k).symm.trans (witness'.of_dvd w)).trans
        ((e2.of_dvd k).mul_left (41+p))
      rw [mul_one] at eq
      rw [← Nat.modEq_zero_iff_dvd]
      exact Nat.ModEq.add_left_cancel' 41 (by simpa using eq.symm)
  have even : 2 ∣ p := by
    by_contra hn
    have eq := e2.of_dvd (show 3 ∣ 3^(e+1) from dvd_pow_self 3 (by omega))
    have r : p+2=5+2*3^(0+1)*(p/6) := by norm_num; omega
    rw [r] at eq
    have a5 := repeat_unit (n := 5) (by norm_num [Nat.ModEq]) 0 (p/6)
    rw [two_five.2] at a5
    have := eq.symm.trans a5
    norm_num [Nat.ModEq] at this
  exact ((show Nat.Coprime 2 3 by norm_num).pow_right _).mul_dvd_of_dvd_of_dvd even
    (dv _ le_rfl)


/-- Classification for the sequence given by the published recurrence. -/
theorem exact_periods {c : ℕ → ℕ} (h : Manyama c) (e p N : ℕ) (hp : 0 < p) :
    Repeats c (3^(e+1)) p N ↔ 2*3^(e+1) ∣ p ∧ cut e ≤ N := by
  rw [identify h]
  constructor
  · intro h
    refine ⟨div_least hp h,first_index (d := 1) hp ?_⟩
    simpa using h
  · rintro ⟨⟨r,rfl⟩,hN⟩
    exact fun n hn => (period_pow e).multiple r n (hN.trans hn)

/-- The example in the entry has the right length but the wrong starting index. -/
theorem mod_three {c : ℕ → ℕ} (h : Manyama c) (p N : ℕ) (hp : 0 < p) :
    Repeats c 3 p N ↔ 6 ∣ p ∧ 2 ≤ N := exact_periods h 0 p N hp

theorem corrected_start {c : ℕ → ℕ} (h : Manyama c) :
    ¬ Repeats c 3 6 1 ∧ Repeats c 3 6 2 := by
  rw [mod_three h 6 1 (by norm_num),mod_three h 6 2 (by norm_num)]
  norm_num

#print axioms a362292
#print axioms abel
#print axioms recurrence
#print axioms identify
#print axioms formal_description
#print axioms tail_zero
#print axioms last_exception
#print axioms period_mixed
#print axioms first_index
#print axioms general
#print axioms two_positions
#print axioms exact_periods
#print axioms corrected_start

end BalaOnset
end
