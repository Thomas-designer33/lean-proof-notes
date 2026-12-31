/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A224069, the inverse of A111636. The first four coefficients
  below the leading term force a negative moment determinant from n = 219 on.
-/
module
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BalaRoots
open Polynomial Finset
noncomputable section

/-- Entry of the original lower triangular matrix. -/
def w (n k : ℕ) : ℝ := (n.choose k : ℝ) * 2^(k*(n-k))

def col : ℕ → ℝ
  | 0 => 1
  | n+1 => - ∑ j : Fin (n+1), w (n+1) j * col j
termination_by n => n
decreasing_by exact j.isLt

def entry (n k : ℕ) : ℝ := w n k * col (n-k)

def row (n : ℕ) : ℝ[X] := ∑ k ∈ range (n+1), monomial k (entry n k)

variable {n k j : ℕ}

@[simp] theorem diag (n : ℕ) : w n n = 1 := by simp [w]

private theorem below (h : n < k) : entry n k = 0 := by
  simp [entry,w,Nat.choose_eq_zero_of_lt h]

theorem coeff_row (n k : ℕ) : (row n).coeff k = entry n k := by
  by_cases h : k ≤ n
  · simp [row,coeff_monomial,Finsupp.single_apply,h]
  simp [row,coeff_monomial,Finsupp.single_apply,h,below (by omega : n < k)]

private theorem convolution (n : ℕ) :
    ∑ k ∈ range (n+1), w n k * col k = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [col]
  | succ n =>
    have he : col (n+1) = - ∑ k ∈ range (n+1), w (n+1) k * col k := by
      rw [col, ← Fin.sum_univ_eq_sum_range]
    rw [sum_range_succ, diag, one_mul]
    nth_rw 1 [he]
    simp

private theorem middle (a b c : ℕ) :
    w (a+b+c) (a+b) * w (a+b) a = w (a+b+c) a * w (b+c) b := by
  unfold w
  rw [mul_mul_mul_comm, ← Nat.cast_mul, Nat.choose_mul (by omega : a ≤ a+b),
    show a+b+c-a=b+c by omega, show a+b-a=b by omega,
    show a+b+c-(a+b)=c by omega, show b+c-b=c by omega,
    Nat.cast_mul, mul_mul_mul_comm (↑((a+b+c).choose a) : ℝ) (2^(a*(b+c))), ← pow_add, ← pow_add]
  ring

/-- Direct verification that the displayed row coefficients invert A111636. -/
theorem inverse (n k : ℕ) :
    ∑ j ∈ range (n+1), w n j * entry j k = if k = n then 1 else 0 := by
  by_cases h : k ≤ n
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have hz : ∑ j ∈ range k, w (k+d) j * entry j k = 0 :=
      sum_eq_zero fun j hj => by rw [below (mem_range.mp hj),mul_zero]
    rw [Nat.add_assoc k d 1,sum_range_add,hz,zero_add]
    calc
      _ = w (k+d) k * ∑ j ∈ range (d+1), w d j * col j := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.mp hj))
        rw [entry, Nat.add_sub_cancel_left, ← mul_assoc, ← Nat.add_assoc, middle,
          mul_assoc]
      _ = _ := by
        rw [convolution]
        by_cases hd : d = 0
        · simp [hd]
        · simp [hd]
  rw [ite_eq_right (by omega : k ≠ n)]
  exact sum_eq_zero fun j hj => by
    have := mem_range.mp hj
    rw [below (by omega : j < k),mul_zero]

theorem recurrence (n : ℕ) :
    row n = X^n - ∑ j ∈ range n, C (w n j) * row j := by
  have he : ∑ j ∈ range (n+1), C (w n j) * row j = X^n := by
    ext k
    simpa [coeff_C_mul, coeff_row,coeff_X_pow] using inverse n k
  rw [sum_range_succ,diag,map_one,one_mul] at he
  exact eq_sub_of_add_eq (by rw [add_comm, he])

private theorem top (n : ℕ) : (row n).coeff n = 1 := by
  simp [coeff_row, entry, col]

private theorem upper (n : ℕ) : (row n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => by rw [coeff_row,below hk]

theorem degree_row (n : ℕ) : (row n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (upper n) (by rw [top]; norm_num)

theorem monic_row (n : ℕ) : (row n).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one n (upper n) (top n)

#print axioms inverse
#print axioms recurrence
#print axioms degree_row
#print axioms monic_row

private theorem col_succ (n : ℕ) :
    col (n+1) = - ∑ k ∈ range (n+1), w (n+1) k * col k := by
  rw [col,← Fin.sum_univ_eq_sum_range]

private theorem initial : col 1 = -1 ∧ col 2 = 3 ∧ col 3 = -25 ∧ col 4 = 543 := by
  have h₀ : col 0 = 1 := by rw [col]
  have h₁ : col 1 = -1 := by
    rw [col_succ 0]
    norm_num [w,h₀]
  have h₂ : col 2 = 3 := by
    rw [col_succ 1]
    norm_num [sum_range_succ,w,h₀,h₁,Nat.choose]
  have h₃ : col 3 = -25 := by
    rw [col_succ 2]
    norm_num [sum_range_succ,w,h₀,h₁,h₂,Nat.choose]
  refine ⟨h₁,h₂,h₃,?_⟩
  rw [col_succ 3]
  norm_num [sum_range_succ,w,h₀,h₁,h₂,h₃,Nat.choose]

private theorem esucc (s : Multiset ℝ) (x : ℝ) (i : ℕ) :
    (x ::ₘ s).esymm (i+1) = s.esymm (i+1) + x * s.esymm i := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons,Multiset.map_add,
    Multiset.sum_add, Multiset.map_map,Function.comp_def,Multiset.prod_cons,
    Multiset.sum_map_mul_left]

/-! ## A necessary inequality for the first four elementary symmetric functions. -/

def moment (s : Multiset ℝ) (k : ℕ) : ℝ := (s.map (fun x => x^k)).sum

theorem newton (s : Multiset ℝ) :
    moment s 2 = s.esymm 1 ^ 2 - 2 * s.esymm 2 ∧
    moment s 3 = s.esymm 1 ^ 3 - 3 * s.esymm 1 * s.esymm 2 + 3 * s.esymm 3 ∧
    moment s 4 = s.esymm 1 ^ 4 - 4 * s.esymm 1 ^ 2 * s.esymm 2 + 2 * s.esymm 2 ^ 2
      + 4 * s.esymm 1 * s.esymm 3 - 4 * s.esymm 4 := by
  induction s using Multiset.induction_on with
  | empty =>
    have h₀ (j : ℕ) (hj : 0 < j) : (0:Multiset ℝ).esymm j = 0 :=
      Multiset.esymm_of_card_lt (by simpa using hj)
    norm_num [moment, h₀ 1 (by norm_num), h₀ 2 (by norm_num),
      h₀ 3 (by norm_num),h₀ 4 (by norm_num)]
  | cons x s ih =>
    have ha (k : ℕ) : moment (x ::ₘ s) k = x^k + moment s k := by simp [moment]
    rw [ha,ha,ha,esucc s x 3,esucc s x 2,esucc s x 1,esucc s x 0,
      Multiset.esymm_zero,ih.1,ih.2.1,ih.2.2]
    exact ⟨by ring,by ring,by ring⟩

private theorem squares (s : Multiset ℝ) (a b : ℝ) :
    0 ≤ a^2 * moment s 4 - 2*a*b * moment s 3 + b^2 * moment s 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [moment]
  | cons x s ih =>
    have ha (k : ℕ) : moment (x ::ₘ s) k = x^k + moment s k := by simp [moment]
    rw [ha,ha,ha]
    linear_combination ih + sq_nonneg (a*x^2-b*x)

theorem determinant (s : Multiset ℝ) (hs : 0 < moment s 2) :
    0 ≤ moment s 2 * moment s 4 - moment s 3 ^ 2 := by
  apply nonneg_of_mul_nonneg_right _ hs
  linear_combination squares s (moment s 2) (moment s 3)

#print axioms newton
#print axioms determinant

/-! ## Reading the top four coefficients at the natural scale. -/

def scale (n : ℕ) : ℝ := 2^(n-1)

private theorem weight (hk : 1 ≤ k) (hkn : k ≤ n) :
    w n (n-k) * 2^(k*(k-1)) = (n.choose k:ℝ) * scale n ^ k := by
  have he : (n-k)*k + k*(k-1) = (n-1)*k := by
    rw [mul_comm k (k-1),← add_mul,show n-k+(k-1) = n-1 by omega]
  unfold w scale
  rw [Nat.choose_symm hkn, show n-(n-k)=k by omega,
    mul_assoc,← pow_add,← pow_mul,he]

private theorem sym (h : (row n).Splits) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (row n).roots.esymm k * 2^(k*(k-1)) =
    (-1)^k * col k * n.choose k * scale n ^ k := by
  have hv := coeff_eq_esymm_roots_of_splits h (k := n-k)
    (by rw [degree_row]; omega)
  rw [degree_row, (monic_row n).leadingCoeff, one_mul, coeff_row, entry,
    show n-(n-k) = k by omega] at hv
  calc
    _ = (-1)^k * (w n (n-k)*col k) * 2^(k*(k-1)) := by
      rw [hv, ← mul_assoc, ← mul_pow]
      norm_num
    _ = (-1)^k * col k * (w n (n-k)*2^(k*(k-1))) := by ring
    _ = _ := by rw [weight hk hkn]; ring

private theorem choose_step (h : k ≤ n) :
    ((n.choose (k+1):ℕ):ℝ) * ((k:ℝ)+1) = n.choose k * ((n:ℝ)-k) := by
  exact_mod_cast (show ((n.choose (k+1):ℕ):ℝ) * (((k+1:ℕ):ℝ)) =
      n.choose k * ((n-k:ℕ):ℝ) by exact_mod_cast Nat.choose_succ_right_eq n k)

private theorem choose_values (hn : 4 ≤ n) :
    (n.choose 2:ℝ) = n*((n:ℝ)-1)/2 ∧
    (n.choose 3:ℝ) = n*((n:ℝ)-1)*(n-2)/6 ∧
    (n.choose 4:ℝ) = n*((n:ℝ)-1)*(n-2)*(n-3)/24 := by
  have a := choose_step (n := n) (k := 1) (by omega)
  have b := choose_step (n := n) (k := 2) (by omega)
  have c := choose_step (n := n) (k := 3) (by omega)
  norm_num at a b c
  have e₂ : (n.choose 2:ℝ) = n*((n:ℝ)-1)/2 := by linarith
  rw [e₂] at b
  have e₃ : (n.choose 3:ℝ) = n*((n:ℝ)-1)*(n-2)/6 := by linarith
  rw [e₃] at c
  exact ⟨e₂,e₃,by linarith⟩

theorem moments (h : (row n).Splits) (hn : 4 ≤ n) :
    moment (row n).roots 2 = scale n ^ 2 * (n:ℝ) * (n+3) / 4 ∧
    moment (row n).roots 3 = scale n ^ 3 * (n:ℝ) * (9*(n:ℝ)^2+69*n+50) / 128 ∧
    moment (row n).roots 4 = scale n ^ 4 * (n:ℝ) *
      (481*(n:ℝ)^3+7098*(n:ℝ)^2+13739*n+3258) / 24576 := by
  have e₁ := sym (k := 1) h (by omega) (by omega)
  have e₂ := sym (k := 2) h (by omega) (by omega)
  have e₃ := sym (k := 3) h (by omega) (by omega)
  have e₄ := sym (k := 4) h (by omega) hn
  obtain ⟨b₁,b₂,b₃,b₄⟩ := initial
  obtain ⟨c₂,c₃,c₄⟩ := choose_values hn
  norm_num [b₁,b₂,b₃,b₄,c₂,c₃,c₄] at e₁ e₂ e₃ e₄
  obtain ⟨p₂,p₃,p₄⟩ := newton (row n).roots
  rw [p₂,p₃,p₄,e₁,(eq_div_iff (by norm_num : (4:ℝ) ≠ 0)).mpr e₂,
    (eq_div_iff (by norm_num : (64:ℝ) ≠ 0)).mpr e₃, (eq_div_iff (by norm_num : (4096:ℝ) ≠ 0)).mpr e₄]
  exact ⟨by ring,by ring,by ring⟩

#print axioms moments

/-- An exact obstruction.  The cubic on the right has positive coefficients
when written in powers of x - 219. -/
private theorem obstruction (x : ℝ) (hx : 219 ≤ x) :
    0 < 5*x^3 - 1084*x^2 - 2151*x - 5226 := by
  have hx' : 0 ≤ x-219 := by linarith
  rw [show 5*x^3 - 1084*x^2 - 2151*x - 5226 =
      5*(x-219)^3 + 2201*(x-219)^2 + 242472*(x-219) + 51276 by ring]
  positivity

theorem not_split (hn : 219 ≤ n) : ¬ (row n).Splits := by
  intro h
  obtain ⟨a,b,c⟩ := moments h (by omega)
  have hx : (219:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hn₁ : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hs : 0 < scale n := by unfold scale; positivity
  have hu := determinant (row n).roots (by rw [a]; positivity)
  rw [a,b,c] at hu
  have hv := obstruction n hx
  have hw : 0 < scale n ^ 6 * (n:ℝ)^2 * (n-1) *
      (5*(n:ℝ)^3-1084*(n:ℝ)^2-2151*n-5226) := by positivity
  suffices absurdity : (0:ℝ) < 0 from lt_irrefl _ absurdity
  linear_combination 98304 * hu + hw

theorem fewer_real_roots (hn : 219 ≤ n) : (row n).roots.card < n := by
  have hlt : (row n).roots.card < (row n).natDegree :=
    lt_of_le_of_ne (card_roots' (row n)) (mt splits_iff_card_roots.mpr (not_split hn))
  simpa [degree_row] using hlt

#print axioms not_split
#print axioms fewer_real_roots

end
end BalaRoots
end
