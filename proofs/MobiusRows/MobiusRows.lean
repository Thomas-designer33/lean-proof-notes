/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Gevorg Hmayakyan, OEIS A266378, both row conjectures.
  https://oeis.org/A266378 and https://ghmath.files.wordpress.com/2010/06/mobius.pdf
  Row index n=r+2. All polynomials and power series are formal.
-/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MobiusRows
open Finset Polynomial ArithmeticFunction

abbrev P := Polynomial ℚ
def mu (m : ℕ) : ℚ := (moebius m : ℤ)
def J (m : ℕ) : P := ∑ j ∈ range m, X^j
/-- Mahonian product through the factor [r+1]. -/
def T : ℕ → P
  | 0 => 1
  | r+1 => J (r+2)*T r
/-- The numerator recurrence (***) including the auxiliary initial row n=2. -/
def A : ℕ → P
  | 0 => -1
  | r+1 => J (r+2)*A r - C (mu (r+2))*X*T r
def D (r : ℕ) := r*(r+1)/2
def width (r : ℕ) := r*(r-1)/2

theorem D_succ (r : ℕ) : D (r+1) = r+1+D r := by
  unfold D
  rw [show (r+1)*(r+1+1) = 2*(r+1)+r*(r+1) by ring]
  omega

theorem D_width (r : ℕ) : D r = r+width r := by
  cases r with
  | zero => rfl
  | succ r => rw [D_succ]; simp only [width,D,Nat.add_sub_cancel,mul_comm r]

theorem J_deg (r : ℕ) : (J (r+1)).natDegree ≤ r := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

theorem J_coeff (r j : ℕ) : (J (r+1)).coeff j = if j≤r then 1 else 0 := by
  simp [J,coeff_X_pow]

theorem J_rev (r : ℕ) : reflect r (J (r+1)) = J (r+1) := by
  ext j
  rw [coeff_reflect,J_coeff,J_coeff]
  by_cases h : j ≤ r
  · rw [revAt_le h]; simp [h]
  · rw [revAt_eq_self_of_lt (by omega)]

theorem T_deg (r : ℕ) : (T r).natDegree ≤ D r := by
  induction r with
  | zero => simp [T]
  | succ r ih =>
    rw [T,D_succ]
    exact natDegree_mul_le.trans (Nat.add_le_add (J_deg _) ih)

theorem T_rev (r : ℕ) : reflect (D r) (T r) = T r := by
  induction r with
  | zero => simp [D,T]
  | succ r ih =>
    rw [T,D_succ,reflect_mul _ _ (J_deg _) (T_deg _),J_rev,ih]

theorem CX_deg (a : ℚ) (r : ℕ) : (C a * X).natDegree ≤ r+1 := by
  exact natDegree_mul_le.trans (by simp)

theorem A_deg (r : ℕ) : (A r).natDegree ≤ D r := by
  induction r with
  | zero => simp [A]
  | succ r ih =>
    rw [A,D_succ]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (J_deg _) ih))
      (natDegree_mul_le.trans (Nat.add_le_add (CX_deg _ _) (T_deg _))))

theorem A_rev (r : ℕ) : reflect (D (r+1)) (A (r+1)) =
    J (r+2)*reflect (D r) (A r) - C (mu (r+2))*X^r*T r := by
  rw [A,D_succ,reflect_sub,reflect_mul _ _ (J_deg _) (A_deg _),
    reflect_mul _ _ (CX_deg _ _) (T_deg _),J_rev,T_rev]
  congr 2
  simpa only [pow_one] using (reflect_C_mul_X_pow (c:=mu (r+2)) (r+1) 1).trans
    (by rw [revAt_le (by omega),Nat.add_sub_cancel])

section Series
open PowerSeries
abbrev S := PowerSeries ℚ

def G (j : ℕ) : S := PowerSeries.mk fun m => if j∣m ∧ m≠0 then 1 else 0
def residual (r : ℕ) : S :=
  PowerSeries.X - ∑ j ∈ Icc 1 (r+1), PowerSeries.C (mu j)*G j

theorem geometric {j : ℕ} (hj : 0<j) :
    (1-PowerSeries.X^j)*G j = PowerSeries.X^j := by
  ext m
  rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_X_pow]
  simp only [G,PowerSeries.coeff_mk]
  rcases lt_trichotomy m j with h | rfl | h
  · have hn : ¬ (j∣m ∧ m≠0) := fun ⟨hd,h0⟩ => h.not_ge (Nat.le_of_dvd (by omega) hd)
    simp [hn,h.not_ge,h.ne]
  · simp [hj.ne']
  · simp [h.le, Nat.dvd_sub_iff_left h.le (dvd_refl j),show m≠0 by omega,show m-j≠0 by omega,h.ne']

theorem residual_succ (r : ℕ) :
    residual (r+1) = residual r - PowerSeries.C (mu (r+2))*G (r+2) := by
  rw [residual,residual,sum_Icc_succ_top (by omega)]
  ring

theorem mu_sum (m : ℕ) : ∑ i ∈ m.divisors, mu i = if m=1 then 1 else 0 := by
  have h : ∑ i ∈ m.divisors, moebius i = if m=1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  simp only [mu,← Int.cast_sum,h]
  split <;> simp

theorem vanish (r : ℕ) : PowerSeries.X^(r+2) ∣ residual r := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [residual,map_sub,PowerSeries.coeff_X,map_sum,sub_eq_zero,← mu_sum]
  simp only [PowerSeries.coeff_C_mul,G,PowerSeries.coeff_mk,mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  have hf : (Icc 1 (r+1)).filter (fun i => i∣m ∧ m≠0) = m.divisors := by
    ext i
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    have : 0<m := by omega
    exact ⟨Nat.pos_of_dvd_of_pos h.1 this, (Nat.le_of_dvd this h.1).trans (by omega)⟩
  rw [hf]

abbrev z : S := PowerSeries.X

theorem link (r : ℕ) :
    z^2 * (reflect (D r) (A r) : S) = (T r : S)*(1-z)*residual r := by
  induction r with
  | zero =>
    have h := geometric (j:=1) (by omega)
    rw [pow_one] at h
    simp [A,D,T,residual,mu,z]
    linear_combination h
  | succ r ih =>
    have e : (J (r+2) : S)*(1-z) = 1-z^(r+2) := by
      simpa only [z,J,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_pow,
        Polynomial.coe_X,Polynomial.coe_one] using
        congrArg (fun p : P => (p : S)) (geom_sum_mul_neg (Polynomial.X : P) (r+2))
    have t : (J (r+2) : S)*(1-z)*G (r+2) = z^(r+2) := by
      rw [e]; exact geometric (by omega)
    rw [A_rev,T,residual_succ]
    simp only [Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,Polynomial.coe_X]
    unfold z at *
    linear_combination (J (r+2) : S)*ih +
      PowerSeries.C (mu (r+2))*(T r : S)*t

theorem T_zero (r : ℕ) : (T r).coeff 0 = 1 := by
  induction r with
  | zero => simp [T]
  | succ r ih => rw [T,Polynomial.mul_coeff_zero,J_coeff,ih]; simp

theorem lead (r : ℕ) : PowerSeries.coeff (r+2) (residual r) = mu (r+2) := by
  have e := PowerSeries.X_pow_dvd_iff.mp (vanish (r+1)) (r+2) (by omega)
  rw [residual_succ,map_sub,PowerSeries.coeff_C_mul,sub_eq_zero] at e
  simpa [G] using e

theorem edge (r : ℕ) :
    (A r).natDegree ≤ width r ∧ (A r).coeff (width r) = mu (r+2) := by
  obtain ⟨q,hq⟩ := vanish r
  have h : z^2 * (reflect (D r) (A r) : S) =
      z^(r+2)*((T r : S)*(1-z)*q) := by
    rw [link,hq]
    unfold z
    ring
  have w := D_width r
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    by_cases hd : j ≤ D r
    · have e := congrArg (PowerSeries.coeff (D r-j+2)) h
      dsimp only [z] at e
      rw [PowerSeries.coeff_X_pow_mul,Polynomial.coeff_coe,coeff_reflect,
        revAt_le (by omega),Nat.sub_sub_self hd,PowerSeries.coeff_X_pow_mul',
        ite_eq_right (by omega)] at e
      exact e
    · exact coeff_eq_zero_of_natDegree_lt ((A_deg r).trans_lt (by omega))
  · have e := congrArg (PowerSeries.coeff (r+2)) h
    dsimp only [z] at e
    have a : PowerSeries.constantCoeff q = mu (r+2) := by
      have v := lead r
      rw [hq,PowerSeries.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] at v
      exact v
    rw [PowerSeries.coeff_X_pow_mul,Polynomial.coeff_coe,coeff_reflect,
      revAt_le (by omega),show D r-r=width r by omega,PowerSeries.coeff_X_pow_mul',
      ite_eq_left le_rfl,Nat.sub_self,PowerSeries.coeff_zero_eq_constantCoeff_apply] at e
    have b : PowerSeries.constantCoeff (T r : S) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,T_zero]
    simpa only [map_mul,map_sub,map_one,PowerSeries.constantCoeff_X,b,a,sub_zero,one_mul] using e
end Series


theorem initial (r : ℕ) : (A r).coeff 0 = -1 := by
  induction r with
  | zero => simp [A]
  | succ r ih =>
    rw [A,coeff_sub,mul_coeff_zero,mul_coeff_zero,J_coeff,coeff_mul_X_zero,
      ih,ite_eq_left (Nat.zero_le _),zero_mul,sub_zero,one_mul]

/-- Multiplication by 1-X recovers the difference recurrence in A266378.
    The preceding row's terminal coefficient supplies the correction. -/
theorem step (r : ℕ) :
    (1-X)*A (r+1) = (1-X^(r+2))*A r -
      C ((A r).coeff (width r))*(X-X^2)*T r := by
  rw [A,(edge r).2,← geom_sum_mul_neg,← J]
  ring

theorem J_one (m : ℕ) : (J m).eval 1 = m := by
  simp [J,eval_finsetSum]

theorem T_one (r : ℕ) : (T r).eval 1 = (r+1).factorial := by
  induction r with
  | zero => simp [T]
  | succ r ih => rw [T,eval_mul,J_one,ih,Nat.factorial_succ (r+1),Nat.cast_mul]

def L (m : ℕ) : ℚ := ∑ j ∈ Icc 1 m, mu j / (j:ℚ)

theorem A_one (r : ℕ) : (A r).eval 1 = -((r+1).factorial : ℚ)*L (r+1) := by
  induction r with
  | zero => simp [A,L,mu]
  | succ r ih =>
    have l : L (r+2) = L (r+1)+mu (r+2)/(↑(r+2:ℕ):ℚ) := sum_Icc_succ_top (by omega) _
    rw [A,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,eval_X,T_one,J_one,ih,l,
      Nat.factorial_succ (r+1),Nat.cast_mul]
    have z : (↑(r+2:ℕ):ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring

theorem rowSum (r : ℕ) :
    (∑ j ∈ range (width r+1), (A r).coeff j) = -((r+1).factorial : ℚ)*L (r+1) := by
  have h := A_one r
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (edge r).1)] at h
  simpa only [one_pow,mul_one] using h

theorem J_dvd (m v : ℕ) : J m ∣ J (m*v) := by
  refine ⟨∑ i ∈ range v, (X^m)^i,?_⟩
  have h : (X-1:P) ≠ 0 := by simpa only [map_one] using X_sub_C_ne_zero (1 : ℚ)
  apply mul_right_cancel₀ h
  rw [J,geom_sum_mul,pow_mul,mul_right_comm,J,geom_sum_mul,mul_comm,geom_sum_mul]

theorem T_dvd (m : ℕ) (hm : 2≤m) (r k : ℕ) (hk : m*k≤r+1) :
    J m ^ k ∣ T r := by
  induction r generalizing k with
  | zero =>
    have h := Nat.mul_le_mul_right k hm
    rw [show k=0 by omega,pow_zero]
    exact one_dvd _
  | succ r ih =>
    rw [T]
    by_cases e : m*k=r+2
    · cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ',← e]
        exact mul_dvd_mul (J_dvd _ _) (ih k (by rw [Nat.mul_succ] at e; omega))
    · exact dvd_mul_of_dvd_right (ih k (by omega)) _

/-- At most one multiple of m can have been removed from the product. -/
theorem rowFactors (m : ℕ) (hm : 2≤m) (r k : ℕ) (hk : m*(k+1)≤r+1) :
    J m ^ k ∣ A r := by
  induction r generalizing k with
  | zero => rw [Nat.mul_succ] at hk; omega
  | succ r ih =>
    rw [A]
    apply dvd_sub
    · by_cases e : m*(k+1)=r+2
      · cases k with
        | zero => simp
        | succ k =>
          rw [pow_succ',← e]
          exact mul_dvd_mul (J_dvd _ _) (ih k (by rw [Nat.mul_succ] at e; omega))
      · exact dvd_mul_of_dvd_right (ih k (by omega)) _
    · rw [Nat.mul_succ] at hk
      exact dvd_mul_of_dvd_right (T_dvd m hm r k (by omega)) _


/-- Iterating x d/dx implements ordinary powers of the column index. -/
def W (p : P) : ℕ → P
  | 0 => p
  | k+1 => X * derivative (W p k)

theorem W_coeff (p : P) (k j : ℕ) : (W p k).coeff j = p.coeff j * (j:ℚ)^k := by
  induction k with
  | zero => simp [W]
  | succ k ih =>
    cases j with
    | zero => simp [W]
    | succ j =>
      rw [W,coeff_X_mul,coeff_derivative,ih,pow_succ,mul_assoc,Nat.cast_succ]

theorem W_dvd {q p : P} (k a : ℕ) (h : q^(a+k) ∣ p) : q^a ∣ W p k := by
  induction k generalizing a with
  | zero => exact h
  | succ k ih =>
    have w := ih (a+1) (by rwa [show a+1+k=a+k.succ by omega])
    rw [W]
    exact dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd w) _

theorem weightedFactors (m : ℕ) (hm : 2≤m) (r k : ℕ) (h : m*(k+2)≤r+1) :
    J m ∣ W (A r) k := by
  simpa only [pow_one] using W_dvd (q:=J m) (p:=A r) k 1
    (by rw [Nat.add_comm 1 k]; exact rowFactors m hm r (k+1) h)

theorem alternatingMoments (r k : ℕ) (h : 2*k+4 < r+2) :
    (∑ j ∈ range (width r+1), (A r).coeff j * (j:ℚ)^k * (-1)^j) = 0 := by
  have b : (W (A r) k).natDegree ≤ width r := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [W_coeff,coeff_eq_zero_of_natDegree_lt ((edge r).1.trans_lt hj),zero_mul]
  have v : (W (A r) k).eval (-1) = 0 := by
    obtain ⟨q,hq⟩ := weightedFactors 2 (by omega) r k (by omega)
    have g : J 2 = 1+X := by simp [J,sum_range_succ]
    rw [hq,g,eval_mul,eval_add,eval_one,eval_X,add_neg_cancel,zero_mul]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le b)] at v
  simpa only [W_coeff] using v

#print axioms edge
#print axioms initial
#print axioms step
#print axioms rowSum
#print axioms rowFactors
#print axioms weightedFactors
#print axioms alternatingMoments
end MobiusRows
end

