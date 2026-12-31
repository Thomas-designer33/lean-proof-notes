/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Peter Bala, OEIS A371787 (4 June 2024).
  Two finite geometric sums, with free parameter m. Set m=3*n.
-/
module
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open PowerSeries Finset
namespace TwoExpansions

abbrev R := PowerSeries ℤ
def P : R := (invOneSubPow ℤ 1).val
def D : R := 1-X+X^2

lemma inverse (s : ℕ) :
    (1-X:R)^s*(invOneSubPow ℤ s).val = 1 := by
  rw [← invOneSubPow_inv_eq_one_sub_pow]
  exact (invOneSubPow ℤ s).inv_val

lemma cancels : (1-X)*P=1 := by simpa [P] using inverse 1

lemma series (s k : ℕ) (hs : 0<s) :
    coeff k (P^s) = ((s-1+k).choose k:ℤ) := by
  have e : P^s = (invOneSubPow ℤ s).val := by
    have u : IsUnit ((1-X:R)^s) := (show IsUnit (1-X:R) by
      simp [PowerSeries.isUnit_iff_constantCoeff]).pow s
    apply u.mul_right_inj.mp
    rw [inverse,← mul_pow,cancels,one_pow]
  rw [e,invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ _ hs,coeff_mk]
  rw [← Nat.choose_symm (by omega : k≤s-1+k),show s-1+k-k=s-1 by omega]

def left (m n : ℕ) : R :=
  P^(m+n+1)*∑ k ∈ range (n/2+1), (-(X^2*P))^k

def right (m n : ℕ) : R :=
  P^(m+n)*∑ j ∈ range (n+1), (X*(1-X))^j

lemma clears (m n : ℕ) : X^(n+1) ∣ D*left m n - P^(m+n) := by
  have h : D*P = 1- -(X^2*P) := by unfold D;rw [add_mul,cancels];ring
  have e : D*left m n = P^(m+n)*(1- (-(X^2*P))^(n/2+1)) := by
    rw [left,pow_succ P,← mul_assoc,mul_left_comm D,h,mul_assoc,mul_neg_geom_sum]
  rw [e,mul_sub,mul_one,sub_sub_cancel_left]
  apply dvd_neg.mpr
  apply dvd_mul_of_dvd_right
  have d : (X:R)^2 ∣ -(X^2*P) := dvd_neg.mpr (dvd_mul_right _ _)
  apply dvd_trans _ (pow_dvd_pow_of_dvd d (n/2+1))
  rw [← pow_mul]
  exact pow_dvd_pow _ (by omega)

lemma clears' (m n : ℕ) : X^(n+1) ∣ D*right m n - P^(m+n) := by
  have h : D=1-X*(1-X) := by unfold D;ring
  rw [right,← mul_assoc,mul_comm D,mul_assoc,h,mul_neg_geom_sum,
    mul_sub,mul_one,sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_right X (1-X)) _) _)

lemma same (m n : ℕ) : coeff n (left m n)=coeff n (right m n) := by
  have u : IsUnit D := by simp [D,PowerSeries.isUnit_iff_constantCoeff]
  have d := dvd_sub (clears m n) (clears' m n)
  rw [sub_sub_sub_cancel_right,← mul_sub] at d
  have e := X_pow_dvd_iff.mp (u.dvd_mul_left.mp d) n (by omega)
  exact sub_eq_zero.mp (by rw [← map_sub];exact e)

lemma first (m n : ℕ) : coeff n (left m n) =
    ∑ k ∈ range (n/2+1), (-1:ℤ)^k *((m+2*n-k).choose (n-2*k):ℤ) := by
  rw [left,mul_sum,map_sum]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  have e : P^(m+n+1)*(-(X^2*P))^k =
      C ((-1:ℤ)^k)* (X^(2*k)*P^(m+n+1+k)) := by
    rw [neg_pow,mul_pow,pow_mul X,pow_add P,map_pow,map_neg,map_one]
    ring
  rw [e,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),series _ _ (by omega),
    show m+n+1+k-1+(n-2*k)=m+2*n-k by omega]

lemma second (m n : ℕ) (hm : 0<m) : coeff n (right m n) =
    ∑ k ∈ range (n+1), ((m+2*k-1).choose k:ℤ) := by
  rw [right,mul_sum,map_sum,← sum_range_reflect (fun k => ((m+2*k-1).choose k:ℤ))]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  have e : P^(m+n)*(X*(1-X))^j = X^j*P^(m+(n-j)) := by
    rw [mul_pow,show m+n=m+(n-j)+j by omega,pow_add P]
    have h := congrArg (fun t : R => t^j) cancels
    rw [mul_pow,one_pow] at h
    linear_combination X^j*P^(m+(n-j))*h
  rw [e,coeff_X_pow_mul',ite_eq_left (by omega),series _ _ (by omega)]
  rw [show n+1-1-j=n-j by omega,show m+(n-j)-1+(n-j)=m+2*(n-j)-1 by omega]

theorem positive (m n : ℕ) (hm : 0<m) :
    (∑ k ∈ range (n/2+1), (-1:ℤ)^k *((m+2*n-k).choose (n-2*k):ℤ)) =
    ∑ k ∈ range (n+1), ((m+2*k-1).choose k:ℤ) :=
  (first m n).symm.trans ((same m n).trans (second m n hm))

theorem conjecture (n : ℕ) :
    (∑ k ∈ range (n/2+1), (-1:ℤ)^k *((5*n-k).choose (n-2*k):ℤ)) =
    ∑ k ∈ range (n+1), ((3*n+2*k-1).choose k:ℤ) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [show 5*(n+1)=3*(n+1)+2*(n+1) by omega]
    exact positive (3*(n+1)) (n+1) (by omega)

#print axioms positive
#print axioms conjecture
end TwoExpansions
end
