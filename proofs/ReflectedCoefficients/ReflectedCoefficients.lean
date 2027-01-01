/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Paul D. Hanna's coefficient A322894. Reflect an entire interval of weights
  at once, keeping the quadratic parameter indeterminate.
-/
module
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace ReflectedCoefficients
open Polynomial Finset

variable {R : Type*} [CommRing R] {n m a : ℕ}

noncomputable def factorP (t u : R) : R[X] := X + C u * (1 + C t * X^2)

noncomputable def block (t : R) (a n : ℕ) : R[X] :=
  ∏ i ∈ range n, factorP t ((i+a : ℕ) : R)

theorem compare_prod (s : Finset ℕ) (f g : ℕ → R) (d : R)
    (h : ∀ i ∈ s, d ∣ f i-g i) :
    d ∣ (∏ i ∈ s, f i) - ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hd := h i (mem_insert_self ..)
    have hs := ih fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi,prod_insert hi]
    convert dvd_add (dvd_mul_of_dvd_left hd (∏ j ∈ s, f j)) (dvd_mul_of_dvd_right hs (g i)) using 1
    ring

noncomputable def flipX : R[X] →+* R[X] := eval₂RingHom C (-X)

theorem flipped (t u : R) : flipX (factorP t u) = -factorP t (-u) := by
  simp [flipX,factorP]
  ring

theorem sign_coeff (p : R[X]) (m : ℕ) :
    (flipX p).coeff m = (-1)^m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,hp,hq,mul_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    have hx : flipX (X : R[X]) = -X := by simp [flipX]
    have hc : flipX (C a) = C a := by simp [flipX]
    rw [hx,hc,neg_pow,← mul_assoc,← C_1,← map_neg,← map_pow,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all [mul_comm]


/-- Reversing a block pairs weights whose sum is 2a+m. Flipping X
then changes just the sign of the coefficient one below the length. -/
theorem mirror (t : R) (a m : ℕ) :
    ((2*a+m : ℕ) : R) ∣ 2*(block t a (m+1)).coeff m := by
  let f : ℕ → R[X] := fun i => factorP t ((i+a : ℕ) : R)
  let g : ℕ → R[X] := fun i => (-1) * flipX (f (m-i))
  have hd : ∀ i ∈ range (m+1), C ((2*a+m : ℕ) : R) ∣ (f i - g i) := by
    intro i hi
    have hil := mem_range.mp hi
    have hh : (2*a+m : ℕ) = (i+a)+(m-i+a) := by omega
    refine ⟨1+C t*X^2,?_⟩
    dsimp only [g,f]
    rw [flipped,hh]
    simp only [factorP,map_neg,Nat.cast_add,map_add]
    ring
  have hg : (∏ i ∈ range (m+1), g i) =
      C ((-1:R)^(m+1)) * flipX (block t a (m+1)) := by
    unfold g
    rw [prod_mul_distrib,prod_const,card_range,← _root_.map_prod]
    have hr : (∏ i ∈ range (m+1), f (m-i)) = ∏ i ∈ range (m+1), f i :=
      prod_range_reflect f (m+1)
    rw [hr,map_pow,map_neg,map_one]
    rfl
  have hs : (-1:R)^(m+1) * (-1)^m = -1 := by
    rw [← pow_add,show m+1+m = 2*m+1 by omega,pow_succ,pow_mul]
    simp
  obtain ⟨q,hq⟩ := compare_prod _ f g _ hd
  rw [hg] at hq
  change block t a (m+1) - _ = _ at hq
  have hc := congrArg (fun p : R[X] => p.coeff m) hq
  rw [coeff_sub,coeff_C_mul,sign_coeff,← mul_assoc,hs,coeff_C_mul] at hc
  exact ⟨q.coeff m,by rw [← hc]; ring⟩

theorem with_zero (t : R) (n : ℕ) : block t 0 (n+1) = X * block t 1 n := by
  unfold block
  rw [prod_range_succ',mul_comm]
  simp [factorP]

theorem consecutive (t : R) (n : ℕ) :
    ((n+1:ℕ):R)*((n+2:ℕ):R) ∣ 2*(block t 1 (n+1)).coeff n := by
  have h : IsCoprime ((n+1:ℕ):R) ((n+2:ℕ):R) := by
    refine ⟨-1,1,?_⟩
    push_cast
    ring
  apply h.mul_dvd
  · have hh := mirror t 0 (n+1)
    rwa [with_zero,coeff_X_mul,show 2*0+(n+1)=n+1 by omega] at hh
  have hh := mirror t 1 n
  rwa [show 2*1+n=n+2 by omega] at hh


def triangle (n : ℕ) := n*(n+1)/2

theorem weight_sum (n : ℕ) :
    (∑ i ∈ range n, (i+1)) * 2 = n*(n+1) := by
  have h := sum_range_id_mul_two (n+1)
  rw [sum_range_succ',Nat.add_zero,Nat.add_sub_cancel,mul_comm (n+1)] at h
  exact h

theorem total (n : ℕ) : triangle n = ∑ i ∈ range n, (i+1) := by
  unfold triangle
  rw [← weight_sum]
  omega

theorem plain (n : ℕ) :
    (block (0:ℤ) 1 (n+1)).coeff n = (triangle (n+1) : ℤ) := by
  let f : ℕ → ℤ[X] := fun i => X + C ((i+1 : ℕ):ℤ)
  have he : block (0:ℤ) 1 (n+1) = ∏ i ∈ range (n+1), f i := by
    simp [block,factorP,f]
  have hm : ∀ i ∈ range (n+1), (f i).Monic := fun _ _ => monic_X_add_C _
  have hd : (∏ i ∈ range (n+1), f i).natDegree = n+1 := by
    rw [natDegree_prod_of_monic _ _ hm]
    simp only [f,natDegree_X_add_C]
    simp
  have hnext := Monic.nextCoeff_prod _ _ hm
  rw [nextCoeff_of_natDegree_pos (by omega),hd,Nat.add_sub_cancel] at hnext
  rw [he,hnext,total]
  simp only [f,nextCoeff_X_add_C,Nat.cast_sum]

noncomputable def center (n : ℕ) : ℤ[X] :=
  (block (X : ℤ[X]) 1 n).coeff (n-1)

theorem specialize (t : ℤ) (n : ℕ) :
    (center n).eval t = (block t 1 n).coeff (n-1) := by
  change evalRingHom t ((block (X : ℤ[X]) 1 n).coeff (n-1)) = _
  rw [← coeff_map]
  simp [block,factorP,Polynomial.map_prod]

theorem triangle_pos (n : ℕ) : 0 < triangle (n+1) := by
  rw [total,sum_range_succ]
  omega

theorem factor_center (n : ℕ) : C (triangle (n+1) : ℤ) ∣ center (n+1) := by
  have ht : (2 : ℤ[X]) * C (triangle (n+1) : ℤ) =
      ((n+1:ℕ) : ℤ[X])*((n+2:ℕ) : ℤ[X]) := by
    have hv : 2*triangle (n+1) = (n+1)*(n+2) := by
      rw [total,mul_comm]
      exact weight_sum (n+1)
    rw [map_natCast]
    exact_mod_cast hv
  have h : ((n+1:ℕ):ℤ[X])*((n+2:ℕ):ℤ[X]) ∣ 2 * center (n+1) := consecutive X n
  rw [← ht] at h
  exact (mul_dvd_mul_iff_left (by norm_num : (2:ℤ[X]) ≠ 0)).mp h


/-- The normalized coefficient is itself an integer polynomial in t,
with constant term one. -/
theorem normalized (hn : 0 < n) : ∃ q : ℤ[X], q.eval 0 = 1 ∧
    ∀ t : ℤ, (block t 1 n).coeff (n-1) = (triangle n : ℤ) * q.eval t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨q,hq⟩ := factor_center m
  have hf : ∀ t : ℤ, (block t 1 (m+1)).coeff m = (triangle (m+1):ℤ) * q.eval t := by
    intro t
    have ht := specialize t (m+1)
    rw [Nat.add_sub_cancel] at ht
    rw [← ht,hq,eval_mul,eval_C]
  have hp : (triangle (m+1) : ℤ) ≠ 0 := by exact_mod_cast (triangle_pos m).ne'
  refine ⟨q,?_,hf⟩
  apply mul_left_cancel₀ hp
  rw [mul_one,← hf,plain]

/-- Additive form of the stronger congruence, including t=0. -/
theorem all_parameters (hn : 0 < n) (t : ℤ) :
    ∃ z : ℤ, (block t 1 n).coeff (n-1) = (triangle n : ℤ)*(1+t*z) := by
  obtain ⟨q,h0,hq⟩ := normalized hn
  obtain ⟨z,hz⟩ := sub_dvd_eval_sub t 0 q
  rw [h0,sub_zero] at hz
  refine ⟨z,?_⟩
  rw [hq]
  congr 1
  omega

/-- Coefficient of X^(n-1) in the original product, indexed from k=1. -/
noncomputable def numerator (n : ℕ) : ℤ :=
  (∏ k ∈ range n,
    (C ((k+1:ℕ):ℤ) + X + 2*C ((k+1:ℕ):ℤ)*X^2 : ℤ[X])).coeff (n-1)

theorem original (n : ℕ) : numerator n = (block 2 1 n).coeff (n-1) := by
  unfold numerator block
  apply congrArg (fun p : ℤ[X] => p.coeff (n-1))
  apply prod_congr rfl
  intro k _
  unfold factorP
  rw [map_ofNat]
  ring

theorem exact_division (hn : 0 < n) :
    ∃ z : ℤ, numerator n = (triangle n : ℤ) * (2*z+1) := by
  obtain ⟨z,hz⟩ := all_parameters hn 2
  exact ⟨z,by rw [original,hz,add_comm (1:ℤ)]⟩

theorem A322894 (n : ℕ) (hn : 0 < n) :
    Odd (numerator n / ((n*(n+1)/2 : ℕ) : ℤ)) := by
  obtain ⟨z,hz⟩ := exact_division hn
  have hp : (triangle n : ℤ) ≠ 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact_mod_cast (triangle_pos m).ne'
  refine ⟨z,?_⟩
  change numerator n / (triangle n : ℤ) = 2*z+1
  rw [hz,Int.mul_ediv_cancel_left _ hp]

#print axioms mirror
#print axioms consecutive
#print axioms factor_center
#print axioms normalized
#print axioms all_parameters
#print axioms exact_division
#print axioms A322894

end ReflectedCoefficients
end
