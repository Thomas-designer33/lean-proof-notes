/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The empirical generating functions A274626 and A274627.
  Shift one factor at a time and rescale an auxiliary variable after
  a complete turn. No residue expansion in the number of folds is needed.
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace RoundRobin
open Finset PowerSeries
abbrev S := PowerSeries ℤ

def block (d : ℕ) (f : ℕ → ℤ) (n : ℕ) := ∏ i ∈ range d, f (n+i)
def u (d n : ℕ) := (2:ℤ)^(n/d)
def term (d : ℕ) (a : ℤ) := block d (fun j => a*u d j-1)
def F (d : ℕ) (a : ℤ) : S := mk (term d a)
def J (d : ℕ) (a : ℤ) := F d a - X^d*F d (2*a)
def geom (a : ℤ) : S := mk fun n => a^n

theorem turn (d n : ℕ) (f : ℕ → ℤ) :
    f n * block d f (n+1) = f (n+d)*block d f n := by
  have a := prod_range_succ (fun i => f (n+i)) d
  rw [prod_range_succ'] at a
  simp only [add_zero] at a
  rw [show (fun i => f (n+(i+1))) = (fun i => f (n+1+i)) by ext; congr 1;omega] at a
  unfold block
  rw [mul_comm,mul_comm (f (n+d))]
  exact a

variable {d : ℕ} (p : 0<d)
include p

lemma lap (n : ℕ) : u d (n+d) = 2*u d n := by
  rw [u,u,Nat.add_div_right _ p,pow_succ']

omit p in
lemma first (f : ℤ → ℤ) : block d (fun j => f (u d j)) 0 = (f 1)^d := by
  unfold block
  have h (i : ℕ) (hi : i ∈ range d) : f (u d (0+i)) = f 1 := by
    rw [zero_add,u,Nat.div_eq_of_lt (mem_range.mp hi),pow_zero]
  rw [prod_congr rfl h,prod_const,card_range]

lemma leading (n : ℕ) : block d (u d) n = 2^n := by
  induction n with
  | zero => simpa using first (d:=d) id
  | succ n ih =>
    have h := turn d n (u d)
    rw [lap p,ih] at h
    apply mul_left_cancel₀ (show u d n ≠ 0 by unfold u;positivity)
    rw [h,pow_succ]
    ring

lemma nextLap (a : ℤ) (n : ℕ) : term d a (n+d) = term d (2*a) n := by
  unfold term block
  apply prod_congr rfl
  intro i _
  change a*u d (n+d+i)-1 = 2*a*u d (n+i)-1
  rw [add_right_comm,lap p]
  ring

lemma stripCoeff (a : ℤ) (n : ℕ) :
    coeff n (J d a) = if n<d then term d a n else 0 := by
  rw [J,F,F,map_sub,coeff_X_pow_mul',coeff_mk,coeff_mk]
  by_cases h : n<d
  · rw [ite_eq_left h,ite_eq_right (by omega),sub_zero]
  · rw [ite_eq_right h,ite_eq_left (by omega),← nextLap p,Nat.sub_add_cancel (by omega),sub_self]

lemma initial (a : ℤ) {n : ℕ} (hn : n<d) :
    (a-1)*term d a (n+1) = (2*a-1)*term d a n := by
  have h := turn d n (fun j => a*u d j-1)
  have e : u d n = 1 := by rw [u,Nat.div_eq_of_lt hn,pow_zero]
  rw [lap p,e,mul_one,mul_one,mul_comm a 2] at h
  exact h

omit p in
theorem start (a : ℤ) : term d a 0 = (a-1)^d := by
  simpa [term] using first (d:=d) (fun v => a*v-1)

theorem strip (a : ℤ) :
    (C (a-1)-X*C (2*a-1))*J d a =
      C ((a-1)^(d+1)) - C ((a-1)*(2*a-1)^d)*X^d := by
  rw [sub_mul,mul_assoc X]
  ext n
  simp only [map_sub (coeff n)]
  rw [coeff_C_mul,coeff_C,coeff_C_mul_X_pow]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul,stripCoeff p,ite_eq_left p,ite_eq_left rfl,
      ite_eq_right (by omega : 0 ≠ d),start]
    ring
  | succ n =>
    rw [coeff_succ_X_mul,coeff_C_mul,stripCoeff p,stripCoeff p,
      ite_eq_right (Nat.succ_ne_zero n)]
    by_cases h : n<d
    · rw [ite_eq_left h,← initial p a h]
      by_cases b : n+1=d
      · rw [b,ite_eq_right (by omega : ¬d<d),ite_eq_left rfl,
          show term d a d = term d (2*a) 0 by simpa using nextLap p a 0,start]
        ring
      · rw [ite_eq_left (by omega),ite_eq_right b]
        ring
    · rw [ite_eq_right (by omega : ¬n+1<d),ite_eq_right h,ite_eq_right (by omega : n+1≠d)]
      ring

theorem front : F d 1 = X^d * F d 2 := by
  have v : J d 1 = 0 := by
    ext n
    rw [stripCoeff p,map_zero]
    split
    · rename_i h
      unfold term block
      apply prod_eq_zero (mem_range.mpr p)
      change 1*u d (n+0)-1=0
      rw [add_zero,u,Nat.div_eq_of_lt h,pow_zero]
      norm_num
    · rfl
  simpa [J,sub_eq_zero] using v

omit p

lemma geometric (a : ℤ) : (1-C a*X)*geom a = 1 := by
  rw [sub_mul,one_mul,mul_assoc]
  ext n
  cases n with
  | zero => simp [geom]
  | succ n =>
    rw [map_sub,coeff_C_mul,coeff_succ_X_mul,geom,coeff_mk,coeff_mk,
      coeff_one,ite_eq_right (Nat.succ_ne_zero _),pow_succ',sub_self]

lemma cubic : F 3 4 - 6*F 3 2 + 8*F 3 1 = 24*geom 2-3*geom 1 := by
  ext n
  have t := leading (by omega : 0<3) n
  norm_num [F,term,geom,block,prod_range_succ] at t ⊢
  linear_combination 24*t

lemma quartic : F 4 8 - 14*F 4 4 + 56*F 4 2 - 64*F 4 1 =
    1344*geom 2 - 21*geom 1 := by
  ext n
  have t := leading (by omega : 0<4) n
  norm_num [F,term,geom,block,prod_range_succ] at t ⊢
  linear_combination 1344*t

#print axioms strip
#print axioms cubic
#print axioms quartic

lemma regular (a b : S) (h : constantCoeff a ≠ 0) : a*b=0 → b=0 := by
  have ne : a≠0 := by intro e; apply h;rw [e,map_zero]
  exact fun e => (mul_eq_zero.mp e).resolve_left ne

lemma short3 : F 3 2-X^3*F 3 4 = 1+3*X+9*X^2 := by
  have h := strip (by omega : 0<3) 2
  norm_num [J,map_ofNat] at h
  apply sub_eq_zero.mp
  apply regular (1-X*3) _ (by simp)
  linear_combination h

lemma short4 : F 4 2-X^4*F 4 4 = 1+3*X+9*X^2+27*X^3 := by
  have h := strip (by omega : 0<4) 2
  norm_num [J,map_ofNat] at h
  apply sub_eq_zero.mp
  apply regular (1-X*3) _ (by simp)
  linear_combination h

lemma long4 : F 4 4-X^4*F 4 8 = 81+189*X+441*X^2+1029*X^3 := by
  have h := strip (by omega : 0<4) 4
  norm_num [J,map_ofNat] at h
  apply sub_eq_zero.mp
  apply regular (3-X*7) _ (by rw [map_sub,map_mul,constantCoeff_X,zero_mul,sub_zero,map_ofNat];norm_num)
  linear_combination h

lemma geom1 : (1-X)*geom 1=1 := by simpa using geometric 1
lemma geom2 : (1-2*X)*geom 2=1 := by simpa [map_ofNat] using geometric 2

theorem three :
    (1-X)*(1-2*X)*(1-2*X^3)*(1-4*X^3)*F 3 1 = X^3*(1+2*X^2) := by
  have h : (1-X)*(1-2*X)*(F 3 4 - 6*F 3 2 + 8*F 3 1) = 21-18*X := by
    linear_combination (1-X)*(1-2*X)*cubic + 24*(1-X)*geom2 - 3*(1-2*X)*geom1
  linear_combination X^6*h +
    (1-X)*(1-2*X)*((1-6*X^3)*front (by omega : 0<3) + X^3*short3)

theorem four :
    (1-X)*(1-2*X)*(1-2*X^2)*(1+2*X^2)*(1-2*X^4)*(1-8*X^4)*F 4 1 =
    X^4*(1+2*X^2+6*X^3+4*X^4+8*X^6) := by
  have h : (1-X)*(1-2*X)*(F 4 8 - 14*F 4 4 + 56*F 4 2 - 64*F 4 1) =
      1323-1302*X := by
    linear_combination (1-X)*(1-2*X)*quartic + 1344*(1-X)*geom2 - 21*(1-2*X)*geom1
  linear_combination X^12*h + (1-X)*(1-2*X)*((1-14*X^4+56*X^8)*front (by omega : 0<4) +
    X^4*(1-14*X^4)*short4 + X^8*long4)

#print axioms three
#print axioms four

end RoundRobin
end
