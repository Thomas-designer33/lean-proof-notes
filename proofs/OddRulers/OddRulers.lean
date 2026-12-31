/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Colin Barker, OEIS A272398 (Apr 28 2016).
  See also R. J. Mathar's interlacing observation (Jul 15 2016).
  a 0 is the first positive term. The closed form uses n+1.
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace OddRulers

def H (j : ℕ) := (j+1)*(2*j+1)
def E (j : ℕ) := 9*j*(j+1)/2+1

theorem hKey (j : ℕ) : 8*H j+1 = (4*j+3)^2 := by unfold H; ring
theorem eKey (j : ℕ) : 8*E j+1 = (6*j+3)^2 := by
  have hd : 2 ∣ 9*j*(j+1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (by
      rcases Nat.even_or_odd j with ⟨k,h⟩ | ⟨k,h⟩
      · exact dvd_mul_of_dvd_left ⟨k,by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨k+1,by omega⟩ _) _
  unfold E
  linear_combination (norm := ring) 4 * Nat.mul_div_cancel' hd

def key : ℕ → ℕ
  | 0 => 3
  | 1 => 7
  | 2 => 9
  | 3 => 11
  | n+4 => key n + 12

def a (n : ℕ) := (key n)^2/8

theorem increasingKey : StrictMono key := by
  apply strictMono_nat_of_lt_succ
  intro n
  fun_induction key n <;> simp only [key] at * <;> omega

theorem oddKey (n : ℕ) : 8*a n+1 = (key n)^2 := by
  unfold a
  fun_induction key n <;> try norm_num
  rename_i n ih
  rw [show (key n + 12)^2 = key n ^ 2 + 24*key n + 144 by ring]
  omega

theorem increasing : StrictMono a := by
  intro i j hij
  have h := Nat.pow_lt_pow_left (increasingKey hij) (by omega : 2 ≠ 0)
  rw [← oddKey,← oddKey] at h
  omega

theorem allKeys (m : ℕ) : (∃ i, key i = m) ↔
    (∃ j, m = 4*j+3) ∨ (∃ j, m = 6*j+3) := by
  constructor
  · rintro ⟨i,rfl⟩
    fun_induction key i with
    | case1 => exact .inl ⟨0,rfl⟩
    | case2 => exact .inl ⟨1,rfl⟩
    | case3 => exact .inr ⟨1,rfl⟩
    | case4 => exact .inl ⟨2,rfl⟩
    | case5 k ih =>
      rcases ih with ⟨j,h⟩|⟨j,h⟩
      · exact .inl ⟨j+3,by omega⟩
      · exact .inr ⟨j+2,by omega⟩
  have shift (r i : ℕ) : key (i+4*r) = key i + 12*r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show i+4*r.succ = i+4*r+4 by omega,key,ih]
      omega
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · refine ⟨(if j%3 = 2 then 3 else j%3)+4*(j/3), ?_⟩
    rw [shift]
    have h : 4*(j%3)+3 = key (if j%3 = 2 then 3 else j%3) := by
      by_cases h2 : j%3 = 2
      · rw [ite_eq_left h2,h2]; rfl
      rw [ite_eq_right h2]
      rcases show j%3 = 0 ∨ j%3 = 1 by omega with h0|h1
      · rw [h0]; rfl
      · rw [h1]; rfl
    omega
  · refine ⟨2*(j%2)+4*(j/2), ?_⟩
    rw [shift]
    have h : 6*(j%2)+3 = key (2*(j%2)) := by
      rcases Nat.mod_two_eq_zero_or_one j with h|h <;> rw [h] <;> rfl
    omega

theorem union (m : ℕ) : (∃ n, a n = m) ↔ (∃ j, H j = m) ∨ (∃ j, E j = m) := by
  constructor
  · rintro ⟨n,rfl⟩
    have h := oddKey n
    rcases (allKeys _).mp ⟨n,rfl⟩ with ⟨j,hj⟩|⟨j,hj⟩
    · rw [hj,← hKey] at h
      exact .inl ⟨j,by omega⟩
    · rw [hj,← eKey] at h
      exact .inr ⟨j,by omega⟩
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · obtain ⟨n,h⟩ := (allKeys (4*j+3)).mpr (.inl ⟨j,rfl⟩)
    have e := oddKey n
    rw [h,← hKey] at e
    exact ⟨n,by omega⟩
  · obtain ⟨n,h⟩ := (allKeys (6*j+3)).mpr (.inr ⟨j,rfl⟩)
    have e := oddKey n
    rw [h,← eKey] at e
    exact ⟨n,by omega⟩

theorem spacing (n : ℕ) : key (n+2) + key n = 6*(n+2) := by
  fun_induction key n <;> simp only [key] at *
  omega

theorem difference (n : ℕ) : a (n+4) = a n + 3*key n + 18 := by
  have e := oddKey (n+4)
  rw [key] at e
  nlinarith [oddKey n]

theorem linearStep (n : ℕ) : a (n+6) + a (n+4) = a (n+2) + a n + 18*(n+4) := by
  have h := difference (n+2)
  rw [show n+2+4=n+6 by omega] at h
  have s := spacing n
  have d := difference n
  omega

theorem recurrence (n : ℕ) : a (n+8) + 2*a (n+6) + 2*a (n+3) + 2*a (n+1) =
    2*a (n+7) + 2*a (n+5) + 2*a (n+2) + a n := by
  have h := linearStep n
  have k := linearStep (n+1)
  have l := linearStep (n+2)
  simp only [Nat.add_assoc, Nat.reduceAdd] at k l
  omega
section
variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K] (i : K) (hi : i^2 = -1)
include hi

omit [IsDomain K] [CharZero K] in
theorem wave (n : ℕ) : 2*(key n : K) + ((-i)^(n+1) + i^(n+1)) = 6*((n:K)+1) := by
  have hi4 : i^4 = 1 := by rw [show 4 = 2*2 by rfl, pow_mul,hi]; ring
  have hi3 : i^3 = -i := by rw [pow_succ,hi]; ring
  fun_induction key n with
  | case1 | case2 | case3 | case4 =>
    norm_num [neg_pow,hi,hi3,hi4]
  | case5 n ih =>
    rw [show n+4+1=n+1+4 by omega,pow_add (-i) (n+1) 4,pow_add i (n+1) 4,show (-i)^4 = 1 by rw [neg_pow,hi4];norm_num,hi4]
    push_cast
    linear_combination ih

theorem closed (n : ℕ) :
    16*(a n : K) = -1+(-1:K)^(n+1) -
      6*((-i)^(n+1)+i^(n+1))*((n:K)+1) + 18*((n:K)+1)^2 := by
  have h : 8*(a n : K)+1 = (key n : K)^2 := by exact_mod_cast oddKey n
  have s (z : K) (hz : z^2 = -1) : (z^(n+1))^2 = (-1)^(n+1) := by
    rw [← pow_mul,mul_comm,pow_mul,hz]
  have t : (-i)^(n+1)*i^(n+1) = 1 := by rw [← mul_pow,neg_mul,← sq,hi,neg_neg,one_pow]
  have w := wave i hi n
  apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
  linear_combination 4*h +
    (2*(key n : K) + 6*((n:K)+1) - ((-i)^(n+1)+i^(n+1))) * w +
    s (-i) (by rw [neg_sq,hi]) + s i hi + 2*t

end

open PowerSeries
abbrev R := PowerSeries ℤ
def gen (u : ℕ → ℕ) : R := PowerSeries.mk fun n => (u n : ℤ)

theorem pull (u : ℕ → ℕ) :
    gen u = (u 0:R) + X * gen (fun n => u (n+1)) := by
  rw [← map_natCast (PowerSeries.C (R:=ℤ))]
  ext n
  cases n with
  | zero => simp only [gen,coeff_mk,map_add,coeff_zero_C,coeff_zero_X_mul,add_zero]
  | succ n => simp only [gen,coeff_mk,map_add,coeff_succ_C,coeff_succ_X_mul,zero_add]

def b (n : ℕ) := a n + a (n+2)
def L : R := gen (fun n => n+4)

theorem linearGF : (1-X)^2 * L = 4 - 3*X := by
  let g := gen fun _ => 1
  have h : L = 4 + X*(L + g) := by
    unfold L
    conv => lhs; rw [pull]
    have e : gen (fun n => n+1+4) = gen (fun n => n+4) + g := by
      ext n
      simp [gen,g,add_assoc]
    rw [e]
    push_cast
    rfl
  have e : g = 1+X*g := by simpa [g] using pull (fun _ => 1)
  linear_combination (1-X)*h + X*e

theorem link : X^2 * gen b = (1+X^2) * gen a - 1 - 6*X := by
  have e : gen b = gen a + gen (fun n => a (n+2)) := by
    ext n
    simp [gen,b]
  have h : gen a = 1+6*X+X^2 * gen (fun n => a (n+2)) := by
    conv => lhs; rw [pull,pull]
    rw [show a 0 = 1 by rfl, show a 1 = 6 by rfl]
    push_cast
    ring
  linear_combination X^2*e - h

theorem stepGF : gen b = 11 + 21*X + 38*X^2 + 60*X^3 + X^4*(gen b + 18*L) := by
  have e : gen (fun n => b (n+4)) = gen b + 18*L := by
    ext n
    rw [map_add,show (18:R) = ((18:ℕ):R) by norm_num,coeff_natCast_mul]
    simp only [gen,L,coeff_mk]
    have h : b (n+4) = b n + 18*(n+4) := by
      unfold b
      have h := linearStep n
      rw [show n+4+2 = n+6 by omega]
      omega
    rw [h]
    push_cast
    rfl
  conv => lhs; rw [pull,pull,pull,pull]
  rw [show b 0 = 11 by rfl,show b 1 = 21 by rfl,show b 2 = 38 by rfl,show b 3 = 60 by rfl]
  rw [← e]
  push_cast
  ring

theorem generating :
    (1-X)^3*(1+X)*(1+X^2)^2 * (X*gen a) = X*(1+4*X+5*X^3+6*X^4+X^5+X^6) := by
  linear_combination -(X*(1-X)^2*(1-X^4))*link + X^3*(1-X)^2*stepGF + 18*X^7*linearGF

theorem denominator : IsUnit ((1-X)^3*(1+X)*(1+X^2)^2 : R) := by
  simp [PowerSeries.isUnit_iff_constantCoeff]

#print axioms increasing
#print axioms union
#print axioms closed
#print axioms recurrence
#print axioms generating
#print axioms denominator

end OddRulers
end
