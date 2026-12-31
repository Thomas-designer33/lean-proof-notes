/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A028362, Stieltjes fraction proposed by Peter Bala, 2023-09-27.
  The fraction generates a(n+1) for n >= 0, with an exact truncation error.
  We prove a two-parameter version using Gaussian binomials over any
  commutative ring. No invertibility or analytic assumption on q is needed.
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open PowerSeries Finset
namespace WallFraction

variable {R : Type*} [CommRing R] (q c : R)

/-- Gaussian binomial of j+n over j. -/
def B : ℕ → ℕ → R
  | 0,_ => 1
  | _+1,0 => 1
  | j+1,n+1 => B j (n+1) + q^(j+1)*B (j+1) n

lemma B_zero (j : ℕ) : B q j 0 = 1 := by cases j <;> simp [B]

/-- Equivalence of the two Pascal rules, without dividing by q^k-1. -/
theorem switch (j n : ℕ) :
    (q^(n+1)-1)*B q j (n+1) = (q^(j+1)-1)*B q (j+1) n := by
  induction j generalizing n with
  | zero =>
    induction n with
    | zero => simp [B]
    | succ n ih =>
      simp only [B,zero_add,pow_one,mul_one] at ih ⊢
      rw [pow_succ q (n+1)]
      linear_combination q * ih
  | succ j ih =>
    induction n with
    | zero =>
      specialize ih 0
      simp only [B,zero_add,pow_one,mul_one] at ih ⊢
      rw [pow_succ q (j+1)]
      linear_combination ih
    | succ n hn =>
      rw [B.eq_3, B.eq_3 q (j+1) n]
      have hj := ih (n+1)
      simp only [pow_succ] at hn hj ⊢
      linear_combination hj + (q^j*q*q)*hn

def P (j n : ℕ) := ∏ i ∈ range n, (1+c*q^(j+i))

lemma front (j n : ℕ) : P q c j (n+1) = (1+c*q^j)*P q c (j+1) n := by
  simp only [P,prod_range_succ',Nat.add_zero,← Nat.add_assoc]
  simp only [show ∀ i, j+i+1=j+1+i by intros; omega]
  exact mul_comm _ _

lemma back (j n : ℕ) : P q c j (n+1) = P q c j n*(1+c*q^(j+n)) :=
  prod_range_succ _ _

def G (j : ℕ) : PowerSeries R := mk fun n => B q j n * P q c j n
def H (j : ℕ) : PowerSeries R := mk fun n => B q j n * P q c (j+1) n

def a (j : ℕ) := q^j*(1+c*q^j)
def b (j : ℕ) := c*q^j*(q^(j+1)-1)

theorem entry : G q c 0 = 1 + C (a q c 0)*X*H q c 0 := by
  ext n
  cases n with
  | zero => simp [G,B,P]
  | succ n =>
    rw [G,H,map_add,coeff_mk,mul_assoc,coeff_C_mul,coeff_succ_X_mul,
      coeff_mk,coeff_one,front]
    simp [a,B]

theorem even (j : ℕ) : G q c (j+1) = H q c j + C (a q c (j+1))*X*H q c (j+1) := by
  ext n
  cases n with
  | zero => simp [G,H,B_zero,P]
  | succ n =>
    rw [G,H,H,map_add,coeff_mk,coeff_mk,mul_assoc,coeff_C_mul,coeff_succ_X_mul,
      coeff_mk,B.eq_3,front,a]
    ring

theorem odd (j : ℕ) : H q c j = G q c j + C (b q c j)*X*G q c (j+1) := by
  ext n
  cases n with
  | zero => simp [G,H,P]
  | succ n =>
    rw [H,G,G,map_add,coeff_mk,coeff_mk,mul_assoc,coeff_C_mul,coeff_succ_X_mul,
      coeff_mk,front q c j,back,b,show j+1+n=j+(n+1) by omega,pow_add q j (n+1)]
    linear_combination c*q^j*P q c (j+1) n * switch q j n

def alt {A : Type*} (u v : ℕ → A) (k : ℕ) :=
  if k % 2 = 0 then u (k/2) else v (k/2)

lemma left {A : Type*} (u v : ℕ → A) (j : ℕ) : alt u v (2*j) = u j := by
  rw [alt,ite_eq_left (by omega),show (2*j)/2 = j by omega]

lemma right {A : Type*} (u v : ℕ → A) (j : ℕ) : alt u v (2*j+1) = v j := by
  rw [alt,ite_eq_right (by omega),show (2*j+1)/2 = j by omega]

def f : ℕ → PowerSeries R
  | 0 => 1
  | k+1 => alt (G q c) (H q c) k

def w := alt (a q c) (b q c)

theorem ladder (k : ℕ) :
    f q c (k+1) = f q c k + C (w q c k)*X*f q c (k+2) := by
  cases k with
  | zero => exact entry q c
  | succ k =>
    obtain ⟨j, hj⟩ : ∃ j, k = 2*j ∨ k = 2*j+1 := ⟨k/2, by omega⟩
    rcases hj with rfl | rfl
    · simp only [f,w,right,left,show 2*j+1+1=2*(j+1) by omega]
      exact odd q c j
    · simp only [f,w,show 2*j+1+1=2*(j+1) by omega,right,left]
      rw [show 2*j+3 = 2*(j+1)+1 by omega,right]
      exact even q c j

section Convergents
variable (t : ℕ → R)

/-- A finite S-fraction, represented as a numerator-denominator pair. -/
def frac : ℕ → ℕ → PowerSeries R × PowerSeries R
  | 0,_ => (1,1)
  | h+1,k =>
    let v := frac h (k+1)
    (v.2, v.2-C (t k)*X*v.1)

lemma norm (h k : ℕ) : constantCoeff (frac t h k).2 = 1 := by
  induction h generalizing k with
  | zero => simp [frac]
  | succ h ih => rw [frac]; simp [ih]

variable (g : ℕ → PowerSeries R)
  (step : ∀ k, g (k+1) = g k + C (t k)*X*g (k+2))

include step in
theorem residual (h k : ℕ) :
    (frac t h k).2 * g (k+1) - (frac t h k).1 * g k =
    X^(h+1) * C (∏ i ∈ range (h+1), t (k+i)) * g (k+h+2) := by
  induction h generalizing k with
  | zero =>
    simp [frac,step k,mul_comm]
  | succ h ih =>
    have e : (frac t (h+1) k).2 * g (k+1) - (frac t (h+1) k).1 * g k =
        C (t k)*X*((frac t h (k+1)).2*g (k+1+1) - (frac t h (k+1)).1*g (k+1)) := by
      rw [frac,step k]
      dsimp only
      ring
    rw [e,prod_range_succ',map_mul,ih,pow_succ X (h+1),Nat.add_zero,
      show k+1+h+2=k+(h+1)+2 by omega]
    rw [show (fun i => t (k+(i+1))) = (fun i => t (k+1+i)) by
      funext i; congr 1; omega]
    ring_nf

end Convergents

def gen : PowerSeries R := mk (P q c 0)

theorem identity (h : ℕ) :
    (frac (w q c) h 0).2 * gen q c - (frac (w q c) h 0).1 =
    X^(h+1) * C (∏ i ∈ range (h+1), w q c i) * f q c (h+2) := by
  have top : f q c 1 = gen q c := by
    change G q c 0 = _
    ext n
    simp [G,gen,B]
  simpa only [top,zero_add,show f q c 0 = 1 from rfl,mul_one] using
    residual (w q c) (f q c) (ladder q c) h 0

theorem convergents (h : ℕ) :
    IsUnit (frac (w q c) h 0).2 ∧
    X^(h+1) ∣ (frac (w q c) h 0).2*gen q c - (frac (w q c) h 0).1 := by
  rw [identity,mul_assoc]
  simp [PowerSeries.isUnit_iff_constantCoeff,norm]

theorem first_missed (h : ℕ) :
    coeff (h+1) ((frac (w q c) h 0).2*gen q c - (frac (w q c) h 0).1) =
    ∏ i ∈ range (h+1), w q c i := by
  have e : coeff 0 (f q c (h+2)) = 1 := by
    rw [f,alt]
    split <;> simp [G,H,B_zero,P]
  rw [identity,mul_assoc,coeff_X_pow_mul',ite_eq_left (le_refl _),Nat.sub_self,coeff_C_mul,e,mul_one]

def seq (n : ℕ) : ℤ := ∏ i ∈ range (n-1), (2^(i+1)+1)
def α := w (2:ℤ) 2
def shifted : PowerSeries ℤ := mk fun n => seq (n+1)
def ordinary : PowerSeries ℤ := mk seq

theorem weights (j : ℕ) :
    α (2*j) = 2^j*(2^(j+1)+1) ∧ α (2*j+1) = 2^(j+1)*(2^(j+1)-1) := by
  rw [α,w,left,right,a,b,pow_succ]
  constructor <;> ring

theorem series : shifted = gen (2:ℤ) 2 := by
  ext n
  simp only [shifted,gen,coeff_mk,seq,P,Nat.add_sub_cancel,zero_add]
  apply prod_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem A028362 (h : ℕ) :
    IsUnit (frac α h 0).2 ∧ X^(h+1) ∣ (frac α h 0).2*shifted - (frac α h 0).1 := by
  rw [series]
  exact convergents (2:ℤ) 2 h

theorem offset : ordinary = 1 + X*shifted ∧ coeff 1 ordinary ≠ coeff 1 shifted := by
  constructor
  · ext n
    cases n with
    | zero => simp [ordinary,seq]
    | succ n => simp [ordinary,shifted,coeff_one]
  · simp [ordinary,shifted,seq]

#print axioms switch
#print axioms ladder
#print axioms residual
#print axioms identity
#print axioms convergents
#print axioms first_missed
#print axioms weights
#print axioms A028362
#print axioms offset
end WallFraction
end
