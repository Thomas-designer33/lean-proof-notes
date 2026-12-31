/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The five-step recurrence conjectured by R. J. Mathar, OEIS A137637.
  The shift uses a binomial with a raised top index, valid at both boundaries.
  https://oeis.org/A137637
-/
module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Raised
open Finset

def C (m i : ℕ) : ℚ := m.choose i

theorem up (n k : ℕ) :
    (k+1:ℚ)*C (n+1) (k+1)=(n+1:ℚ)*C n k := by
  unfold C
  rw [mul_comm]
  exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm

theorem stay (n k : ℕ) :
    (n+1-(k:ℚ))*C (n+1) k=(n+1:ℚ)*C n k := by
  by_cases h : k≤n+1
  · unfold C
    have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n k)
    push_cast [h] at e
    linarith
  · simp [C,Nat.choose_eq_zero_of_lt (by omega : n+1<k),
      Nat.choose_eq_zero_of_lt (by omega : n<k)]

theorem right (n k : ℕ) :
    (k+1:ℚ)*C n (k+1)=((n:ℚ)-k)*C n k := by
  have e : C (n+1) (k+1) = C n k + C n (k+1) := by simp [C,Nat.choose_succ_succ']
  have h := up n k
  rw [e] at h
  linarith

/-- Binomial with a translated lower argument. -/
def U (m n k : ℕ) := if k≤n then C m (n-k) else 0

theorem taller (m n k : ℕ) :
    (m+1:ℚ)*U m n k = ((m:ℚ)+1+k-n)*U (m+1) n k := by
  by_cases e : k≤n
  · simp only [U,ite_eq_left e]
    have b := stay m (n-k)
    rw [Nat.cast_sub e] at b
    linarith
  · simp [U,e]

theorem slant (m n k : ℕ) :
    (m+1:ℚ)*U m n k = ((n:ℚ)+1-k)*U (m+1) (n+1) k := by
  by_cases e : k≤n
  · have h := up m (n-k)
    rw [Nat.cast_sub e] at h
    simp only [U,ite_eq_left e,ite_eq_left (show k≤n+1 by omega),show n+1-k=n-k+1 by omega]
    exact h.symm.trans (by ring)
  · by_cases h : k=n+1
    · subst k; simp [U]
    · simp [U,e,show ¬k≤n+1 by omega]

theorem next (m n k : ℕ) :
    ((m:ℚ)+1+k-n)*U m n (k+1) = ((n:ℚ)-k)*U m n k := by
  by_cases e : k+1≤n
  · have h := right m (n-(k+1))
    rw [Nat.cast_sub e,show n-(k+1)+1=n-k by omega] at h
    push_cast at h
    simp only [U,ite_eq_left e,ite_eq_left (show k≤n by omega)]
    linarith only [h]
  · by_cases h : n=k
    · subst n; simp [U]
    · simp [U,e,show ¬k≤n by omega]

def denom (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | i+1 => (2*(k:ℚ)+3+i)*denom k i

theorem pos (k i : ℕ) : 0<denom k i := by
  induction i with
  | zero => simp [denom]
  | succ i ih => rw [denom]; positivity

def Z (n k i : ℕ) := C (2*k+2) k * U (2*k+2+i) n k / denom k i
def G (n k : ℕ) := Z n k 5

theorem flat (n k i : ℕ) :
    Z n k i = (3*(k:ℚ)+3+i-n)*Z n k (i+1) := by
  have h := taller (2*k+2+i) n k
  push_cast at h
  unfold Z
  rw [denom,← Nat.add_assoc (2*k+2) i 1]
  have v := pos k i
  field_simp
  linear_combination C (2*k+2) k*h

theorem diag (n k i : ℕ) :
    Z n k i = ((n:ℚ)+1-k)*Z (n+1) k (i+1) := by
  have h := slant (2*k+2+i) n k
  push_cast at h
  unfold Z
  rw [denom,← Nat.add_assoc (2*k+2) i 1]
  have v := pos k i
  field_simp
  linear_combination C (2*k+2) k*h

def fall (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => (x-j)*fall x j

def rise (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => (x+j)*rise x j

theorem diagMany (n k i j : ℕ) (le : j≤n) :
    Z (n-j) k i=fall ((n:ℚ)-k) j*Z n k (i+j) := by
  induction j generalizing i with
  | zero => simp [fall]
  | succ j ih =>
    rw [diag,show n-(j+1)+1=n-j by omega,ih (i+1) (by omega),fall,
      show i+1+j=i+(j+1) by omega,Nat.cast_sub le]
    push_cast
    ring

theorem flatMany (n k i d : ℕ) :
    Z n k i=rise (3*(k:ℚ)+3+i-n) d*Z n k (i+d) := by
  induction d with
  | zero => simp [rise]
  | succ d ih =>
    rw [ih,flat n k (i+d),rise,← Nat.add_assoc]
    push_cast
    ring

def D (n k : ℚ) (j : ℕ) := fall (n-k) j * rise (3*k+3+j-n) (5-j)

theorem shift (n k j : ℕ) (hn : 5≤n) (le : j≤5) :
    Z (n-j) k 0=D n k j*G n k := by
  rw [diagMany n k 0 j (by omega),Nat.zero_add,flatMany n k j (5-j),Nat.add_sub_of_le le,
    D,G,mul_assoc]

def A (n k : ℚ) := 4*(2*k+3)^2*(k+2)*(n-k)
def B (n k : ℚ) := (k+2)*(3*k+5-n)*(3*k+6-n)*(3*k+7-n)

theorem bin (k : ℕ) :
    (k+1:ℚ)*(k+3)*C (2*(k+1)+2) (k+1) =
      (2*k+3:ℚ)*(2*k+4)*C (2*k+2) k := by
  have h := up (2*k+2) k
  have t := stay (2*k+3) (k+1)
  push_cast at h t
  rw [show 2*(k+1)+2=2*k+3+1 by omega]
  linear_combination (k+1:ℚ)*t+(2*k+4:ℚ)*h

theorem advanceSmall (n k : ℕ) :
    (k+1:ℚ)*(k+3)*(3*k+8-n)*Z n (k+1) 3 = (k+2:ℚ)*A n k*G n k := by
  have h := next (2*k+7) n k
  push_cast at h
  have e := congrArg₂ (· * ·) (bin k) h
  have den : denom k 5=(2*k+3:ℚ)*(2*k+4)*denom (k+1) 3 := by
    norm_num [denom]
    ring
  unfold A G Z
  rw [show 2*(k+1)+2+3=2*k+7 by omega,den]
  have v := pos (k+1) 3
  rw [← mul_div_assoc,← mul_div_assoc]
  apply (div_eq_div_iff v.ne' (by positivity)).mpr
  linear_combination ((2*k+3:ℚ)*(2*k+4)*denom (k+1) 3)*e

theorem advance (n k : ℕ) :
    (k+1:ℚ)*B n (k+1)*G n (k+1) = (k+2:ℚ)*A n k*G n k := by
  rw [← advanceSmall,flatMany n (k+1) 3 2]
  norm_num [B,rise,G]
  ring

def R (n k : ℚ) := 2*k^2*(140*n^2+517*n+90) + 2*k*(6*n^3+86*n^2+697*n-30)
  + 12*(n-4)*(n-3)*(n-2)

def L (n a b c d e f : ℚ) :=
  -(n+2)*(73*n-24)*a + 2*(70*n^2+184*n+211)*b + (1113*n^2+126*n+604)*c
  + 4*(456*n^2-525*n+122)*d + 4*(310*n^2-696*n+291)*e + 2*(79*n-63)*(2*n-5)*f

set_option maxHeartbeats 2200000 in
theorem certificate (n k : ℚ) :
    (k+1)*L n (D n k 0) (D n k 1) (D n k 2) (D n k 3) (D n k 4) (D n k 5) =
    A n k*R n (k+1) - B n k*R n k := by
  norm_num [L,D,fall,rise,A,B,R]
  ring

def H (n k : ℕ) := B n k * G n k * R n k / ((k:ℚ)+1)

theorem leftEnd (n : ℕ) (hn : 5≤n) : H n 0=0 := by
  have v : Z n 0 2=0 := by
    simp [Z,U,C,Nat.choose_eq_zero_of_lt (show 4<n by omega)]
  rw [flatMany n 0 2 3] at v
  simp only [rise,Nat.cast_zero,Nat.cast_ofNat] at v
  unfold H B G
  push_cast
  linear_combination 2*R n 0*v

theorem past (n k i : ℕ) (e : n<k) : Z n k i=0 := by simp [Z,U,not_le.mpr e]

theorem rightEnd (n : ℕ) : H n (n+1)=0 := by
  simp [H,G,past n (n+1) _ (by omega)]


theorem diff (n k : ℕ) :
    (k+1:ℚ)*(H n (k+1)-H n k) =
    (A n k * R n (k+1) - B n k*R n k) * G n k := by
  have u : (k+1:ℚ)*H n (k+1)=A n k * R n (k+1)*G n k := by
    rw [H,Nat.cast_add,Nat.cast_one,← mul_div_assoc,show (k:ℚ)+1+1=k+2 by ring]
    apply (div_eq_iff (by positivity)).mpr
    linear_combination R n (k+1)*advance n k
  rw [mul_sub,u,H,mul_div_cancel₀ _ (by positivity : (k+1:ℚ)≠0)]
  ring

theorem delta (n k : ℕ) (hn : 5≤n) :
    L n (Z n k 0) (Z (n-1) k 0) (Z (n-2) k 0) (Z (n-3) k 0)
      (Z (n-4) k 0) (Z (n-5) k 0) = H n (k+1)-H n k := by
  apply mul_left_cancel₀ (by positivity : (k+1:ℚ)≠0)
  have h := shift n k 0 hn (by omega)
  rw [Nat.sub_zero] at h
  rw [diff,h,shift n k 1 hn (by omega),shift n k 2 hn (by omega),shift n k 3 hn (by omega),
    shift n k 4 hn (by omega),shift n k 5 hn le_rfl,← certificate]
  unfold L
  ring

def sequence (n : ℕ) : ℕ :=
  ∑ k ∈ range (n+1), (2*k+2).choose k * (2*k+2).choose (n-k)

theorem pad (n m : ℕ) (le : m≤n) :
    ∑ k ∈ range (n+1), Z m k 0 = sequence m := by
  have h : ∑ k ∈ range (m+1), Z m k 0 = sequence m := by
    simp only [sequence,Nat.cast_sum,Nat.cast_mul]
    refine sum_congr rfl fun k hk => ?_
    simp [Z,U,C,denom,show k≤m by have := mem_range.mp hk; omega]
  rw [← h]
  symm
  exact sum_subset (range_mono (by omega)) fun k _ hk => past _ _ 0 (by simp at hk; omega)

theorem A137637 (n : ℕ) (hn : 5≤n) :
    L n (sequence n) (sequence (n-1)) (sequence (n-2)) (sequence (n-3))
      (sequence (n-4)) (sequence (n-5))=0 := by
  have h : ∑ k ∈ range (n+1), L n (Z n k 0) (Z (n-1) k 0) (Z (n-2) k 0)
      (Z (n-3) k 0) (Z (n-4) k 0) (Z (n-5) k 0)=0 := by
    simp only [delta n _ hn]
    rw [sum_range_sub,rightEnd,leftEnd n hn,sub_zero]
  simp only [L,sum_add_distrib,← mul_sum,pad n n le_rfl,pad n (n-1) (by omega),
    pad n (n-2) (by omega),pad n (n-3) (by omega),pad n (n-4) (by omega),
    pad n (n-5) (by omega)] at h
  exact h

#print axioms shift
#print axioms certificate
#print axioms delta
#print axioms A137637
end Raised

