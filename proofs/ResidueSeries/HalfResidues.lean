/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A270741 and A270708. A single doubling law for Fibonacci and Pell
  partial sums determines the residues and all positions of the value one.
-/
module
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace HalfResidues
open Finset

def U (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => U t n + t*U t (n+1)

def total (t n : ℕ) := ∑ j ∈ range (n+1), U t j
def value (t n : ℕ) := total t n % U t (n/2)

theorem sumEq (t n : ℕ) : t*total t n + 1 = U t n + U t (n+1) := by
  induction n with
  | zero => simp [total,U]
  | succ n ih =>
    have a : total t (n+1) = total t n + U t (n+1) := sum_range_succ _ _
    rw [a,U.eq_3 t n]
    linarith only [ih]

theorem fibonacci (n : ℕ) : U 1 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n i j => rw [U,Nat.fib_add_two,i,j,one_mul]

theorem source (n : ℕ) :
    value 1 n = (Nat.fib (n+2)-1) % Nat.fib (n/2) := by
  have v := sumEq 1 n
  rw [one_mul,fibonacci,fibonacci,← Nat.fib_add_two] at v
  rw [value,fibonacci,← v,Nat.add_sub_cancel]

theorem doubling (t m : ℕ) :
    U t (2*m) + t*U t m^2 = 2*U t m*U t (m+1) ∧
    U t (2*m+1) = U t m^2 + U t (m+1)^2 := by
  induction m with
  | zero => simp [U]
  | succ m ih =>
    obtain ⟨a,b⟩ := ih
    rw [show 2*(m+1)=2*m+2 by omega,U.eq_3 t (2*m+1),U.eq_3 t (2*m),
      U.eq_3 t m,b]
    constructor
    · linarith only [a]
    · linarith only [congrArg (t*·) a]

theorem cassini (t m : ℕ) :
    U t (m+1)^2 + 2*(m%2) = U t m^2 + t*U t m*U t (m+1)+1 := by
  induction m with
  | zero => simp [U]
  | succ m ih =>
    rw [U.eq_3 t m]
    have p : m%2+(m+1)%2=1 := by omega
    linarith only [ih,p]

theorem quotient {t c : ℕ} (h : c*t=2) (m : ℕ) :
    total t (2*m)+c*(m%2)+U t m^2 = U t m*(c*U t m+(c+1)*U t (m+1)) ∧
    total t (2*m+1)+(c+2)*(m%2) = 1+U t m*((c+1)*U t m+(c+1+t)*U t (m+1)) := by
  obtain ⟨u,v⟩ := doubling t m
  have s := congrArg (c*·) (sumEq t (2*m))
  have a := congrArg (c*·) u
  have b := congrArg (c*·) v
  have k := congrArg (c*·) (cassini t m)
  simp only [mul_add,← mul_assoc,h] at s a k
  have e : total t (2*m)+c*(m%2)+U t m^2 = U t m*(c*U t m+(c+1)*U t (m+1)) := by
    linarith only [s,a,b,k]
  refine ⟨e,?_⟩
  have z : total t (2*m+1) = total t (2*m) + U t (2*m+1) := sum_range_succ _ _
  linarith only [z,v,e,cassini t m]

theorem congruent {t c : ℕ} (h : c*t=2) (m : ℕ) :
    total t (2*m)+c*(m%2) ≡ 0 [MOD U t m] ∧
    total t (2*m+1)+(c+2)*(m%2) ≡ 1 [MOD U t m] := by
  obtain ⟨l,r⟩ := quotient h m
  constructor
  · have a : U t m^2 ≡ 0 [MOD U t m] := (dvd_pow_self _ (by omega : 2≠0)).modEq_zero_nat
    have v : total t (2*m)+c*(m%2)+U t m^2 ≡ 0+0 [MOD U t m] := by
      rw [l,zero_add]
      exact (dvd_mul_right _ _).modEq_zero_nat
    exact a.add_right_cancel v
  · rw [r,Nat.add_modEq_left_iff]
    exact dvd_mul_right _ _

theorem evenBase {t c m : ℕ} (h : c*t=2) (b : m%2=0) :
    value t (2*m) = 0 ∧ value t (2*m+1) = 1 % U t m := by
  obtain ⟨l,r⟩ := congruent h m
  rw [b,mul_zero,add_zero] at l r
  rw [value,value,show (2*m)/2=m by omega,show (2*m+1)/2=m by omega]
  exact ⟨by simpa [Nat.ModEq] using l,r⟩

theorem negative {a m k : ℕ} (h : a+k ≡ 0 [MOD m]) (p : 0<k) (b : k≤m) :
    a%m = m-k := by
  have t : m-k+k ≡ 0 [MOD m] := by rw [Nat.sub_add_cancel b]; exact Nat.modulus_modEq_zero
  have u := Nat.ModEq.add_right_cancel' k (h.trans t.symm)
  exact (show a%m=(m-k)%m from u).trans (Nat.mod_eq_of_lt (by omega : m-k < m))

theorem oddBase {t c m : ℕ} (h : c*t=2) (b : m%2=1) (v : c+1 ≤ U t m) :
    value t (2*m) = U t m-c ∧ value t (2*m+1) = U t m-(c+1) := by
  obtain ⟨l,r⟩ := congruent h m
  rw [b,mul_one] at l r
  have u : total t (2*m+1)+(c+1) ≡ 0 [MOD U t m] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [add_assoc,zero_add]
    exact r
  have cp : 0<c := by by_contra! w;rw [show c=0 by omega,zero_mul] at h;omega
  rw [value,value,show (2*m)/2=m by omega,show (2*m+1)/2=m by omega]
  exact ⟨negative l cp (by omega),negative u (by omega) v⟩

theorem monotone {t : ℕ} (p : 1 ≤ t) : Monotone (U t) := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => simp [U]
  | succ n =>
    rw [U.eq_3 t n]
    have u := Nat.mul_le_mul_right (U t (n+1)) p
    omega

theorem fibStart : value 1 6=0 ∧ value 1 7=1 := by
  have h := congruent (t:=1) (c:=2) (by omega) 3
  change (total 1 6 + 2) % 2 = 0 ∧ (total 1 7+4) % 2 = 1 at h
  change total 1 6 % 2=0 ∧ total 1 7 % 2=1
  omega

theorem hitsFib (m : ℕ) (hm : 1 ≤ m) :
    value 1 (2*m) ≠ 1 ∧ (value 1 (2*m+1)=1 ↔ m=3 ∨ (4≤m ∧ m%2=0)) := by
  by_cases e : m%2=0
  · obtain ⟨u,v⟩ := evenBase (t:=1) (c:=2) (by omega) e
    rw [u,v]
    by_cases b : 4 ≤ m
    · have z : 3 ≤ U 1 m := monotone (t:=1) le_rfl (show 4≤m from b)
      rw [Nat.mod_eq_of_lt (by omega : 1<U 1 m)]
      omega
    · rw [show m=2 by omega]
      change 0≠1 ∧ (1%1=1 ↔ _)
      omega
  · by_cases a : m=1
    · subst m
      exact ⟨by simp [value,U,Nat.mod_one],by simp [value,U,Nat.mod_one]⟩
    by_cases b : m=3
    · subst m;norm_num [fibStart.1,fibStart.2]
    have z : 5 ≤ U 1 m := monotone (t:=1) le_rfl (show 5≤m by omega)
    obtain ⟨u,v⟩ := oddBase (t:=1) (c:=2) (m:=m) (by omega) (by omega) (by omega)
    omega

theorem hitsPell (m : ℕ) (hm : 1 ≤ m) :
    value 2 (2*m) ≠ 1 ∧ (value 2 (2*m+1)=1 ↔ m%2=0) := by
  by_cases e : m%2=0
  · obtain ⟨u,v⟩ := evenBase (t:=2) (c:=1) (by omega) e
    have z : 2 ≤ U 2 m := monotone (t:=2) (by omega) (show 2≤m by omega)
    rw [u,v,Nat.mod_eq_of_lt (by omega : 1<U 2 m)]
    omega
  · by_cases a : m=1
    · subst m
      exact ⟨by simp [value,U,Nat.mod_one],by simp [value,U,Nat.mod_one]⟩
    have z : 5 ≤ U 2 m := monotone (t:=2) (by omega) (show 3≤m by omega)
    obtain ⟨u,v⟩ := oddBase (t:=2) (c:=1) (m:=m) (by omega) (by omega) (by omega)
    omega

#print axioms source
#print axioms quotient
#print axioms hitsFib
#print axioms hitsPell

end HalfResidues
end
