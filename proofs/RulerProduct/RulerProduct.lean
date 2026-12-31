/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A253585 and A170849. The odd coefficients occur exactly at
  positions 4*j minus the number of set bits of j.
-/
module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace RulerProduct
open PowerSeries Finset
noncomputable section

def w (j : ℕ) := (Nat.digits 2 j).sum
def start (j : ℕ) := 4*j-w j
def ruler (j : ℕ) := j.factorization 2+1
def e (m : ℕ) := 4*2^m-1

lemma low (n : ℕ) : w n=n%2+w (n/2) := by
  by_cases h : n=0
  · simp [w,h]
  unfold w
  rw [Nat.digits_of_two_le_of_pos le_rfl (by omega : 0<n),List.sum_cons]

lemma shifted (m j : ℕ) (h : j<2^m) : w (2^m+j)=1+w j := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero] at h
    rw [show j=0 by omega,pow_zero,add_zero,low 1]
  | succ m ih =>
    rw [pow_succ',low (2*2^m+j),low j,
        show (2*2^m+j)%2=j%2 by omega,show (2*2^m+j)/2=2^m+j/2 by omega]
    rw [pow_succ'] at h
    rw [ih (j/2) (by omega)]
    omega

lemma addBit (m j : ℕ) (h : j<2^m) : start (2^m+j)=start j+e m := by
  have t : w j≤j := Nat.digit_sum_le _ _
  rw [start,shifted m j h,start,e]
  omega

lemma twiceRuler (j : ℕ) (h : 0<j) : ruler (2*j)=ruler j+1 := by
  simp [ruler,Nat.factorization_mul (by omega : 2≠0) h.ne',Nat.prime_two.factorization,add_comm]

lemma carry (j : ℕ) : w (j+1)+ruler (j+1)=w j+2 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases a : 2∣j+1
    · let k := j/2
      have z : j=2*k+1 := by unfold k;omega
      have u := ih k (by omega)
      rw [low (j+1),low j,show (j+1)/2=k+1 by omega,show j+1=2*(k+1) by omega,
        twiceRuler _ (by omega)]
      unfold k at *
      omega
    · have e : ruler (j+1)=1 := by rw [ruler,Nat.factorization_eq_zero_of_not_dvd a]
      rw [low (j+1),low j,show (j+1)/2=j/2 by omega,e]
      omega

theorem gap (j : ℕ) : start (j+1)=start j+ruler (2*j+1)+ruler (2*j+2) := by
  have o : ruler (2*j+1)=1 := by
    rw [ruler,Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣2*j+1)]
  have t : w j≤j := Nat.digit_sum_le _ _
  have u := carry j
  rw [o,show 2*j+2=2*(j+1) by omega,twiceRuler _ (by omega),start,start]
  omega

theorem increasing : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [gap,ruler]
  omega

abbrev R := PowerSeries ℕ
def partialP : ℕ → R
  | 0 => 1
  | m+1 => partialP m*(1+3*X^(e m)+2*X^(e m+1))

def simple (m : ℕ) : R := ∑ j ∈ range (2^m), X^(start j)
def a (n : ℕ) := coeff n (partialP n)

lemma factorDegree (m : ℕ) : e m+1=2^(m+2) := by
  have t := Nat.one_le_two_pow (n := m)
  rw [e,pow_add]
  norm_num
  omega

theorem stable (n m : ℕ) (h : n≤m) : coeff n (partialP m)=a n := by
  induction m,h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    have v : n<e m := by unfold e;have : m<2^m := Nat.lt_two_pow_self;omega
    rw [partialP,mul_add,mul_add,mul_one,← mul_assoc _ 3,← mul_assoc _ 2,map_add,map_add,
        coeff_mul_X_pow',coeff_mul_X_pow',ite_eq_right (by omega : ¬ e m≤n),
        ite_eq_right (by omega : ¬ e m+1≤n),add_zero,add_zero,ih]

lemma simpleStep (m : ℕ) : simple (m+1)=simple m*(1+X^(e m)) := by
  rw [simple,pow_succ,mul_two,sum_range_add,simple,mul_add,mul_one,sum_mul]
  congr 1
  apply sum_congr rfl
  intro j t
  rw [addBit m j (mem_range.mp t),pow_add]

theorem reduction (m : ℕ) : ∃ Q : R, partialP m=simple m+2*Q := by
  induction m with
  | zero =>
    refine ⟨0,?_⟩
    simp [partialP,simple,start,w]
  | succ m ih =>
    obtain ⟨Q,h⟩ := ih
    refine ⟨simple m*(X^(e m)+X^(e m+1))+Q*(1+3*X^(e m)+2*X^(e m+1)),?_⟩
    rw [partialP,h,simpleStep]
    ring

lemma coefficient (n : ℕ) : a n%2=coeff n (simple n)%2 := by
  obtain ⟨Q,h⟩ := reduction n
  rw [a,h,map_add,coeff_ofNat_mul]
  omega

theorem oddAt (j : ℕ) : a (start j)%2=1 := by
  have t : j<2^(start j) := (increasing.id_le j).trans_lt Nat.lt_two_pow_self
  rw [coefficient,simple,map_sum,sum_eq_single_of_mem j (mem_range.mpr t)]
  · rw [coeff_X_pow_self];rfl
  · intro k _ h
    rw [coeff_X_pow,ite_eq_right (fun e => h (increasing.injective e.symm))]

theorem parity (n : ℕ) : a n%2=1 ↔ ∃ j, n=start j := by
  constructor
  · intro h
    by_contra! z
    rw [coefficient,simple,map_sum] at h
    have t : (∑ j ∈ range (2^n), coeff n ((X:R)^(start j)))=0 := by
      apply sum_eq_zero
      intro j _
      rw [coeff_X_pow,ite_eq_right (z j)]
    rw [t] at h
    omega
  · rintro ⟨j,rfl⟩
    exact oddAt j

theorem runs (j : ℕ) :
    ruler (2*j+1)=1 ∧ a (start j)%2=1 ∧
    (∀ n, start j<n → n<start j+1+ruler (2*j+2) → a n%2=0) ∧
    start (j+1)=start j+1+ruler (2*j+2) := by
  have h : ruler (2*j+1)=1 := by
    rw [ruler,Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣2*j+1)]
  have y := gap j
  rw [h] at y
  refine ⟨h,oddAt j,?_,y⟩
  intro n l u
  by_contra z
  obtain ⟨i,rfl⟩ := (parity n).mp (by omega)
  have v := increasing.lt_iff_lt.mp l
  exact (not_lt.mpr (increasing.monotone (show j+1≤ i by omega))) (y.symm ▸ u)

#print axioms stable
#print axioms reduction
#print axioms parity
#print axioms runs
end
end RulerProduct
end
