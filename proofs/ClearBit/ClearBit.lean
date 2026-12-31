/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A261892. Without the multiple requirement the exact answer is
  the largest power of two dividing n+1. With that requirement,
  the argument classifies the multipliers for a single run of ones.
-/
module
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace ClearBit
open Nat

lemma doubles (x y : ℕ) : (2*x &&& 2*y)=2*(x &&& y) := by
  simpa [Nat.bit_false] using Nat.land_bit false x false y

lemma strip (x m : ℕ) : (2*x+1 &&& m)=0 ↔ ∃ u, m=2*u ∧ (x &&& u)=0 := by
  have e (u : ℕ) : (2*x+1 &&& 2*u)=2*(x &&& u) := by
    simpa [Nat.bit_false,Nat.bit_true] using Nat.land_bit true x false u
  constructor
  · intro h
    have p : 2∣m := by
      by_contra d
      have r : m=2*(m/2)+1 := by omega
      have t : (2*x+1 &&& (2*(m/2)+1))=2*(x &&& (m/2))+1 := by
        simpa [Nat.bit_true] using Nat.land_bit true x true (m/2)
      rw [← r,h] at t
      omega
    obtain ⟨u,rfl⟩ := p
    rw [e] at h
    exact ⟨u,rfl,by omega⟩
  · rintro ⟨u,rfl,h⟩
    rw [e,h,mul_zero]

theorem split {n k l : ℕ} (h : n+1=2^k*l) (m : ℕ) :
    (n &&& m)=0 ↔ ∃ u : ℕ, m=2^k*u ∧ ((l-1) &&& u)=0 := by
  induction k generalizing n m with
  | zero =>
    rw [pow_zero,one_mul] at h
    simp [← h]
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h
    rw [show n=2*(2^k*l-1)+1 by omega,strip,pow_succ']
    simp only [mul_assoc]
    constructor
    · rintro ⟨x,rfl,e⟩
      obtain ⟨u,d,z⟩ := (ih (by omega : 2^k*l-1+1=2^k*l) x).mp e
      exact ⟨u,by rw [d],z⟩
    · rintro ⟨u,rfl,z⟩
      exact ⟨_,rfl,(ih (by omega : 2^k*l-1+1=2^k*l) _).mpr ⟨u,rfl,z⟩⟩

def free (n : ℕ) := {m : ℕ | 0<m ∧ (n &&& m)=0}
def multiples (n : ℕ) := {m : ℕ | m∈free n ∧ n∣m}

theorem minimum {n k l : ℕ} (h : n+1=2^k*l) (o : Odd l) :
    IsLeast (free n) (2^k) ∧ ∀ i, 2^i∣n+1 → i≤k := by
  obtain ⟨w,rfl⟩ := o
  have t : ((2*w+1-1) &&& 1)=0 := by
    rw [Nat.add_sub_cancel]
    simp
  refine ⟨⟨⟨by positivity,(split h _).mpr ⟨1,by simp,t⟩⟩,?_⟩,?_⟩
  · rintro m ⟨p,e⟩
    obtain ⟨u,z,_⟩ := (split h m).mp e
    exact Nat.le_of_dvd p ⟨u,z⟩
  · intro i d
    by_contra! p
    have u := dvd_trans (pow_dvd_pow 2 (show k+1≤i from p)) d
    rw [h,pow_succ,Nat.mul_dvd_mul_iff_left (by positivity)] at u
    omega

theorem marcus (n : ℕ) : ∃ k : ℕ, 2^k∣n+1 ∧ (∀ i, 2^i∣n+1 → i≤k) ∧ IsLeast (free n) (2^k) := by
  obtain ⟨k,l,o,h⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n+1≠0)
  have ⟨a,b⟩ := minimum h o
  exact ⟨k,⟨l,h⟩,b,a⟩

theorem shifted (r x y : ℕ) :
    (2^r*x &&& 2^r*y)=2^r*(x &&& y) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ',mul_assoc 2 _ x,mul_assoc 2 _ y,doubles,ih,mul_assoc]

lemma oneRun (w m : ℕ) : ((2^w-1) &&& m)=0 ↔ 2^w∣m := by
  have u : 1≤(2:ℕ)^w := Nat.one_le_two_pow
  rw [split (show 2^w-1+1=2^w*1 by omega)]
  simp [dvd_def]

def run (r w : ℕ) := 2^r*(2^w-1)

theorem multiplier (r w j : ℕ) : (run r w &&& (run r w*j))=0 ↔ 2^w∣j := by
  have u : 1≤(2:ℕ)^w := Nat.one_le_two_pow
  have c : (2^w).Coprime (2^w-1) := by
    have z : (2^w-1+1).Coprime (2^w-1) := coprime_self_add_left.mpr (coprime_one_left _)
    rwa [Nat.sub_add_cancel u] at z
  rw [run,mul_assoc,shifted,Nat.mul_eq_zero,or_iff_right (by positivity : (2:ℕ)^r≠0),oneRun]
  exact ⟨c.dvd_of_dvd_mul_left,fun e => dvd_mul_of_dvd_right e _⟩

theorem leastMultiple (r w : ℕ) (p : 0<w) :
    IsLeast (multiples (run r w)) (run r w*2^w) := by
  have h : 0<run r w := by
    have v : 1<(2:ℕ)^w := one_lt_pow₀ (by omega) p.ne'
    unfold run
    exact Nat.mul_pos (by positivity) (by omega)
  refine ⟨⟨⟨Nat.mul_pos h (by positivity),(multiplier r w _).mpr dvd_rfl⟩,dvd_mul_right _ _⟩,?_⟩
  rintro m ⟨⟨t,e⟩,⟨j,rfl⟩⟩
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_mul_pos_left t) ((multiplier r w j).mp e))

#print axioms split
#print axioms minimum
#print axioms marcus
#print axioms multiplier
#print axioms leastMultiple

end ClearBit
end
