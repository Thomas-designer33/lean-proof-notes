/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A267424. At every positive multiple of twelve the normalized
  Fibonacci value retains its residue modulo eight under doubling.
-/
module
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace FibObstruction

def F (n : ℕ) : ℤ := Nat.fib n
def Three (a : ℤ) := ∃ x y z : ℤ, a=x^2+y^2+z^2

theorem twelve (n : ℕ) :
    F (n+12) = 89*F n + 144*F (n+1) ∧
    F (n+12+1) = 144*F n + 233*F (n+1) := by
  have a : Nat.fib 11 = 89 := rfl
  have b : Nat.fib 12 = 144 := rfl
  have c : Nat.fib 13 = 233 := rfl
  unfold F
  rw [Nat.fib_add n 11,Nat.fib_add n 12,a,b,c]
  push_cast
  constructor <;> ring

theorem start (m : ℕ) :
    ∃ a b : ℤ, F (12*m) = 16*(m+8*a) ∧ F (12*m+1) = 1+8*b := by
  induction m with
  | zero => exact ⟨0,0,by norm_num [F]⟩
  | succ m ih =>
    obtain ⟨a,b,u,v⟩ := ih
    refine ⟨89*a+11*m+9*b+1,18*F (12*m)+29+233*b,?_⟩
    rw [mul_add,mul_one,(twelve _).1,(twelve _).2,u,v]
    push_cast
    constructor <;> ring

theorem twice (n : ℕ) : F (2*n) = F n*(2*F (n+1)-F n) := by
  have h : Nat.fib n ≤ 2 * Nat.fib (n+1) :=
    Nat.fib_le_fib_succ.trans (by omega)
  rw [F,Nat.fib_two_mul,Nat.cast_mul,Nat.cast_sub h]
  simp [F]

theorem lift (m j : ℕ) :
    ∃ a : ℤ, F (12*m*2^j) = 16*2^j*((m:ℤ)+8*a) := by
  induction j with
  | zero =>
    obtain ⟨a,_,u,_⟩ := start m
    exact ⟨a,by simpa using u⟩
  | succ j ih =>
    obtain ⟨a,h⟩ := ih
    obtain ⟨u,v,p,q⟩ := start (m*2^j)
    rw [← mul_assoc] at p q
    let b := v-((m*2^j:ℕ):ℤ)-8*u
    have e : 2*F (12*m*2^j+1)-F (12*m*2^j) = 2*(1+8*b) := by
      rw [p,q]
      unfold b
      ring
    refine ⟨a+((m:ℤ)+8*a)*b,?_⟩
    rw [show 12*m*2^(j+1)=2*(12*m*2^j) by rw [pow_succ];ring,twice,e,h,pow_succ]
    ring

theorem israel (k j : ℕ) :
    ∃ b : ℤ, F ((84+96*k)*4^j) = 4^(j+2)*(7+8*b) := by
  obtain ⟨a,h⟩ := lift (7+8*k) (2*j)
  refine ⟨k+a,?_⟩
  rw [show 84+96*k=12*(7+8*k) by ring,
    show (4:ℕ)^j = 2^(2*j) by rw [pow_mul];rfl,h,pow_mul]
  push_cast
  ring

lemma oddSquare (x : ℤ) (h : x%2=1) : x^2%8=1 := by
  obtain ⟨a,e⟩ : 2 ∣ x-1 := by omega
  have u : 2 ∣ a*(a+1) := by
    have t := Int.sq_emod_four a
    rw [mul_add,mul_one,← sq]
    omega
  obtain ⟨b,t⟩ := u
  have k : x^2 = 8*b+1 := by
    rw [show x=2*a+1 by omega]
    linear_combination 4*t
  omega

theorem notThree (b : ℤ) (j : ℕ) : ¬ Three (4^j*(7+8*b)) := by
  induction j with
  | zero =>
    rintro ⟨x,y,z,e⟩
    rw [pow_zero,one_mul] at e
    have u := Int.sq_emod_four x
    have v := Int.sq_emod_four y
    have w := Int.sq_emod_four z
    have i := oddSquare x (by omega)
    have l := oddSquare y (by omega)
    have m := oddSquare z (by omega)
    omega
  | succ j ih =>
    rintro ⟨x,y,z,e⟩
    rw [pow_succ,mul_right_comm] at e
    have u := Int.sq_emod_four x
    have v := Int.sq_emod_four y
    have w := Int.sq_emod_four z
    obtain ⟨a,rfl⟩ : 2 ∣ x := by omega
    obtain ⟨c,rfl⟩ : 2 ∣ y := by omega
    obtain ⟨d,rfl⟩ : 2 ∣ z := by omega
    apply ih
    refine ⟨a,c,d,?_⟩
    apply mul_left_cancel₀ (show (4:ℤ)≠0 by norm_num)
    linear_combination e

theorem scaled (k j : ℕ) : ¬ Three (F ((84+96*k)*4^j)) := by
  obtain ⟨b,h⟩ := israel k j
  rw [h]
  exact notThree b _

theorem unscaled (k : ℕ) : ¬ Three (F (10+12*k)) := by
  have t (n : ℕ) : ∃ b : ℤ, F (10+12*n)=7+8*b := by
    induction n with
    | zero =>
      have a : F 10 = 55 := rfl
      exact ⟨6,by norm_num [a]⟩
    | succ n ih =>
      obtain ⟨b,h⟩ := ih
      refine ⟨89*b+77+18*F (10+12*n+1),?_⟩
      rw [mul_add,mul_one,← add_assoc,(twelve _).1,h]
      ring
  obtain ⟨b,h⟩ := t k
  rw [h]
  simpa using notThree b 0

#print axioms lift
#print axioms israel
#print axioms notThree
#print axioms scaled
#print axioms unscaled

end FibObstruction
end
