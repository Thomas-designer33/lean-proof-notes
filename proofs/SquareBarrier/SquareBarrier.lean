/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A270109. A factor of a(n)+1 cannot divide a primitive sum
  of two squares. The floor formula holds at every n at least two.
-/
module
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SquareBarrier

def seq (n : ℕ) := n^3+(n+1)*(n+2)

theorem sqMod (a : ℕ) : a^2%4=a%2 := by
  exact_mod_cast Int.sq_emod_four (a:ℤ)

theorem primitive {x y d : ℕ} (cop : x.Coprime y) (dv : d ∣ x^2+y^2) :
    d%4=1 ∨ d%4=2 := by
  have h : IsSquare (-1 : ZMod (x^2+y^2)) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl cop
  obtain ⟨a,b,e⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
    (ZMod.isSquare_neg_one_of_dvd dv h)
  have u := sqMod a
  have v := sqMod b
  have t : ¬ 4 ∣ d := by
    intro k
    have w := k.trans dv
    have i := sqMod x
    have j := sqMod y
    have c := Nat.dvd_gcd (by omega : 2∣x) (by omega : 2∣y)
    rw [cop.gcd_eq_one] at c
    omega
  omega

theorem barrier (n k x y : ℕ) (cop : x.Coprime y) :
    ¬ (n^2+4*k+3) ∣ x^2+y^2 := by
  intro dv
  have h := primitive cop dv
  have z := sqMod n
  omega

theorem nonsquare (n : ℕ) : ¬ IsSquare (seq n) := by
  rintro ⟨x,e⟩
  apply barrier n 0 x 1 (Nat.coprime_one_right _)
  rw [sq x,← e,seq]
  exact ⟨n+1,by ring⟩

theorem increasing : StrictMono seq := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold seq
  nlinarith

theorem floorFormula (n : ℕ) (h : 2 ≤ n) :
    seq n = Nat.sqrt ((n^2+2)^3)+n^2+2 := by
  have u : n^3+3*n = Nat.sqrt ((n^2+2)^3) := by
    apply Nat.eq_sqrt'.mpr
    constructor
    · nlinarith
    · have b := Nat.mul_le_mul_right (n^2) (show 3 ≤ 2*n by omega)
      nlinarith only [h,b]
  rw [← u,seq]
  ring

#print axioms primitive
#print axioms barrier
#print axioms nonsquare
#print axioms increasing
#print axioms floorFormula

end SquareBarrier
end
