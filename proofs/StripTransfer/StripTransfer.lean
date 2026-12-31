/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Strip paths with vertical increments -1,+1,+2.
  The last-edge decomposition works on types of paths, without listing paths.
  A247321, A247352 and related entries (Clark Kimberling).
-/
module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
namespace StripTransfer
noncomputable section
open PowerSeries

structure V (R : Type) where
  a : R
  b : R
  c : R
  d : R

variable {R : Type} [CommRing R]

def read (w v : V R) : R := w.a*v.a + w.b*v.b + w.c*v.c + w.d*v.d

/-- p weights an up-step, q a down-step, and r a double up-step. -/
def T (p q r : R) (v : V R) : V R :=
  ⟨q*v.b, p*v.a+q*v.c, r*v.a+p*v.b+q*v.d, r*v.b+p*v.c⟩

def atTime (p q r : R) (v : V R) : ℕ → V R
  | 0 => v
  | n+1 => T p q r (atTime p q r v n)

def obs (p q r : R) (v w : V R) (n : ℕ) := read w (atTime p q r v n)

theorem transfer (p q r : R) (v w : V R) (n : ℕ) :
    obs p q r v w (n+4) = 3*p*q*obs p q r v w (n+2) +
      2*r*q^2*obs p q r v w (n+1) - (p*q)^2*obs p q r v w n := by
  simp only [obs, atTime, T, read]
  ring

structure Box where
  obj : Type
  [finite : Finite obj]

attribute [instance] Box.finite

def join (x y : Box) : Box := ⟨x.obj ⊕ y.obj⟩
def size (x : Box) : ℤ := Nat.card x.obj

theorem size_join (x y : Box) : size (join x y) = size x + size y := by
  simp [size,join,Nat.card_sum]

structure Layer where
  a : Box
  b : Box
  c : Box
  d : Box

/-- A path is its prefix together with a summand specifying the final edge. -/
def extend (v : Layer) : Layer :=
  ⟨v.b,join v.a v.c,join v.a (join v.b v.d),join v.b v.c⟩

def paths (v : Layer) : ℕ → Layer
  | 0 => v
  | n+1 => extend (paths v n)

def sizes (v : Layer) : V ℤ := ⟨size v.a,size v.b,size v.c,size v.d⟩

theorem cardinality (v : Layer) (n : ℕ) : sizes (paths v n) = atTime 1 1 1 (sizes v) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [paths,atTime,← ih]
    simp [sizes,extend,T,size_join,add_assoc]

def single : Box := ⟨Unit⟩
def vacant : Box := ⟨Empty⟩
def low : Layer := ⟨single,vacant,vacant,vacant⟩
def high : Layer := ⟨vacant,single,vacant,vacant⟩

theorem seeds :
    sizes low = ⟨1,0,0,0⟩ ∧ sizes high = ⟨0,1,0,0⟩ := by
  simp [sizes,size,low,high,single,vacant]

def row (v : Layer) (w : V ℤ) (n : ℕ) := read w (sizes (paths v n))

theorem rec4 (v : Layer) (w : V ℤ) (n : ℕ) :
    row v w (n+4) = 3*row v w (n+2) + 2*row v w (n+1) - row v w n := by
  simpa [row,cardinality,obs] using transfer 1 1 1 (sizes v) w n

abbrev S := PowerSeries ℤ

def F (f : ℕ → ℤ) (i : ℕ) : S := mk fun n => f (n+i)
def Q : S := 1 - 3*X^2 - 2*X^3 + X^4
def P (f : ℕ → ℤ) : S :=
  C (f 0) + C (f 1)*X + (C (f 2)-3*C (f 0))*X^2 +
    (C (f 3)-3*C (f 1)-2*C (f 0))*X^3

theorem shift (f : ℕ → ℤ) (i : ℕ) :
    F f i - X*F f (i+1) - C (f i) = 0 := by
  have t := eq_X_mul_shift_add_const (F f i)
  simp only [F,coeff_mk,← coeff_zero_eq_constantCoeff_apply, zero_add,
    show ∀ n, n+1+i = n+(i+1) from fun n => by omega] at t
  unfold F
  linear_combination t

theorem gf (v : Layer) (w : V ℤ) : Q * F (row v w) 0 = P (row v w) := by
  let f := row v w
  have r : F f 4 - 3 * F f 2 - 2 * F f 1 + F f 0 = 0 := by
    ext n
    simp only [map_add,map_sub,show (3:S) = C (3:ℤ) by simp,
      show (2:S) = C (2:ℤ) by simp,coeff_C_mul,F,coeff_mk,add_zero,map_zero]
    unfold f
    rw [rec4]
    ring
  unfold Q P
  linear_combination (1 - 3*X^2 - 2*X^3) * shift f 0 +
    (X - 3*X^3) * shift f 1 + X^2 * shift f 2 + X^3 * shift f 3 + X^4 * r

theorem fromZero (a b c d : ℤ) :
    Q * F (row low ⟨a,b,c,d⟩) 0 =
    C a * (1 - 2*X^2 - X^3) + C b * (X + X^2 - X^3) +
    C c * (X + X^2 + X^3) + C d * (2*X^2 + 2*X^3) := by
  rw [gf]
  simp only [P,row,cardinality,seeds.1,atTime,T,read,map_add,map_mul,map_zero,map_one]
  ring

theorem fromOne (a b c d : ℤ) :
    Q * F (row high ⟨a,b,c,d⟩) 0 =
    C a * (X - X^3) + C b * (1 - X^2) +
    C c * (X + 2*X^2) + C d * (X + X^2 + X^3) := by
  rw [gf]
  simp only [P,row,cardinality,seeds.2,atTime,T,read,map_add,map_mul,map_zero,map_one]
  ring

theorem totals :
    Q * F (row low ⟨1,1,1,1⟩) 0 = 1 + 2*X + 2*X^2 + X^3 ∧
    Q * F (row high ⟨1,1,1,1⟩) 0 = 1 + 3*X + 2*X^2 := by
  rw [fromZero,fromOne,map_one]
  constructor <;> ring

#print axioms transfer
#print axioms cardinality
#print axioms rec4
#print axioms gf
#print axioms fromZero
#print axioms fromOne
#print axioms totals

end
end StripTransfer
end
