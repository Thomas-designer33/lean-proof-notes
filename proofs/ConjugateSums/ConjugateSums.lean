/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Paul D. Hanna, three identities in OEIS A152422 (December 6, 2026).
  https://oeis.org/A152422
-/
module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Conjugate

def z : ℝ := (Real.sqrt 3-1)/2
def b : ℝ := Real.sqrt 3-1
def r : ℝ := 2-Real.sqrt 3

theorem square : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem bounds : 1<Real.sqrt 3 ∧ Real.sqrt 3<2 := by
  have h := Real.sqrt_nonneg 3
  constructor <;> nlinarith [square]

theorem small : 0<b ∧ b<1 := by unfold b; constructor <;> linarith [bounds.1,bounds.2]

theorem product : b*z=r := by unfold b z r; nlinarith [square]

theorem reciprocal (n : ℕ) : 1/z^n = (1+Real.sqrt 3)^n := by
  have h : 0<z := by unfold z; linarith [bounds.1]
  apply (div_eq_iff (pow_pos h n).ne').mpr
  rw [← mul_pow,show (1+Real.sqrt 3)*z=1 by unfold z; nlinarith [square],one_pow]

theorem trace (n : ℕ) :
    ∃ j : ℤ, ∃ k : ℤ, (1+Real.sqrt 3)^n = j + k*Real.sqrt 3 ∧
      (-b)^n = j - k*Real.sqrt 3 := by
  induction n with
  | zero => exact ⟨1,0,by simp⟩
  | succ n ih =>
    obtain ⟨j,k,h,e⟩ := ih
    refine ⟨j+3*k,j+k,?_⟩
    rw [pow_succ,pow_succ,h,e]
    unfold b
    push_cast
    constructor <;> nlinarith [congrArg (fun y : ℝ => (k:ℝ)*y) square]

def part (n : ℕ) := Int.fract (1/z^n)

theorem oddPart (n : ℕ) : part (2*n+1)=b^(2*n+1) := by
  obtain ⟨j,k,h,e⟩ := trace (2*n+1)
  rw [Odd.neg_pow (show Odd (2*n+1) from ⟨n,rfl⟩)] at e
  rw [part,reciprocal,h,Int.fract_eq_iff]
  refine ⟨(pow_pos small.1 _).le,pow_lt_one₀ small.1.le small.2 (by omega),2*j,?_⟩
  push_cast
  linarith

theorem evenPart (n : ℕ) : part (2*n+2)=1-b^(2*n+2) := by
  obtain ⟨j,k,h,e⟩ := trace (2*n+2)
  rw [Even.neg_pow (show Even (2*n+2) from ⟨n+1,by omega⟩)] at e
  rw [part,reciprocal,h,Int.fract_eq_iff]
  refine ⟨sub_nonneg.mpr (pow_lt_one₀ small.1.le small.2 (by omega)).le,
    sub_lt_self _ (pow_pos small.1 _),2*j-1,?_⟩
  push_cast
  linarith

theorem geometric {x u t : ℝ} (pos : 0<x) (lt : x<1) (id : t*(1-x^2)=u) :
    HasSum (fun n : ℕ => u*(x^2)^n) t := by
  have h : x^2<1 := pow_lt_one₀ pos.le lt (by omega)
  have e : u*(1-x^2)⁻¹=t := by
    rw [← div_eq_mul_inv]
    exact (div_eq_iff (by linarith)).mpr id.symm
  exact e ▸ (hasSum_geometric_of_lt_one (sq_nonneg x) h).mul_left u

theorem rsmall : 0<r ∧ r<1 := by unfold r; constructor <;> linarith [bounds.1,bounds.2]

theorem oddSum : HasSum (fun n : ℕ => part (2*n+1)*z^(2*n+1)) (Real.sqrt 3/6) := by
  have E : Real.sqrt 3/6*(1-r^2)=r := by
    unfold r
    nlinarith [square,congrArg (fun y : ℝ => Real.sqrt 3*y) square]
  have eq : (fun n : ℕ => part (2*n+1)*z^(2*n+1)) =
      (fun n : ℕ => r*(r^2)^n) := by
    funext n
    rw [oddPart,← mul_pow,product,pow_succ,pow_mul,mul_comm]
  rw [eq]
  exact geometric rsmall.1 rsmall.2 E

theorem bareSum : HasSum (fun n : ℕ => part (2*n+1)) ((3+Real.sqrt 3)/3) := by
  have e : (3+Real.sqrt 3)/3*(1-b^2)=b := by
    unfold b
    nlinarith [square,congrArg (fun y : ℝ => Real.sqrt 3*y) square]
  have eq : (fun n : ℕ => part (2*n+1)) = fun n : ℕ => b*(b^2)^n := by
    funext n
    rw [oddPart,pow_succ,pow_mul,mul_comm]
  rw [eq]
  exact geometric small.1 small.2 e

theorem evenSum : HasSum (fun n : ℕ => part (2*n+2)*z^(2*n+2))
    ((2*Real.sqrt 3-3)/6) := by
  have zpos : 0<z := by unfold z; linarith [bounds.1]
  have zlt : z<1 := by unfold z; linarith [bounds.2]
  have ez : (2*Real.sqrt 3-3)/3*(1-z^2)=z^2 := by
    unfold z
    nlinarith [square,congrArg (fun y : ℝ => Real.sqrt 3*y) square]
  have er : (2*Real.sqrt 3-3)/6*(1-r^2)=r^2 := by
    unfold r
    nlinarith [square,congrArg (fun y : ℝ => Real.sqrt 3*y) square]
  have e := (geometric zpos zlt ez).sub (geometric rsmall.1 rsmall.2 er)
  have eq : (fun n : ℕ => part (2*n+2)*z^(2*n+2)) =
      (fun n : ℕ => z^2*(z^2)^n-r^2*(r^2)^n) := by
    funext n
    rw [evenPart,sub_mul,one_mul,← mul_pow,product,pow_add,pow_mul,pow_add,pow_mul]
    ring
  rw [eq]
  rwa [show (2*Real.sqrt 3-3)/3-(2*Real.sqrt 3-3)/6=(2*Real.sqrt 3-3)/6 by ring] at e

theorem full : HasSum (fun n : ℕ => part (n+1)*z^(n+1)) z := by
  have eq := HasSum.even_add_odd (f:=fun n : ℕ => part (n+1)*z^(n+1)) oddSum evenSum
  rwa [show Real.sqrt 3/6+(2*Real.sqrt 3-3)/6=z by unfold z; ring] at eq

/-- Positive indices start at n+1, and odd indices at 2*n+1.
All three identities include convergence, as well as the alternative forms of the constants. -/
theorem A152422 :
    HasSum (fun n : ℕ => Int.fract (1/z^(n+1))*z^(n+1)) z ∧
    HasSum (fun n : ℕ => Int.fract (1/z^(2*n+1))*z^(2*n+1)) (Real.sqrt 3/6) ∧
    HasSum (fun n : ℕ => Int.fract (1/z^(2*n+1))) ((3+Real.sqrt 3)/3) ∧
    Real.sqrt 3/6=(1/2)*z/(1-z) ∧ (3+Real.sqrt 3)/3=1/(1-z) := by
  have nz : 1-z≠0 := by unfold z; linarith [bounds.2]
  refine ⟨full,oddSum,bareSum,?_,?_⟩ <;> rw [eq_div_iff nz] <;>
    unfold z <;> nlinarith [square]

#print axioms oddPart
#print axioms evenPart
#print axioms A152422
end Conjugate

