/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Ilya Gutkovskiy, OEIS A308745.
  Peter Bala's continued fractions with both parameters, 18 December 2020.
  https://oeis.org/A308745
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace TwinFractions
open PowerSeries
variable {K : Type*} [CommRing K]

/-- Denominator and numerator for n levels.
    One outer step is r ↦ 1/(1-(a*x+b*x²)r). -/
def left (x : K) : ℕ → K → K → K × K
  | 0, _, _ => (1,1)
  | n+1, a, b =>
    let z := left x n (a*x) (b*x^2)
    (z.1-(a*x+b*x^2)*z.2,z.1)

def F (x : K) (n : ℕ) (a b : K) := (left x n a b).1
def V (x : K) (n : ℕ) (a b : K) := (left x n a b).2

/-- The alternating fraction in pairs of levels, with residual tail 1. -/
def right (x : K) : ℕ → K → K → K × K
  | 0, _, _ => (1,1)
  | n+1, a, u =>
    let z := right x n (a*x^2) u
    let v := z.1-a*x^2*z.2
    ((1+u)*v-(u+a*x)*z.1,v)

def H (x : K) (n : ℕ) (a u : K) := (right x n a u).1
def J (x : K) (n : ℕ) (a u : K) := (right x n a u).2

variable (x : K) (n : ℕ) (a b u : K)
theorem fs : F x (n+1) a b =
    F x n (a*x) (b*x^2) - (a*x+b*x^2) * V x n (a*x) (b*x^2) := rfl
theorem vs : V x (n+1) a b = F x n (a*x) (b*x^2) := rfl
theorem hs : H x (n+1) a u =
    (1+u) * J x (n+1) a u - (u+a*x) * H x n (a*x^2) u := rfl
theorem js : J x (n+1) a u =
    H x n (a*x^2) u - a*x^2 * J x n (a*x^2) u := rfl

/-- Shift only the first of the two parameters. -/
def W := F x n a b - F x n (a*x) b + a*x*V x n (a*x) b
def Z := (a*x+b*x^2)*V x n (a*x) (b*x^2) - b*x^2*V x n (a*x^2) (b*x^2)
    - a*x*F x n (a*x^2) (b*x^2)

theorem wrule : W x (n+1) a b = W x n (a*x) (b*x^2) - Z x n a b := by
  simp only [W,Z,fs,vs,show a*x*x=a*x^2 by ring]
  ring

theorem zrule : Z x (n+1) a b = (a*x+b*x^2)*W x n (a*x^2) (b*x^4) := by
  simp only [W,Z,vs,fs,show a*x*x=a*x^2 by ring,show b*x^2*x^2=b*x^4 by ring]
  ring

theorem shifts :
    a*x^(n+1) ∣ W x n a b ∧ a*x^(n+2) ∣ Z x n a b := by
  induction n generalizing a b with
  | zero => simp [W,Z,F,V,left]
  | succ n ih =>
    constructor
    · rw [wrule]
      apply dvd_sub _ (ih a b).2
      rw [show a*x^(n+1+1)=a*x*x^(n+1) by ring]
      exact (ih (a*x) (b*x^2)).1
    · rw [zrule,show a*x^(n+1+2)=a*x^2*x^(n+1) by ring]
      exact dvd_mul_of_dvd_right (ih (a*x^2) (b*x^4)).1 _

theorem below : V x (n+1) a (a*u) - J x (n+1) a u =
    W x n (a*x) (a*u*x^2) + (F x n (a*x^2) (a*x^2*u) - H x n (a*x^2) u) -
    a*x^2*(V x n (a*x^2) (a*x^2*u) - J x n (a*x^2) u) := by
  simp only [W,vs,js,show a*x*x=a*x^2 by ring,show a*u*x^2=a*x^2*u by ring]
  ring

theorem above : F x (n+1) a (a*u) - H x (n+1) a u =
    (1+u)*(V x (n+1) a (a*u) - J x (n+1) a u) -
    (u+a*x)*(F x n (a*x^2) (a*x^2*u) - H x n (a*x^2) u) -
    u*W x n (a*x) (a*u*x^2) - Z x n a (a*u) := by
  simp only [W,Z,fs,vs,hs,show a*x*x=a*x^2 by ring,show a*u*x^2=a*x^2*u by ring]
  ring

theorem compare_pairs :
    a*x^(n+1) ∣ F x n a (a*u) - H x n a u ∧
    a*x^(n+1) ∣ V x n a (a*u) - J x n a u := by
  induction n generalizing a with
  | zero => simp [F,H,V,J,left,right]
  | succ n ih =>
    have h : a*x^(n+1+1) ∣ a*x^2*x^(n+1) := by
      exact ⟨x,by ring⟩
    have w : a*x^(n+1+1) ∣ W x n (a*x) (a*u*x^2) := by
      rw [show a*x^(n+1+1)=a*x*x^(n+1) by ring]
      exact (shifts x n (a*x) (a*u*x^2)).1
    have f := h.trans (ih (a*x^2)).1
    have v := h.trans (ih (a*x^2)).2
    have j : a*x^(n+1+1) ∣ V x (n+1) a (a*u) - J x (n+1) a u := by
      rw [below]
      exact dvd_sub (dvd_add w f) (dvd_mul_of_dvd_right v _)
    refine ⟨?_,j⟩
    rw [above]
    exact dvd_sub (dvd_sub (dvd_sub (dvd_mul_of_dvd_right j _)
      (dvd_mul_of_dvd_right f _)) (dvd_mul_of_dvd_right w _)) (shifts x n a (a*u)).2

theorem small :
    a*x ∣ F x n a (a*u) - 1 ∧ a*x ∣ V x n a (a*u) - 1 := by
  induction n generalizing a u with
  | zero => simp [F,V,left]
  | succ n ih =>
    have e := dvd_trans (dvd_mul_right (a*x) x) (ih (a*x) (u*x)).1
    rw [show a*x*(u*x)=a*u*x^2 by ring] at e
    rw [vs,fs,sub_right_comm]
    exact ⟨dvd_sub e (dvd_mul_of_dvd_left ⟨1+u*x,by ring⟩ _),e⟩

theorem stable (d n m : ℕ) (hn : d ≤ n) (hm : d ≤ m) :
    a*x^(d+1) ∣ F x n a (a*u) - F x m a (a*u) ∧
    a*x^(d+1) ∣ V x n a (a*u) - V x m a (a*u) := by
  induction d generalizing n m a u with
  | zero =>
    have f := dvd_sub (small x n a u).1 (small x m a u).1
    have g := dvd_sub (small x n a u).2 (small x m a u).2
    simpa using And.intro f g
  | succ d ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have e := ih (a*x) (u*x) n m (by omega) (by omega)
    rw [show a*x*(u*x)=a*u*x^2 by ring,show a*x*x^(d+1)=a*x^(d+1+1) by ring] at e
    rw [vs,vs,fs,fs]
    refine ⟨?_,e.1⟩
    rw [sub_sub_sub_comm,←mul_sub]
    exact dvd_sub e.1 (dvd_mul_of_dvd_right e.2 _)

theorem compare_depth (d n m : ℕ) (hn : d ≤ n) (hm : d ≤ m) :
    x^(d+1) ∣ F x n a (a*u) - H x m a u ∧
    x^(d+1) ∣ V x n a (a*u) - J x m a u := by
  have e := stable x a u d n m hn hm
  have g := compare_pairs x m a u
  have fd : x^(d+1) ∣ a*x^(d+1) := dvd_mul_left _ _
  have fm : x^(d+1) ∣ a*x^(m+1) := dvd_mul_of_dvd_right
    (pow_dvd_pow x (by omega : d+1 ≤ m+1)) _
  exact ⟨by simpa using dvd_add (fd.trans e.1) (fm.trans g.1),
    by simpa using dvd_add (fd.trans e.2) (fm.trans g.2)⟩

theorem cross (d n m : ℕ) (hn : d ≤ n) (hm : d ≤ m) :
    x^(d+1) ∣ V x n a (a*u)*H x m a u - J x m a u*F x n a (a*u) := by
  have e := compare_depth x a u d n m hn hm
  have t := dvd_sub (dvd_mul_of_dvd_left e.2 (H x m a u))
    (dvd_mul_of_dvd_right e.1 (J x m a u))
  rw [sub_mul,mul_sub,sub_sub_sub_comm] at t
  simpa using t

section Series
variable {L : Type*} [Field L] (t v : PowerSeries L)

theorem fc (n : ℕ) :
    constantCoeff (F X n t v) = 1 := by
  induction n generalizing t v with
  | zero => simp [F,left]
  | succ n ih => simp [fs,ih]

theorem hc (n : ℕ) :
    constantCoeff (H X n t v) = 1 := by
  induction n generalizing t with
  | zero => simp [H,right]
  | succ n ih => simp [hs,js,ih]

def simple (n : ℕ) := V X n t (t*v) * (F X n t (t*v))⁻¹
def paired (m : ℕ) := J X m t v * (H X m t v)⁻¹

/-- Coefficient d is stable with at least d levels on the left and d pairs
    on the right. Both parameters may themselves be formal series. -/
theorem bala (d n m : ℕ) (hn : d ≤ n) (hm : d ≤ m) :
    coeff d (simple t v n) = coeff d (paired t v m) := by
  have h := cross X t v d n m hn hm
  have h1 := PowerSeries.mul_inv_cancel (F X n t (t*v)) (by rw [fc]; exact one_ne_zero)
  have h2 := PowerSeries.mul_inv_cancel (H X m t v) (by rw [hc]; exact one_ne_zero)
  have e : simple t v n - paired t v m =
      (V X n t (t*v)*H X m t v - J X m t v*F X n t (t*v)) *
      ((F X n t (t*v))⁻¹ * (H X m t v)⁻¹) := by
    unfold simple paired
    linear_combination (J X m t v * (H X m t v)⁻¹)*h1 -
      (V X n t (t*v) * (F X n t (t*v))⁻¹)*h2
  have b : (X : PowerSeries L)^(d+1) ∣ simple t v n - paired t v m :=
    e.symm ▸ dvd_mul_of_dvd_left h _
  have eq := (X_pow_dvd_iff.mp b) d (Nat.lt_succ_self _)
  rwa [map_sub,sub_eq_zero] at eq

#print axioms cross
#print axioms bala
end Series
end TwinFractions
end
