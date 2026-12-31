/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A251624 and A251625. A descent for the octagonal identity
  gives much stronger sharp congruences than the last digits.
-/
module
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace OctagonEdge

def oct (x : ℤ) := 3*x^2-2*x
def good (x y : ℤ) := 0≤x ∧ 0≤y ∧ oct x+oct (x+1)+oct (x+2)=oct y

def p : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => (2*(p n).1+3*(p n).2,(p n).1+2*(p n).2)

lemma descent (u v : ℤ) (a : 0≤u) (b : 0≤v) (h : u^2-3*v^2=1) :
    ∃ n : ℕ, p n=(u,v) := by
  generalize ht : v.toNat=t
  induction t using Nat.strong_induction_on generalizing u v with
  | ind t ih =>
    by_cases z : v=0
    · subst v
      have : u=1 := by nlinarith
      subst u
      exact ⟨0,rfl⟩
    have g : v<u := by nlinarith
    have r : 3*v≤2*u := by nlinarith
    have s : u≤2*v := by nlinarith [show 1≤v by omega]
    have e : (2*u-3*v)^2-3*(2*v-u)^2=1 := by linarith only [h]
    obtain ⟨n,d⟩ := ih (2*v-u).toNat (by omega) (2*u-3*v) (2*v-u)
      (by omega) (by omega) e rfl
    refine ⟨n+1,?_⟩
    rw [p,d]
    ext <;> dsimp <;> ring

lemma modFour (t : ℤ) : t^2%4=t%2 := by
  have e : t=2*(t/2)+t%2 := by omega
  have v : (t%2)^2=t%2 := by
    rcases Int.emod_two_eq_zero_or_one t with h|h <;> rw [h] <;> norm_num
  have u : t^2=4*((t/2)^2+(t/2)*(t%2))+t%2 := by
    calc
      _=(2*(t/2)+t%2)^2 := congrArg (·^2) e
      _=_ := by linear_combination v
  omega

lemma halve (u v m : ℤ) (h : u^2-3*v^2=4*m) :
    ∃ x y : ℤ, u=2*x ∧ v=2*y ∧ x^2-3*y^2=m := by
  have a := modFour u
  have b := modFour v
  have e : u=2*(u/2) := by omega
  have f : v=2*(v/2) := by omega
  refine ⟨_,_,e,f,?_⟩
  have q : (2*(u/2))^2-3*(2*(v/2))^2=4*m := by rw [← e,← f,h]
  linarith only [q]

lemma residues (n : ℕ) : 3∣(p n).1-(-1:ℤ)^n ∧ 3∣(p n).2+n*(p n).1 := by
  induction n with
  | zero => norm_num [p]
  | succ n ih =>
    simp only [p,pow_succ,Nat.cast_succ]
    constructor
    · omega
    · obtain ⟨q,e⟩ := ih.2
      refine ⟨(p n).1+((n:ℤ)+1)*(p n).2+2*q,?_⟩
      linear_combination 2*e

lemma index (n : ℕ) (h : (p n).1%3=2) (t : (p n).2%3=2) :
    ∃ j, n=6*j+5 := by
  obtain ⟨a,b⟩ := residues n
  have y : ¬2∣n := by
    rintro ⟨k,rfl⟩
    rw [pow_mul,neg_one_sq,one_pow] at a
    omega
  have z : (3:ℤ)∣n*((p n).1-2) := dvd_mul_of_dvd_right (by omega) _
  rw [mul_sub] at z
  exact ⟨n/6,by omega⟩

theorem classify {x y : ℤ} (h : good x y) :
    ∃ j : ℕ, 3*y-1=4*(p (6*j+5)).1 ∧ 3*x+2=4*(p (6*j+5)).2 := by
  obtain ⟨a,b,c⟩ := h
  unfold oct at c
  have e : (3*y-1)^2-3*(3*x+2)^2=4*4 := by linear_combination -3*c
  obtain ⟨r,s,u,v,q⟩ := halve _ _ 4 e
  obtain ⟨i,j,f,g,l⟩ := halve r s 1 q
  obtain ⟨n,w⟩ := descent i j (by omega) (by omega) l
  obtain ⟨d,rfl⟩ := index n (by rw [w];dsimp;omega) (by rw [w];dsimp;omega)
  refine ⟨d,?_⟩
  rw [w]
  dsimp
  omega

def orbit : ℕ → ℤ × ℤ
  | 0 => (278,483)
  | n+1 => (1351*(orbit n).1 + 780*(orbit n).2 + 640,
            2340*(orbit n).1 + 1351*(orbit n).2 + 1110)

lemma six (n : ℕ) :
    p (n+6)=(1351*(p n).1+2340*(p n).2,780*(p n).1+1351*(p n).2) := by
  rw [p,p,p,p,p,p]
  ext <;> dsimp <;> ring

lemma link (j : ℕ) : 3*(orbit j).2-1=4*(p (6*j+5)).1 ∧
    3*(orbit j).1+2=4*(p (6*j+5)).2 := by
  induction j with
  | zero => norm_num [orbit,p]
  | succ j ih =>
    rw [show 6*(j+1)+5=6*j+5+6 by omega,six,orbit]
    dsimp
    omega

lemma orbitGood (j : ℕ) : good (orbit j).1 (orbit j).2 := by
  induction j with
  | zero => norm_num [orbit,good,oct]
  | succ j ih =>
    rcases ih with ⟨a,b,c⟩
    unfold oct at c
    rw [orbit]
    unfold good oct
    dsimp
    refine ⟨by omega,by omega,?_⟩
    linear_combination c

theorem allSolutions (x y : ℤ) : good x y ↔ ∃ j, orbit j=(x,y) := by
  constructor
  · intro h
    obtain ⟨j,a,b⟩ := classify h
    have t := link j
    refine ⟨j,?_⟩
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  · rintro ⟨j,h⟩
    have t := orbitGood j
    rwa [h] at t

theorem congruences {x y : ℤ} (h : good x y) :
    x%40=38 ∧ y%480=3 := by
  obtain ⟨j,v⟩ := (allSolutions x y).mp h
  suffices (orbit j).1%40=38 ∧ (orbit j).2%480=3 by rwa [v] at this
  clear v
  induction j with
  | zero => norm_num [orbit]
  | succ j ih =>
    rw [orbit]
    dsimp
    omega

theorem digits {x y : ℤ} (h : good x y) : x%10=8 ∧ y%10=3 := by
  have := congruences h
  omega

theorem optimal (m : ℤ) :
    ((∀ x y, good x y → m∣x-278) ↔ m∣40) ∧
    ((∀ x y, good x y → m∣y-483) ↔ m∣480) := by
  have e : good 752958 1304163 := orbitGood 1
  have v : good 2034494038 3523847043 := orbitGood 2
  constructor
  · constructor
    · intro h
      have a := h _ _ e
      have b := h _ _ v
      have d := dvd_sub b (dvd_mul_of_dvd_right a 2703)
      norm_num at d a
      have t := dvd_sub a (dvd_mul_of_dvd_right d 2688)
      norm_num at t
      exact t
    · intro t x y h
      exact dvd_trans t (by have := congruences h;omega)
  · constructor
    · intro h
      have a := h _ _ e
      have b := h _ _ v
      have d := dvd_sub (dvd_mul_of_dvd_right a 2703) b
      norm_num at d
      exact d
    · intro t x y h
      exact dvd_trans t (by have := congruences h;omega)

#print axioms classify
#print axioms allSolutions
#print axioms congruences
#print axioms digits
#print axioms optimal

end OctagonEdge
end
