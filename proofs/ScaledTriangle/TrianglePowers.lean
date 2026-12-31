/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Two conjectured generating functions of Colin Barker, 30 April 2017.
  Start with the defining condition that a triangular number plus one
  is a square. Descent gives the ordered solutions before any series work.
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open PowerSeries
namespace TrianglePowers

def tri (n : ℕ) := n*(n+1)/2
lemma twice (n : ℕ) : 2*tri n=n*(n+1) := by
  have e : 2∣n*(n+1) := by
    rcases Nat.even_or_odd n with ⟨k,h⟩|⟨k,h⟩
    · exact ⟨k*(n+1),by rw [h];ring⟩
    · exact ⟨n*(k+1),by rw [h];ring⟩
  exact Nat.mul_div_cancel' e

abbrev R := PowerSeries ℤ
def G (f : ℕ → ℤ) : R := PowerSeries.mk f
def first (f : ℕ → ℤ) : R := C (f 0)+C (f 1)*X
def second (f : ℕ → ℤ) : R := C (f 2)+C (f 3)*X
def geom : R := G (fun _ => 1)
def D (m : R) : R := 1-m*X^2+X^4

lemma pull (f : ℕ → ℤ) : G f=C (f 0)+X*G (fun i => f (i+1)) := by
  ext n
  cases n with
  | zero => simp only [G,coeff_mk,map_add,coeff_zero_C,coeff_zero_X_mul,add_zero]
  | succ n => simp only [G,coeff_mk,map_add,coeff_succ_C,coeff_succ_X_mul,zero_add]

lemma geometric : (1-X)*geom=1 := by
  have h:=pull (fun _ => 1)
  rw [map_one] at h
  unfold geom
  linear_combination h

lemma pullTwo (f : ℕ → ℤ) : G f=first f+X^2*G (fun i => f (i+2)) := by
  rw [pull,pull]
  unfold first
  ring

lemma Gadd (f g : ℕ → ℤ) : G (fun i => f i+g i)=G f+G g := by
  ext n;simp [G]
lemma Gsub (f g : ℕ → ℤ) : G (fun i => f i-g i)=G f-G g := by
  ext n;simp [G]
lemma Gscale (c : ℤ) (f : ℕ → ℤ) : G (fun i => c*f i)=C c*G f := by
  ext n;simp [G]

theorem transport (u v : ℕ → ℤ) (p q c : ℤ)
    (h : ∀ n, u (n+4)+u n=p*u (n+2)+q*v (n+2)+c) :
    D (C p)*G u=first u+X^2*(second u-C p*first u)+
      C q*X^2*(G v-first v)+C c*X^4*geom := by
  have f:=pullTwo u
  have g:=pullTwo (fun n => u (n+2))
  change G (fun n => u (n+2))=second u+X^2*G (fun n=>u (n+4)) at g
  have m := pullTwo v
  have t:=congrArg G (funext h)
  change G (fun n => u (n+4)+u n)=G (fun n => p*u (n+2)+q*v (n+2)+c) at t
  rw [Gadd,Gadd,Gadd,Gscale,Gscale] at t
  have eq : G (fun _ => c)=C c*geom := by simpa [geom] using Gscale c (fun _ => 1)
  rw [eq] at t
  unfold D
  linear_combination (1-C p*X^2)*f+X^2*g+X^4*t-C q*X^2*m

def Result (u v : ℕ → ℤ) (p q c : ℤ) : Prop :=
    D (C p)*G u=first u+X^2*(second u-C p*first u)+
      C q*X^2*(G v-first v)+C c*X^4*geom

structure Trace (u : ℕ → ℤ) (M K : ℤ) : Prop where
  recurrence (n : ℕ) : u (n+4)+u n=M*u (n+2)
  norm (n : ℕ) : u n^2+u (n+2)^2-M*u n*u (n+2)=K

variable {u : ℕ → ℤ} {M K : ℤ} (h : Trace u M K)
include h
lemma pure (n : ℕ) : u (n+4)*u n=u (n+2)^2-K := by
  linear_combination u n*h.recurrence n - h.norm n

theorem powerOne : Result u u M 0 0 := transport u u M 0 0 (fun n => by simpa using h.recurrence n)

theorem powerTwo : Result (fun n=>u n^2) u (M^2-2) 0 (2*K) := transport (fun n=>u n^2) u (M^2-2) 0 (2*K) (fun n => by
  have r := h.recurrence n
  have t := pure h n
  linear_combination (u (n+4)+u n+M*u (n+2))*r-2*t)

theorem powerThree : Result (fun n=>u n^3) u (M^3-3*M) (3*M*K) 0 := transport (fun n=>u n^3) u (M^3-3*M) (3*M*K) 0 (fun n => by
  have r:=h.recurrence n
  have t:=pure h n
  linear_combination ((u (n+4)+u n)^2+(u (n+4)+u n)*M*u (n+2)+(M*u (n+2))^2-
    3*u (n+4)*u n)*r-3*M*u (n+2)*t)

theorem powerFour : Result (fun n=>u n^4) (fun n=>u n^2) (M^4-4*M^2+2) (4*(M^2-1)*K) (2*K^2) := transport (fun n=>u n^4) (fun n=>u n^2)
    (M^4-4*M^2+2) (4*(M^2-1)*K) (2*K^2) (fun n => by
  have f : u (n+4)^2+u n^2=(M^2-2)*u (n+2)^2+2*K := by
    linear_combination (u (n+4)+u n+M*u (n+2))*h.recurrence n-2*pure h n
  linear_combination (u (n+4)^2+u n^2+(M^2-2)*u (n+2)^2+2*K)*f-
    2*(u (n+4)*u n+u (n+2)^2-K)*pure h n)
omit h

def pair : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | 1 => (2,2)
  | n+2 => (3*(pair n).1+4*(pair n).2+1,2*(pair n).1+3*(pair n).2+1)
def b (n : ℕ) := (pair n).1
def y (n : ℕ) := (pair n).2

lemma stepB (n : ℕ) : b (n+2)=3*b n+4*y n+1 := by simp only [b,y,pair]
lemma stepY (n : ℕ) : y (n+2)=2*b n+3*y n+1 := by simp only [b,y,pair]

lemma rising (n : ℕ) : b n<b (n+1) ∧ y n<y (n+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain _|_|n:=n
    · norm_num [b,y,pair]
    · norm_num [b,y,pair]
    have := ih n (by omega)
    change b (n+2)<b (n+1+2) ∧ y (n+2)<y (n+1+2)
    rw [stepB n,stepB (n+1),stepY n,stepY (n+1)]
    omega

theorem increasing : StrictMono b := strictMono_nat_of_lt_succ fun n => (rising n).1

theorem pell (n : ℕ) : (2*b n+1)^2+7=8*y n^2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain _|_|n:=n
    · norm_num [b,y,pair]
    · norm_num [b,y,pair]
    change (2*b (n+2)+1)^2+7=8*y (n+2)^2
    rw [stepB,stepY]
    nlinarith only [ih n (by omega)]

lemma descend (t q : ℕ) (eq : (2*t+1)^2+7=8*q^2) : ∃ i, b i=t ∧ y i=q := by
  induction q using Nat.strong_induction_on generalizing t with
  | ind q ih =>
    have p : 1≤q := by nlinarith
    by_cases h : q≤2
    · rcases show q=1 ∨ q=2 by omega with rfl|rfl
      · exact ⟨0,by norm_num [b,pair];nlinarith,by simp [y,pair]⟩
      · exact ⟨1,by norm_num [b,pair];nlinarith,by simp [y,pair]⟩
    have x : 8*q<3*(2*t+1) := by nlinarith
    have w : 2*t+1<3*q := by nlinarith
    have v : 2*q<2*t+1 := by nlinarith
    let j:=3*t+1-4*q
    let k:=3*q-(2*t+1)
    have l : k<q := by unfold k;omega
    have e : t=3*j+4*k+1 := by unfold j k;omega
    have f : q=2*j+3*k+1 := by unfold j k;omega
    obtain ⟨i,r,s⟩:=ih k l j (by rw [e,f] at eq;nlinarith only [eq])
    exact ⟨i+2,by rw [stepB,r,s,e.symm],by rw [stepY,r,s,f.symm]⟩

lemma square (n : ℕ) : tri (b n)+1=y n^2 := by
  nlinarith only [twice (b n),pell n]

theorem complete (t : ℕ) : (∃ i, b i=t) ↔ ∃ q : ℕ, tri t+1=q^2 := by
  constructor
  · rintro ⟨i,rfl⟩;exact ⟨_,square i⟩
  · rintro ⟨q,e⟩
    obtain ⟨i,u,_⟩:=descend t q (by nlinarith only [e,twice t])
    exact ⟨_,u⟩

def root (n : ℕ) : ℤ := y n
theorem system : Trace root 6 (-7) := by
  constructor
  · intro n
    change root (n+2+2)+_ = _
    simp only [root,stepY (n+2),stepY n,stepB n]
    push_cast
    ring
  · intro n
    have t:=(show (2*(b n:ℤ)+1)^2+7=8*(y n:ℤ)^2 by exact_mod_cast pell n)
    simp only [root,stepY n]
    push_cast
    nlinarith only [t]

#print axioms complete
#print axioms increasing
#print axioms system
def A (n : ℕ) : ℤ := (tri (b n):ℤ)*root n
def B (n : ℕ) : ℤ := (tri (b n):ℤ)^2

lemma outA : G A=G (fun n=>root n^3)-G root := by
  rw [←Gsub]
  apply congrArg G
  funext n
  have t : (tri (b n):ℤ)+1=root n^2 := by unfold root;exact_mod_cast square n
  unfold A
  linear_combination root n*t

lemma outB : G B=G (fun n=>root n^4)-2*G (fun n=>root n^2)+geom := by
  have w : 2*G (fun n=>root n^2)=G (fun n=>2*root n^2) := by
    simpa using (Gscale 2 (fun n=>root n^2)).symm
  rw [w,←Gsub,geom,←Gadd]
  apply congrArg G
  funext n
  have t : (tri (b n):ℤ)+1=root n^2 := by unfold root;exact_mod_cast square n
  unfold B
  linear_combination ((tri (b n):ℤ)+root n^2-1)*t

lemma y0 : root 0=1 := by norm_num [root,y,pair]
lemma y1 : root 1=2 := by norm_num [root,y,pair]
lemma y2 : root 2=4 := by norm_num [root,y,pair]
lemma y3 : root 3=11 := by norm_num [root,y,pair]

theorem A285955 :
    (1+14*X-X^2)*(1+2*X-X^2)*(1-2*X-X^2)*(1-14*X-X^2)*G A=
    6*X*(1-X)*(1+11*X+27*X^2+11*X^3+X^4) := by
  have f:=powerOne system
  have g:=powerThree system
  norm_num [Result,D,first,second,y0,y1,y2,y3] at f g
  rw [outA]
  linear_combination (1-6*X^2+X^4)*g+(-126*X^2-(1-198*X^2+X^4))*f

theorem A285985 :
    (1-X)*(1-34*X+X^2)*(1-6*X+X^2)*(1+6*X+X^2)*(1+34*X+X^2)*G B=
    9*X*(1+24*X+387*X^2+864*X^3+387*X^4+24*X^5+X^6) := by
  have f:=powerTwo system
  have g:=powerFour system
  norm_num [Result,D,first,second,y0,y1,y2,y3] at f g
  rw [outB]
  let P : R := 1-34*X^2+X^4
  let Q : R := 1-1154*X^2+X^4
  let L : R := -980*X^2-2*Q
  linear_combination (1-X)*P*g+(1-X)*L*f+(-14*L*X^4+98*P*X^4+P*Q)*geometric

theorem units :
    IsUnit ((1+14*X-X^2)*(1+2*X-X^2)*(1-2*X-X^2)*(1-14*X-X^2) : R) ∧
    IsUnit ((1-X)*(1-34*X+X^2)*(1-6*X+X^2)*(1+6*X+X^2)*(1+34*X+X^2) : R) := by
  simp [PowerSeries.isUnit_iff_constantCoeff]

#print axioms A285955
#print axioms A285985
#print axioms units

end TrianglePowers
end
