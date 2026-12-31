/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Three ordinary generating functions of Colin Barker, 1 May 2017.
  The base sequence is defined by the condition 27*T(b)+1 = y^2.
  Descent by a smaller linear transformation avoids a search for initial seeds.
-/
module
public import TrianglePowers
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section
noncomputable section
open PowerSeries
open TrianglePowers (tri twice G geom geometric Gsub Gscale Gadd R D Trace Result
  powerOne powerTwo powerThree powerFour first second)
namespace ScaledTriangle

/-- The change of variables v=6b+3 gives 3v^2=8q^2+19.
One small inverse step need not preserve divisibility of v by three. -/
def Sol (v q : ℕ) := 3*v^2=8*q^2+19

lemma endpoint (v q : ℕ) (e : Sol v q) (stop : 5*q≤3*v) :
    (v=3 ∧ q=1) ∨ (v=7 ∧ q=4) := by
  unfold Sol at e
  let r:=3*v-5*q
  have u : r+5*q=3*v := Nat.sub_add_cancel stop
  have t : (q+r)^2+8*q*r=57 := by
    have i:=congrArg (· ^ 2) u
    nlinarith only [i,e]
  have p : 0<q := by
    by_contra! z;rw [show q=0 by omega] at t
    norm_num at t
    by_cases j : r≤7 <;> nlinarith
  have w : 0<r := by
    by_contra! z;rw [show r=0 by omega] at t
    norm_num at t
    by_cases j : q≤7 <;> nlinarith
  have a : q*r≤4 := by
    have h : 2*q*r≤q^2+r^2 := by nlinarith [sq_nonneg ((q:ℤ)-r)]
    nlinarith
  have b : q+r=5 := by
    have j : q+r≤q*r+1 := by nlinarith
    have i : 5≤q+r := by by_contra! z;nlinarith
    omega
  have c : q*r=4 := by rw [b] at t;nlinarith only [t]
  by_cases d : q=1
  · left;omega
  have d' : q=4 := by
    by_contra! z
    have : 2≤q ∧ q≤3 := by omega
    nlinarith
  right;omega

lemma backward (v q : ℕ) (e : Sol v q) :
    (v=3 ∧ q=1) ∨ (v=7 ∧ q=4) ∨
    ∃ w r, Sol w r ∧ v=5*w+8*r ∧ q=3*w+5*r ∧ r<q := by
  by_cases t : 5*q≤3*v
  · exact (endpoint v q e t).imp_right Or.inl
  right;right
  unfold Sol at e
  have a : 8*q<5*v := by nlinarith
  have b : 4*q<3*v := by nlinarith
  let w:=5*v-8*q
  let r:=5*q-3*v
  have u : v=5*w+8*r := by unfold w r;omega
  have z : q=3*w+5*r := by unfold w r;omega
  refine ⟨w,r,?_,u,z,by unfold r;omega⟩
  rw [u,z] at e
  unfold Sol
  nlinarith only [e]

lemma odd (v q : ℕ) (e : Sol v q) : v%2=1 := by
  by_contra! h
  have a : v=2*(v/2) := by omega
  unfold Sol at e
  rw [a,show 3*(2*(v/2))^2=12*(v/2)^2 by ring] at e
  omega

def pair : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | 1 => (110,406)
  | n+2 => (485*(pair n).1+132*(pair n).2+242,1782*(pair n).1+485*(pair n).2+891)
def b (n : ℕ) := (pair n).1
def y (n : ℕ) := (pair n).2
lemma stepB (n : ℕ) : b (n+2)=485*b n+132*y n+242 := by simp only [b,y,pair]
lemma stepY (n : ℕ) : y (n+2)=1782*b n+485*y n+891 := by simp only [b,y,pair]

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

theorem pell (n : ℕ) : Sol (6*b n+3) (y n) := by
  unfold Sol
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain _|_|n:=n
    · norm_num [b,y,pair]
    · norm_num [b,y,pair]
    change 3*(6*b (n+2)+3)^2=8*y (n+2)^2+19
    rw [stepB,stepY]
    nlinarith only [ih n (by omega)]

theorem descent (t q : ℕ) (eq : Sol (6*t+3) q) : ∃ i, b i=t ∧ y i=q := by
  induction q using Nat.strong_induction_on generalizing t with
  | ind q ih =>
    rcases backward _ _ eq with a|a|⟨v,z,u,f,g,l⟩
    · exact ⟨0,by norm_num [b,pair];omega,by norm_num [y,pair];omega⟩
    · omega
    rcases backward _ _ u with a|a|⟨w,r,h,j,k,m⟩
    · omega
    · omega
    rcases backward _ _ h with a|a|⟨d,s,ed,ew,er,o⟩
    · omega
    · exact ⟨1,by norm_num [b,pair];omega,by norm_num [y,pair];omega⟩
    have := odd _ _ ed
    have e : d=6*(d/6)+3 := by omega
    obtain ⟨i,hi,si⟩:=ih s (by omega) (d/6) (by rw [←e];exact ed)
    exact ⟨i+2,by rw [stepB];omega,by rw [stepY];omega⟩

theorem square (n : ℕ) : 27*tri (b n)+1=y n^2 := by
  have t:=pell n
  unfold Sol at t
  nlinarith only [twice (b n),t]

theorem complete (t : ℕ) : (∃ i, b i=t) ↔ ∃ q : ℕ, 27*tri t+1=q^2 := by
  constructor
  · rintro ⟨i,rfl⟩;exact ⟨_,square i⟩
  · rintro ⟨q,e⟩
    obtain ⟨i,u,_⟩:=descent t q (by unfold Sol;nlinarith only [e,twice t])
    exact ⟨_,u⟩

def root (n : ℕ) : ℤ := y n
theorem system : Trace root 970 558657 := by
  constructor
  · intro n
    change root (n+2+2)+_ = _
    simp only [root,stepY (n+2),stepY n,stepB n]
    push_cast
    ring
  · intro n
    have e:=pell n
    unfold Sol at e
    have t:=(show 3*(6*(b n:ℤ)+3)^2=8*(y n:ℤ)^2+19 by exact_mod_cast e)
    simp only [root,stepY n]
    push_cast
    nlinarith only [t]

#print axioms endpoint
#print axioms complete
#print axioms increasing
#print axioms system
def A (n : ℕ) : ℤ := 3*tri (b n)
def B (n : ℕ) : ℤ := (tri (b n):ℤ)*root n
def H (n : ℕ) : ℤ := (tri (b n):ℤ)^2

lemma sq (n : ℕ) : 27*(tri (b n):ℤ)+1=root n^2 := by
  unfold root;exact_mod_cast square n

lemma outA : 9*G A=G (fun n=>root n^2)-geom := by
  have c:=(Gscale 9 A).symm
  norm_num at c
  rw [c,geom,←Gsub]
  apply congrArg G
  funext n
  unfold A
  linear_combination sq n

lemma outB : 27*G B=G (fun n=>root n^3)-G root := by
  have c:=(Gscale 27 B).symm
  norm_num at c
  rw [c,←Gsub]
  apply congrArg G
  funext n
  unfold B
  linear_combination root n*sq n

lemma outH : 729*G H=G (fun n=>root n^4)-2*G (fun n=>root n^2)+geom := by
  have c:=(Gscale 729 H).symm
  norm_num at c
  have w : 2*G (fun n=>root n^2)=G (fun n=>2*root n^2) := by
    simpa using (Gscale 2 (fun n=>root n^2)).symm
  rw [c,w,←Gsub,geom,←Gadd]
  apply congrArg G
  funext n
  unfold H
  linear_combination (27*(tri (b n):ℤ)+root n^2-1)*sq n

lemma y0 : root 0=1 := by norm_num [root,y,pair]
lemma y1 : root 1=406 := by norm_num [root,y,pair]
lemma y2 : root 2=1376 := by norm_num [root,y,pair]
lemma y3 : root 3=393821 := by norm_num [root,y,pair]

theorem A286035 :
    (1-X)*(1-970*X+X^2)*(1+970*X+X^2)*G A=495*X*(37+388*X+37*X^2) := by
  have f:=powerTwo system
  norm_num [Result,D,first,second,y0,y1,y2,y3] at f
  apply mul_left_cancel₀ (by intro he;have t:=congrArg constantCoeff he;rw [map_ofNat,map_zero] at t;norm_num at t : (9:R)≠0)
  rw [mul_left_comm (9:R),outA]
  linear_combination (1-X)*f+(1117314*X^4-(1-940898*X^2+X^4))*geometric

theorem A286036 :
    (1-912670090*X^2+X^4)*(1-970*X^2+X^4)*G B=
    330*X*(1+X)*(7511+284889*X+108094375*X^2+284889*X^3+7511*X^4) := by
  have f:=powerOne system
  have g:=powerThree system
  norm_num [Result,D,first,second,y0,y1,y2,y3] at f g
  apply mul_left_cancel₀ (by intro he;have t:=congrArg constantCoeff he;rw [map_ofNat,map_zero] at t;norm_num at t : (27:R)≠0)
  rw [mul_left_comm (27:R),outB]
  linear_combination (1-970*X^2+X^4)*g+(1625691870*X^2-(1-912670090*X^2+X^4))*f

theorem A286037 :
    (1-X)*(1-940898*X+X^2)*(1-970*X+X^2)*(1+970*X+X^2)*(1+940898*X+X^2)*G H=
    27225*X*(1369+179256*X+30879367019*X^2+168661970400*X^3+
      30879367019*X^4+179256*X^5+1369*X^6) := by
  have f:=powerTwo system
  have g:=powerFour system
  norm_num [Result,D,first,second,y0,y1,y2,y3] at f g
  apply mul_left_cancel₀ (by intro he;have t:=congrArg constantCoeff he;rw [map_ofNat,map_zero] at t;norm_num at t : (729:R)≠0)
  rw [mul_left_comm (729:R),outH]
  let P : R := 1-940898*X^2+X^4
  let Q : R := 1-885289046402*X^2+X^4
  let L : R := 2102559250572*X^2-2*Q
  linear_combination (1-X)*P*g+(1-X)*L*f+
    (1117314*L*X^4+624195287298*P*X^4+P*Q)*geometric

theorem units :
    IsUnit ((1-X)*(1-970*X+X^2)*(1+970*X+X^2) : R) ∧
    IsUnit ((1-912670090*X^2+X^4)*(1-970*X^2+X^4) : R) ∧
    IsUnit ((1-X)*(1-940898*X+X^2)*(1-970*X+X^2)*(1+970*X+X^2)*(1+940898*X+X^2) : R) := by
  simp [PowerSeries.isUnit_iff_constantCoeff]

#print axioms A286035
#print axioms A286036
#print axioms A286037
#print axioms units

end ScaledTriangle
end
