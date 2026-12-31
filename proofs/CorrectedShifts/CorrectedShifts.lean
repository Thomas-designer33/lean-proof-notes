/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Kimberling and Moses, Complementary Equations with Advanced Subscripts,
  Journal of Integer Sequences 24 (2021), Article 21.3.3, Conjecture 6.
  We retain the initial values and the recurrence for a, give the correct
  two shifts, and test the printed versions for the entire parameter family.
-/
module
public import TwoSubscripts

@[expose] public section
open TwoSubscripts
namespace CorrectedShifts
variable {a b : ℕ → ℕ} {h k d : ℕ}

structure System (a b : ℕ → ℕ) (h k d : ℕ) : Prop extends Law a b h (k*h) d where
  base : 2 ≤ h
  mult : 2 ≤ k

variable (g : System a b h k d)
include g

lemma scale : d=h*(k+1) := by rw [g.total];ring

lemma six : 6≤d := by
  rw [scale g]
  nlinarith [g.base,g.mult]

lemma free (q r : ℕ) (hr : 0<r) (lt : r<k+1) :
    b (d*q+h*r)=(d+1)*q+h*r+2 := by
  have u : 2≤h*r := by nlinarith [g.base]
  have v : h*r<d := by rw [scale g];exact Nat.mul_lt_mul_of_pos_left lt (by have := g.base;omega)
  have f:=fit g.toLaw q
  rw [row g.toLaw f v,ite_eq_left (by unfold Fits at f;omega)]
  ring

theorem formula (q r : ℕ) (hr : r<k+1) :
    a ((k+1)*q+r)=(d+1)*((k+1)*q+r)+2 + (if r=0 then 0 else 1) := by
  rw [g.rule]
  by_cases z : r=0
  · rw [z,add_zero,ite_eq_left rfl,add_zero,←mul_assoc,←scale g,
      show k*h*((k+1)*q)=d*(k*q) by rw [scale g];ring,
      border g.toLaw,border g.toLaw]
    ring
  obtain _|r := r
  · contradiction
  have vr : k-r+r=k := Nat.sub_add_cancel (by omega)
  have x : h*((k+1)*q+(r+1))=d*q+h*(r+1) := by rw [scale g];ring
  have y : k*h*((k+1)*q+(r+1))=d*(k*q+r)+h*(k-r) := by
    rw [scale g]
    have e:= congrArg (h*·) vr
    simp only [mul_add] at e
    nlinarith
  rw [x,y,free g _ _ (by omega) hr,free g _ _ (by omega) (by omega),ite_eq_right (by omega)]
  have e:=congrArg (h*·) vr
  rw [mul_add] at e
  rw [scale g]
  nlinarith

lemma initial (r : ℕ) (hr : r<k+1) :
    a r=(d+1)*r+2+(if r=0 then 0 else 1) := by
  simpa using formula g 0 r hr

theorem shiftA (n : ℕ) : a (n+(k+1))=a n+(d+1)*(k+1) := by
  let q := n/(k+1)
  let r := n%(k+1)
  have e : n=(k+1)*q+r := (Nat.div_add_mod _ _).symm
  have v : r<k+1 := Nat.mod_lt _ (by omega)
  rw [e,show (k+1)*q+r+(k+1)=(k+1)*(q+1)+r by ring,formula g _ _ v,formula g _ _ v]
  ring

theorem shiftB (n : ℕ) : b (n+d*(k+1))=b n+(d+1)*(k+1) := by
  let q := n/d
  let r := n%d
  have e : n=d*q+r := (Nat.div_add_mod _ _).symm
  have v : r<d := Nat.mod_lt _ (by have := six g;omega)
  rw [e,show d*q+r+d*(k+1)=d*(q+(k+1))+r by ring,
      row g.toLaw (fit g.toLaw _) v,row g.toLaw (fit g.toLaw _) v,shiftA g,
      mul_add d q,add_mul d 1,one_mul]
  split <;> split <;> omega

theorem recurrences (n : ℕ) :
    a (n+1+(k+1))+a n=a (n+(k+1))+a (n+1) ∧
    b (n+1+d*(k+1))+b n=b (n+d*(k+1))+b (n+1) := by
  rw [shiftA g,shiftA g,shiftB g,shiftB g]
  omega

theorem membership (x : ℕ) :
    (∃ n, a n=x) ↔ ∃ r<k+1, ∃ q : ℕ, x=a r+((d+1)*(k+1))*q := by
  constructor
  · rintro ⟨n,rfl⟩
    have v : n%(k+1)<k+1:= Nat.mod_lt _ (by omega)
    refine ⟨_,v,n/(k+1),?_⟩
    have t:=formula g (n/(k+1)) _ v
    rw [initial g _ v]
    rw [Nat.div_add_mod] at t
    rw [t]
    have e := congrArg ((d+1)*·) (Nat.div_add_mod n (k+1))
    nlinarith
  · rintro ⟨r,hr,q,rfl⟩
    exact ⟨(k+1)*q+r,by rw [formula g q r hr,initial g r hr];ring⟩

/-- For h>2, even the residue class of 2 alone cannot be correct. -/
theorem badModulus (hh : 2<h) :
    let M := (k+1)*(2*k+h+1)
    ¬ ((∃ i, a i=M+2) ∧ (∃ j, a j=2*M+2)) := by
  intro M
  have p : 0<M := by unfold M;positivity
  have m : M<(d+1)*(k+1) := by
    rw [mul_comm (d+1),scale g]
    apply Nat.mul_lt_mul_of_pos_left _ (by omega)
    nlinarith [g.mult]
  rintro ⟨⟨i,e⟩,⟨j,f⟩⟩
  have ii : 0<i := by
    by_contra! z
    rw [show i=0 by omega,zeroA g.toLaw] at e
    omega
  have l : i < k+1 := by
    apply g.left.lt_iff_lt.mp
    have r:=shiftA g 0
    rw [zero_add,zeroA g.toLaw] at r
    omega
  rw [initial g i l,ite_eq_right (by omega)] at e
  have x := fit g.toLaw (2*i)
  have y := fit g.toLaw (2*i+1)
  unfold Fits at x y
  have u : 2*i<j := g.left.lt_iff_lt.mp (by nlinarith)
  have t := g.left.monotone (show 2*i+1 ≤ j from u)
  nlinarith [six g]

/-- The printed lag is five too short. At n=correct lag+1,
the proposed difference would equal the gap from b5 to b6. -/
theorem badLag :
    let m := (k+2)*h*k+h-5
    m+5=d*(k+1) ∧ b (6+m)+b 5 ≠ b (5+m)+b 6 := by
  intro m
  have dd := six g
  have e : m+5=d*(k+1) := by
    have f : (k+2)*h*k+h=d*(k+1) := by rw [scale g];ring
    have u : 5≤d*(k+1) := by nlinarith
    unfold m
    omega
  refine ⟨e,?_⟩
  have y : b 6=8 := by
    by_cases z : 6=d
    · have t:=border g.toLaw 1
      rw [mul_one,←z] at t
      exact t
    · exact baseRow g.toLaw 6 (by omega) (by omega)
  rw [show 6+m=1+d*(k+1) by omega,show 5+m=0+d*(k+1) by omega,
      shiftB g,shiftB g,g.start,baseRow g.toLaw 1 (by omega) (by omega),
      baseRow g.toLaw 5 (by omega) (by omega),y]
  omega

#print axioms formula
#print axioms shiftA
#print axioms shiftB
#print axioms recurrences
#print axioms membership
#print axioms badModulus
#print axioms badLag
omit g
def A (d k n : ℕ) := (d+1)*n+2+if n%(k+1)=0 then 0 else 1
def skip (d k q r : ℕ) := if (A d k q) ≤ (d+1)*q+r+1 then 1 else 0
def B (d k n : ℕ) := (d+1)*(n/d)+n%d+1+skip d k (n/d) (n%d)

lemma digit {r : ℕ} (hr : r<d) (q k : ℕ) :
    B d k (d*q+r)=(d+1)*q+r+1+skip d k q r := by
  rw [B,Nat.mul_add_div (by omega),Nat.mul_add_mod,Nat.mod_eq_of_lt hr,
    Nat.div_eq_of_lt hr,add_zero]

lemma Aest (d k q : ℕ) : (d+1)*q+2≤A d k q ∧ A d k q≤(d+1)*q+3 := by
  unfold A;split <;> omega

lemma formulaA (d k q r : ℕ) (h : r<k+1) :
    A d k ((k+1)*q+r)=(d+1)*((k+1)*q+r)+2+(if r=0 then 0 else 1) := by
  rw [A,Nat.mul_add_mod,Nat.mod_eq_of_lt h]

lemma lists (dd : 3≤d) (k : ℕ) : Pair (A d k) (B d k) := by
  have m : StrictMono (A d k) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have e := Aest d k i
    have f := Aest d k (i+1)
    rw [mul_add (d+1) i 1,mul_one] at f
    omega
  constructor
  · exact m
  · apply strictMono_nat_of_lt_succ
    intro i
    let q:=i/d
    let r:=i%d
    have v : r<d := Nat.mod_lt i (by omega)
    have w : i=d*q+r := (Nat.div_add_mod i d).symm
    rw [w,digit v]
    by_cases t : r+1<d
    · rw [add_assoc (d*q) r 1,digit t]
      unfold skip
      split <;> split <;> omega
    · rw [show d*q+r+1=d*(q+1)+0 by rw [mul_add,mul_one];omega,
          digit (by omega : 0<d),mul_add (d+1) q,mul_one]
      unfold skip
      split <;> split <;> omega
  · intro i;have := Aest d k i;omega
  · simp [B,skip,A]
  · intro i j
    let q:=j/d
    let r:=j%d
    have v : r<d := Nat.mod_lt j (by omega)
    have w : j=d*q+r := (Nat.div_add_mod j d).symm
    rw [w,digit v]
    have e:=Aest d k i
    have f:=Aest d k q
    rcases lt_trichotomy i q with t|t|t
    · have z:= Nat.mul_le_mul_left (d+1) (show i+1≤q from t)
      rw [mul_add,mul_one] at z
      omega
    · rw [t];unfold skip;split <;> omega
    · have z:= Nat.mul_le_mul_left (d+1) (show q+1 ≤ i from t)
      rw [mul_add,mul_one] at z
      unfold skip;split <;> omega
  · intro x hx
    let q:=(x-1)/(d+1)
    let r:=(x-1)%(d+1)
    have v : r<d+1 := Nat.mod_lt _ (by omega)
    have w : x=(d+1)*q+r+1 := by
      have u : (d+1)*q+r=x-1 := Nat.div_add_mod _ _
      omega
    have f := Aest d k q
    rcases lt_trichotomy x (A d k q) with t|t|t
    · right
      refine ⟨d*q+r,?_⟩
      rw [digit (show r<d by omega),skip,ite_eq_right (by omega)]
      omega
    · exact Or.inl ⟨q,t.symm⟩
    · right
      refine ⟨d*q+(r-1),?_⟩
      rw [digit (show r-1<d by omega),skip,ite_eq_left (by omega)]
      omega

theorem solution (hh : 2≤h) (kk : 2≤k) (e : d=h*(k+1)) :
    System (A d k) (B d k) h k d := by
  have dd : 6≤d := by nlinarith
  have small (q : ℕ) : B d k (d*q)=(d+1)*q+1 := by
    have f:=Aest d k q
    have t:=digit (show 0<d by omega) q k
    rw [add_zero,add_zero,skip,ite_eq_right (by omega),add_zero] at t
    exact t
  have big (q r : ℕ) (hr : 0<r) (lt : r<k+1) :
      B d k (d*q+h*r)=(d+1)*q+h*r+2 := by
    have f:=Aest d k q
    have l : 2≤h*r := by nlinarith
    have u : h*r<d := by rw [e];exact Nat.mul_lt_mul_of_pos_left lt (by omega)
    rw [digit u,skip,ite_eq_left (by omega)]
  refine ⟨⟨lists (by omega) k,by omega,by nlinarith,by nlinarith,?_⟩,hh,kk⟩
  intro n
  suffices ∀ q r, r<k+1 → A d k ((k+1)*q+r)=
      B d k (h*((k+1)*q+r))+B d k (k*h*((k+1)*q+r)) from by
    simpa only [Nat.div_add_mod] using this (n/(k+1)) _ (Nat.mod_lt n (by omega))
  intro q r hr
  rw [formulaA _ _ _ _ hr]
  obtain _|r := r
  · rw [add_zero,ite_eq_left rfl,add_zero,←mul_assoc h (k+1) q,←e,
      show k*h*((k+1)*q)=d*(k*q) by rw [e];ring,small,small]
    ring
  have vr : k-r+r=k := Nat.sub_add_cancel (by omega)
  have v:=congrArg (h*·) vr
  rw [mul_add] at v
  have x : h*((k+1)*q+(r+1))=d*q+h*(r+1) := by rw [e];ring
  have y : k*h*((k+1)*q+(r+1))=d*(k*q+r)+h*(k-r) := by rw [e];nlinarith
  rw [x,y,big _ _ (by omega) hr,big _ _ (by omega) (by omega),
    ite_eq_right (by omega)]
  nlinarith

include g in
theorem uniqueness : a=A d k ∧ b=B d k := by
  have e : a=A d k := by
    funext n
    have t := formula g (n/(k+1)) (n%(k+1)) (Nat.mod_lt n (by omega))
    rw [Nat.div_add_mod] at t
    exact t
  refine ⟨e,?_⟩
  funext m
  have r : m%d<d := Nat.mod_lt _ (by have := six g;omega)
  have t := row g.toLaw (fit g.toLaw (m/d)) r
  rw [Nat.div_add_mod,e] at t
  simp only [B,skip,add_mul,one_mul,t]

#print axioms solution
#print axioms uniqueness

end CorrectedShifts
end
