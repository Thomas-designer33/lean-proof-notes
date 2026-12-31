/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Rémy Sigrist, OEIS A287076. A uniform cubic bound for the waiting time
  until a larger integer has the same digit sum in some common base.
-/
module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Filter Topology
namespace DigitTransfer

def S (b n : ℕ) := (b.digits n).sum
def Match (n k : ℕ) := n<k ∧ ∃ b : ℕ, 1<b ∧ S b n=S b k
def Near (n b : ℕ) := ∃ m : ℕ, n<m*b^2 ∧ m*b^2≤n+b
variable {b c n B : ℕ}

lemma splitDigit (hb : 1<b) (x y : ℕ) (hx : x<b) :
    S b (x+b*y)=x+S b y := by
  by_cases h : x≠0 ∨ y≠0
  · simp [S,Nat.digits_add b hb x y hx h]
  push Not at h
  simp [h.1,h.2]

/-- Move one unit from the last digit to its neighbor. -/
lemma transfer (hb : 1<b) (d : ¬b∣n) (f : ¬Near n b) : Match n (n+(b-1)) := by
  let x:=n%b
  let y:=n/b
  let r:=y%b
  let t:=y/b
  have u : x+b*y=n := Nat.mod_add_div n b
  have v : r+b*t=y := Nat.mod_add_div y b
  have xp : 0<x := Nat.pos_of_ne_zero fun e => d (Nat.dvd_of_mod_eq_zero e)
  have xx : x<b := Nat.mod_lt _ (by omega)
  have rr : r<b := Nat.mod_lt _ (by omega)
  have w : r+1<b := by
    by_contra! e
    have eq : n+b=(t+1)*b^2+x := by
      have q:=congrArg (b*·) (show r+1=b by omega)
      have j:=congrArg (b*·) v
      simp only [mul_add,mul_one] at q j
      nlinarith
    exact f ⟨t+1,by omega,by omega⟩
  refine ⟨by omega,b,hb,?_⟩
  have a : n+(b-1)=(x-1)+b*(y+1) := by rw [mul_add,mul_one];omega
  rw [a,←u,splitDigit hb _ _ xx,splitDigit hb _ _ (by omega),←v,
      show r+b*t+1=r+1+b*t by omega,splitDigit hb _ _ rr,splitDigit hb _ _ w]
  omega

lemma divideDifference {x y q : ℕ} (h : x∣y*q) : x∣(y-x)*q := by
  rw [Nat.sub_mul]
  exact Nat.dvd_sub h (dvd_mul_right x q)

/-- Three separate divisors in a short interval force the number to be large. -/
lemma noThree (hn : 0<n) (lim : 64*n<B^3) {x y z : ℕ}
    (l : B≤x) (u : x<y) (v : y<z) (r : z≤B+3)
    (hx : x∣n) (hy : y∣n) (hz : z∣n) : False := by
  obtain ⟨q,eq⟩:=hz
  rw [eq] at hy hx
  obtain ⟨t,et⟩:=divideDifference hy
  have h₁ : x∣z*(y*t) := by
    rw [←et,show z*((z-y)*q)=(z-y)*(z*q) by ring]
    exact dvd_mul_of_dvd_right hx _
  have h₂:=divideDifference h₁
  rw [show (z-x)*(y*t)=y*((z-x)*t) by ring] at h₂
  have qp : 0<q := by by_contra! e;rw [show q=0 by omega,mul_zero] at eq;omega
  have tp : 0<t := by
    have p:=Nat.mul_pos (show 0<z-y by omega) qp
    by_contra! e
    rw [show t=0 by omega,mul_zero] at et
    omega
  have h₃:=Nat.le_of_dvd (Nat.mul_pos (show 0<y-x by omega)
    (Nat.mul_pos (show 0<z-x by omega) tp)) (divideDifference h₂)
  have a : x*y*z≤(y-x)*(z-x)*(z-y)*n := by
    calc
      _ ≤ ((y-x)*((z-x)*t))*y*z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₃)
      _ = (y-x)*(z-x)*z*(y*t) := by ring
      _ = _ := by rw [←et,eq];ring
  have k : (y-x)*(z-x)*(z-y)≤3*3*3 := Nat.mul_le_mul
    (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have t₁ : B*B*B≤x*y*z := Nat.mul_le_mul (Nat.mul_le_mul l (by omega)) (by omega)
  have t₂:=Nat.mul_le_mul_right n k
  rw [show B^3=B*B*B by ring] at lim
  omega

/-- Multiples of two nearby but distinct base squares cannot both be just ahead. -/
lemma noTwo (big : 16≤B) (lim : 64*n<B^3) (l : B≤b) (u : b<c) (r : c≤B+3)
    (h : Near n b) (g : Near n c) : False := by
  obtain ⟨m,v,w⟩:=h
  obtain ⟨k,p,q⟩:=g
  have mp : 1≤m := by by_contra! e;rw [show m=0 by omega,zero_mul] at v;omega
  have km : k<m := by
    by_contra! t
    have a : b^2+c<c^2 := by nlinarith
    have j:=Nat.mul_le_mul_left m a.le
    have i:=Nat.mul_le_mul_right (c^2) t
    nlinarith
  have small : 16*k≤B := by
    by_contra! e
    have j := Nat.mul_le_mul_left k (Nat.pow_le_pow_left (show B≤c by omega) 2)
    have i := Nat.mul_le_mul_right (B^2) (show B+1≤16*k from e)
    have t : 64*c<3*B^3 := by
      have e₁ : 256≤B^2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left B e₁]
    nlinarith
  have a : c^2 ≤ b^2+8*B := by nlinarith
  have t := Nat.mul_le_mul_left k a
  have y := Nat.mul_le_mul_left B small
  have i:=Nat.mul_le_mul_right (b^2) (show k+1≤m from km)
  nlinarith

def avoid (x i : ℕ) := if i<x then i else i+1

lemma miss (x i : ℕ) : i≤avoid x i ∧ avoid x i≤ i+1 ∧ avoid x i≠x := by
  unfold avoid;split <;> omega

lemma ordered (x i : ℕ) : avoid x i<avoid x (i+1) := by
  unfold avoid;split <;> split <;> omega

theorem witness (hn : 0<n) (big : 16≤B) (lim : 64*n<B^3) :
    ∃ b, B≤b ∧ b≤B+3 ∧ Match n (n+(b-1)) := by
  by_contra! fail
  have bad (x : ℕ) (l : B≤x) (r : x≤B+3) (d : ¬x∣n) : Near n x :=
    of_not_not fun f => fail x l r (transfer (by omega) d f)
  have ex : ∃ x, B≤x ∧ x≤B+3 ∧ ¬x∣n := by
    by_contra! h
    exact noThree hn lim (le_refl B) (show B<B+1 by omega)
      (show B+1<B+2 by omega) (by omega) (h _ (by omega) (by omega))
      (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
  obtain ⟨x,l,r,d⟩:=ex
  have v:=bad x l r d
  have other (i : ℕ) (u : B≤ i) (w : i≤B+2) : avoid x i∣n := by
    obtain ⟨e,f,t⟩:=miss x i
    by_contra h
    have j:=bad (avoid x i) (by omega) (by omega) h
    rcases lt_or_gt_of_ne t with z|z
    · exact noTwo big lim (by omega) z r j v
    · exact noTwo big lim l z (by omega) v j
  exact noThree hn lim (miss x B).1 (ordered x B) (ordered x (B+1)) (miss x (B+2)).2.1
    (other _ (by omega) (by omega)) (other _ (by omega) (by omega)) (other _ (by omega) (by omega))

#print axioms transfer
#print axioms noThree
#print axioms noTwo
#print axioms witness
theorem existsHit (hn : 0<n) : ∃ k, Match n k := by
  obtain ⟨b,_,_,u⟩:=witness hn (show 16≤64*n+16 by omega)
    (by nlinarith [Nat.le_self_pow (by omega : 3≠0) (64*n+16)])
  exact ⟨_,u⟩

open scoped Classical in
def a (n : ℕ) := if h : 0<n then Nat.find (existsHit h) else 0

theorem least (hn : 0<n) : Match n (a n) ∧ ∀ k, Match n k → a n≤k := by
  classical
  rw [a,dite_eq_left hn]
  exact ⟨Nat.find_spec _,fun _ v => Nat.find_min' _ v⟩

theorem upper (hn : 0<n) (big : 16≤B) (lim : 64*n<B^3) : a n≤n+B+2 := by
  obtain ⟨b,_,v,w⟩:=witness hn big lim
  have := (least hn).2 _ w
  omega

theorem cubic (hn : 0<n) : a n-n≤18 ∨ (a n-n-3)^3≤64*n := by
  by_contra! h
  have:=upper hn (show 16≤a n-n-3 by omega) h.2
  omega

theorem A287076 : Tendsto (fun n : ℕ => (a n:ℝ)/n) atTop (𝓝 1) := by
  have sr : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro t
    filter_upwards [eventually_ge_atTop (t*t)] with n hn
    exact Nat.le_sqrt.mpr hn
  have z : Tendsto (fun n : ℕ => (1:ℝ)+2/n.sqrt) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp sr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have p : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [le_div_iff₀ p,one_mul]
    exact_mod_cast (least hn).1.1.le
  · filter_upwards [eventually_ge_atTop 1,sr.eventually (eventually_ge_atTop 64)] with n hn hs
    change 64≤n.sqrt at hs
    have t : 64*n<(n.sqrt+1)^3 := by
      have v : n<(n.sqrt+1)^2 := Nat.lt_succ_sqrt' n
      nlinarith [Nat.mul_le_mul_right ((n.sqrt+1)^2) hs]
    have v:=upper hn (show 16≤n.sqrt+1 by omega) t
    have j : (a n-n)*n.sqrt≤2*n := by
      have i : a n-n≤2*n.sqrt := by omega
      nlinarith [Nat.mul_le_mul_right n.sqrt i,Nat.sqrt_le n]
    have p : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have q : 0<(n.sqrt:ℝ) := by exact_mod_cast (show 0<n.sqrt by omega)
    conv_lhs => rw [show a n=n+(a n-n) by have:=(least hn).1.1;omega,Nat.cast_add,
      add_div,div_self p.ne']
    rw [add_le_add_iff_left,div_le_div_iff₀ p q]
    exact_mod_cast j

#print axioms least
#print axioms cubic
#print axioms A287076

end DigitTransfer
end
