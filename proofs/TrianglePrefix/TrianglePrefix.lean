/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A254313, even lengths. The first skipped prefix is forced by
  the first crossing of a quadratic remainder.
-/
module
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace TrianglePrefix
open Nat

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n+n+1

lemma twice (n : ℕ) : 2*tri n=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri];nlinarith only [ih]

lemma growing : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tri]
  omega

/-- W is the exclusive upper power of ten for the full number. -/
def begins (W k : ℕ) := ∃ t r : ℕ, W≤10*tri t ∧ tri t<W ∧
  k*10^r≤tri t ∧ tri t<(k+1)*10^r

def firstMissing (W K : ℕ) := IsLeast {k | 0<k ∧ ¬begins W k} K

lemma crossing {k B : ℕ} (h : 0<k) (v : 2*k≤B) :
    ∃ t, k*B≤tri t ∧ tri t<(k+1)*B := by
  have z : ∃ t, k*B≤tri t := by
    refine ⟨B,?_⟩
    nlinarith only [twice B,Nat.mul_le_mul_right B v,Nat.zero_le B]
  let t := Nat.find z
  have a : k*B≤tri t := Nat.find_spec z
  have u : t≤B := Nat.find_min' z (by
    nlinarith only [twice B,Nat.mul_le_mul_right B v,Nat.zero_le B])
  have p : 0<t := by
    by_contra! r
    rw [show t=0 by omega,tri] at a
    exact (Nat.mul_pos h (by omega : 0<B)).not_ge a
  have b : tri (t-1)<k*B := lt_of_not_ge (Nat.find_min z (show t-1<t by omega))
  have e : tri t=tri (t-1)+t := by
    have q := tri.eq_2 (t-1)
    rw [show (t-1).succ=t by omega] at q
    omega
  exact ⟨t,a,by rw [add_mul,one_mul];omega⟩

lemma align {k a : ℕ} (h : 0<k) (u : k<10^a) :
    ∃ d : ℕ, (k+1)*10^d≤10^a ∧ 10^a≤10*k*10^d := by
  let j := Nat.log 10 k
  have e : 10^j≤k := Nat.pow_log_le_self 10 h.ne'
  have r : j<a := by
    by_contra! l
    have t := Nat.pow_le_pow_right (by omega : 0<10) l
    omega
  have t : k+1≤10^(j+1) := Nat.lt_pow_succ_log_self (by omega : 1<10) k
  have y : 10^a=10^(j+1)*10^(a-(j+1)) := by rw [← pow_add,Nat.add_sub_of_le r]
  refine ⟨a-(j+1),?_⟩
  constructor
  · exact (Nat.mul_le_mul_right _ t).trans_eq y.symm
  · rw [y,pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)

lemma early {R X k : ℕ} (a b : ℕ) (r : R=10^a) (x : X=10^b) (t : R≤10*X)
    (h : 0<k) (u : k<R) (w : 2*k≤X ∨ 10*k<R) : begins (R*X) k := by
  obtain ⟨d,e,l⟩ := align h (u.trans_eq r)
  rw [← r] at e l
  have v : 2*k≤10^d*X := by
    rcases w with z|z
    · exact z.trans (Nat.le_mul_of_pos_left _ (by positivity))
    · have m : 0<d := by
        by_contra! q
        rw [show d=0 by omega,pow_zero,mul_one] at l
        omega
      have p : 10≤10^d := Nat.le_self_pow m.ne' _
      exact (show 2*k≤10*X by omega).trans (Nat.mul_le_mul_right _ p)
  obtain ⟨i,f,g⟩ := crossing h v
  refine ⟨i,d+b,?_,?_,?_,?_⟩
  · calc R*X ≤ 10*k*10^d*X := Nat.mul_le_mul_right _ l
         _ = 10*(k*(10^d*X)) := by ring
         _ ≤ 10*tri i := Nat.mul_le_mul_left _ f
  · exact g.trans_le (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ e)
  · rwa [pow_add,← x]
  · rwa [pow_add,← x]

lemma block {R X k : ℕ} (b : ℕ) (x : X=10^b) (h : R≤10*k) (u : k<R) :
    begins (R*X) k ↔ ∃ i, k*X≤tri i ∧ tri i<(k+1)*X := by
  constructor
  · rintro ⟨i,d,l,v,w,t⟩
    have e : d=b := by
      by_contra z
      rcases lt_or_gt_of_ne z with a|a
      · have m : 10^d*10≤X := by rw [x,← pow_succ];exact Nat.pow_le_pow_right (by omega) a
        have p := Nat.mul_le_mul (show k+1≤R by omega) m
        nlinarith only [p,l,t]
      · have m : X*10≤10^d := by rw [x,← pow_succ];exact Nat.pow_le_pow_right (by omega) a
        have p := Nat.mul_le_mul_left k m
        have q := Nat.mul_le_mul_right X h
        nlinarith only [p,q,w,v]
    exact ⟨i,by rwa [x,← e],by rwa [x,← e]⟩
  · rintro ⟨i,a,c⟩
    refine ⟨i,b,?_,c.trans_le (Nat.mul_le_mul_right _ u),by rwa [← x],by rwa [← x]⟩
    nlinarith only [Nat.mul_le_mul_right X h,a]

lemma skip {k X i : ℕ} (a : tri i<k*X) (b : (k+1)*X≤tri (i+1)) :
    ¬∃ j, k*X≤tri j ∧ tri j<(k+1)*X := by
  rintro ⟨j,t,u⟩
  have h := growing.lt_iff_lt.mp (a.trans_le t)
  exact (growing.monotone (show i+1≤j by omega)).not_gt (u.trans_le b)

noncomputable def near (X : ℕ) : ℕ := ⌊Real.sqrt X+1/2⌋₊

lemma nearest {X : ℕ} (h : 10≤X) :
    let j := near X
    1≤j ∧ 2*j<X ∧ j*j<X+j ∧ X≤j*(j+1) := by
  let j := near X
  have t : (10:ℝ)≤X := by exact_mod_cast h
  have u : (j:ℝ)≤Real.sqrt X+1/2 := Nat.floor_le (by positivity)
  have v : Real.sqrt X+1/2<(j:ℝ)+1 := Nat.lt_floor_add_one _
  have e := Real.sq_sqrt (show 0≤(X:ℝ) by positivity)
  have q : 0≤Real.sqrt X := Real.sqrt_nonneg _
  have y : 1≤(j:ℝ) := by
    by_contra! p
    nlinarith
  have a : j*j<X+j := by
    have r : (j:ℝ)*j<X+j := by
      nlinarith [sq_le_sq₀ (by linarith : 0≤(j:ℝ)-1/2) q |>.mpr (by linarith)]
    exact_mod_cast r
  have b : 4*X<4*j*(j+1)+1 := by
    have r : 4*(X:ℝ)<4*j*(j+1)+1 := by
      nlinarith [sq_lt_sq₀ q (by positivity : 0<(j:ℝ)+1/2).le |>.mpr (by linarith)]
    exact_mod_cast r
  have p : 1≤j := by exact_mod_cast y
  have z : 2*j<X := by
    by_contra! l
    nlinarith [show 5≤j by omega]
  exact ⟨p,z,a,by change X≤j*(j+1);rw [mul_assoc 4] at b;omega⟩

theorem evenCore {X : ℕ} (m : ℕ) (x : X=10^m) (h : 10≤X) (p : 2∣X) :
    firstMissing (X*X) (X/2+near X) := by
  let j := near X
  obtain ⟨q,v,a,b⟩ := nearest h
  change j*j<X+j at a
  change firstMissing (X*X) (X/2+j)
  have eq : X/2*2=X := by omega
  have sq : 2*(X/2)*X=X*X := by rw [mul_comm 2,eq]
  have val (s : ℕ) :
      2*tri (X+s)=2*(X/2+s)*X+X+s*(s+1) := by
    nlinarith only [twice (X+s),sq]
  constructor
  · refine ⟨by omega,?_⟩
    rw [block m x (by omega) (by omega)]
    apply skip (i := X+j-1)
    · have r := twice (X+j-1)
      rw [Nat.sub_add_cancel (by omega)] at r
      have y : X+j-1+1=X+j := by omega
      nlinarith only [r,congrArg (fun t => t*(X+j)) y,sq,a,Nat.zero_le X]
    · rw [Nat.sub_add_cancel (by omega)]
      nlinarith only [val j,b]
  · rintro k ⟨u,w⟩
    by_contra! l
    apply w
    by_cases z : 2*k≤X
    · exact early m m x x (by omega) u (by omega) (.inl z)
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : X/2≤k)
    rw [block m x (by omega) (by omega)]
    refine ⟨X+s,?_,?_⟩
    · nlinarith only [val s,Nat.zero_le X,Nat.zero_le (s*(s+1))]
    · have r : s*(s+1)<X := by
        have t : s*(s+1)+j≤j*j := by
          nlinarith only [Nat.mul_le_mul (show s+1≤j by omega) (show s≤j-1 by omega),
            (show j-1+1=j by omega),congrArg (fun t => t*j) (show j-1+1=j by omega)]
        omega
      nlinarith only [val s,r]

theorem evenLength (m : ℕ) (h : 0<m) :
    firstMissing (10^(2*m)) (10^m/2+near (10^m)) := by
  rw [two_mul,pow_add]
  exact evenCore m rfl (Nat.le_self_pow h.ne' _) (dvd_pow (by omega) h.ne')

#print axioms block
#print axioms nearest
#print axioms evenLength

end TrianglePrefix
end
