/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A395125, residues proposed by M. F. Hasler, April 13, 2026.
  We derive integrality and a complete parity criterion from a cubic
  equation for the scaled binomial coefficients. All series are formal.
-/
module
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open PowerSeries Finset
namespace CubicDigits
abbrev Q := PowerSeries ℚ
abbrev I := PowerSeries ℤ

/-- (1/3)_n / n! -/
def r : ℕ → ℚ
  | 0 => 1
  | n+1 => r n * (n+1/3) / (n+1)

def P : Q := mk fun n => 9^n * r n

lemma pzero : constantCoeff P = 1 := by simp [P,r]

lemma slope : (1-9*X)*derivative P = 3*P := by
  rw [sub_mul,one_mul,mul_assoc]
  ext n
  have e : coeff n (X*derivative P) = n*coeff n P := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_succ_X_mul,coeff_derivative];push_cast;ring
  rw [map_sub,show (9:Q)=((9:ℕ):Q) by norm_num,coeff_natCast_mul,e,
    show (3:Q)=((3:ℕ):Q) by norm_num,coeff_natCast_mul,coeff_derivative,P,coeff_mk,coeff_mk,r]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem cubic : (1-9*X)*P^3 = 1 := by
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz,derivative_pow,map_sub,derivative_one,Derivation.leibniz,
        derivative_X,show derivative (9:Q)=0 by rw [show (9:Q)=C (9:ℚ) by rw [map_ofNat],derivative_C]]
    simp only [smul_eq_mul]
    norm_num
    linear_combination 3*P^2*slope
  · simp [pzero]

def U : Q := mk fun n => coeff (n+1) P / 3
def G : Q := mk fun n => 9^n

lemma ge : (1-9*X)*G=1 := by
  rw [sub_mul,one_mul,mul_assoc]
  ext n
  rw [map_sub,show (9:Q)=((9:ℕ):Q) by norm_num,coeff_natCast_mul]
  cases n with
  | zero => simp [G]
  | succ n => rw [coeff_succ_X_mul,G,coeff_mk,coeff_mk,coeff_one,pow_succ];norm_num;ring

lemma link : P = 1+3*X*U := by
  ext n
  cases n with
  | zero => simp [pzero]
  | succ n =>
    rw [map_add,mul_assoc,show (3:Q)=((3:ℕ):Q) by norm_num,coeff_natCast_mul,
      coeff_succ_X_mul,U,coeff_mk,coeff_one]
    norm_num
    ring

theorem equation : U = G - 3*X*U^2 - 3*X^2*U^3 := by
  have h : P^3=G := mul_left_cancel₀
    (show (1-9*X:Q)≠0 by
      intro e
      have t := congrArg constantCoeff e
      simp at t) (cubic.trans ge.symm)
  have e : 9*X*(U-(G - 3*X*U^2 - 3*X^2*U^3))=0 := by
    rw [link] at h
    linear_combination h + ge
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (by intro he;have t := congrArg constantCoeff he;rw [map_ofNat,map_zero] at t;norm_num at t) X_ne_zero))

def good (n : ℕ) (x : ℚ) := ∃ z : ℤ, x=3^((n+1)/2)*(z:ℚ)

lemma goodSub {n : ℕ} {x y : ℚ} (a : good n x) (b : good n y) : good n (x-y) := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  exact ⟨u-v,by push_cast;ring⟩

lemma power {n k : ℕ} (h : (n+1)/2 ≤ k) (z : ℤ) : good n (3^k*(z:ℚ)) := by
  refine ⟨3^(k-(n+1)/2)*z,?_⟩
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← mul_assoc,← pow_add,Nat.add_sub_of_le h]

lemma conv {f g : Q} {n : ℕ} (a : ∀ j≤n, good j (coeff j f))
    (b : ∀ j≤n, good j (coeff j g)) : good n (coeff n (f*g)) := by
  rw [coeff_mul]
  have h : ∀ p ∈ antidiagonal n, ∃ z : ℤ,
      coeff p.1 f * coeff p.2 g = 3^((n+1)/2)*(z:ℚ) := by
    intro p hp
    have e := Finset.mem_antidiagonal.mp hp
    obtain ⟨u,hu⟩ := a p.1 (by omega)
    obtain ⟨v,hv⟩ := b p.2 (by omega)
    rw [hu,hv,mul_mul_mul_comm,← pow_add,← Int.cast_mul]
    exact power (by omega) _
  choose! z hz using h
  refine ⟨∑ p ∈ antidiagonal n, z p,?_⟩
  rw [Int.cast_sum,mul_sum]
  exact sum_congr rfl hz

lemma lift {f : Q} {k n : ℕ} (hk : k≤2) (h : ∀ j<n, good j (coeff j f))
    (hpos : 0<k) : good n (coeff n (3*X^k*f)) := by
  rw [mul_assoc,show (3:Q)=((3:ℕ):Q) by norm_num,coeff_natCast_mul,coeff_X_pow_mul']
  split
  · obtain ⟨z,hz⟩ := h (n-k) (by omega)
    rw [hz,← mul_assoc,Nat.cast_ofNat,← pow_succ']
    exact power (by omega) _
  exact ⟨0,by simp⟩

theorem scaled (n : ℕ) : good n (coeff n U) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have s : ∀ j<n, good j (coeff j (U^2)) := by
      intro j hj
      rw [sq]
      exact conv (fun k _ => ih k (by omega)) (fun k _ => ih k (by omega))
    have t : ∀ j<n, good j (coeff j (U^3)) := by
      intro j hj
      rw [pow_succ]
      exact conv (fun k _ => s k (by omega)) (fun k _ => ih k (by omega))
    rw [equation,map_sub,map_sub,show 3*X*U^2=3*X^1*U^2 by rw [pow_one]]
    refine goodSub (goodSub ?_ (lift (by omega) s (by omega))) (lift (by omega) t (by omega))
    rw [G,coeff_mk,show (9:ℚ)=3^2 by norm_num,← pow_mul]
    simpa using power (n:=n) (k:=2*n) (by omega) 1
def z (n : ℕ) := (scaled n).choose
def p : ℕ → ℤ
  | 0 => 1
  | n+1 => 3^(1+(n+1)/2)*z n
def b : ℕ → ℤ
  | 0 => 1
  | n+1 => 3^(2*((n+1)/2)+1-n)*z n^2

lemma p_spec (n : ℕ) : (p n:ℚ) = coeff n P := by
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,pzero,p];norm_num
  | succ n =>
    have h : coeff n U = 3^((n+1)/2)*(z n:ℚ) := (scaled n).choose_spec
    rw [U,coeff_mk] at h
    rw [p,pow_add,pow_one]
    push_cast
    linear_combination -3*h

lemma linkB (n : ℕ) : 3^n*b n = p n^2 := by
  cases n with
  | zero => simp [b,p]
  | succ n =>
    rw [b,p,← mul_assoc,← pow_add,mul_pow,← pow_mul]
    rw [show n+1+(2*((n+1)/2)+1-n)=(1+(n+1)/2)*2 by omega]

theorem b_spec (n : ℕ) : (b n:ℚ) = 27^n*(r n)^2 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (linkB n)
  push_cast at h
  rw [p_spec,P,coeff_mk,mul_pow,← pow_mul] at h
  apply mul_left_cancel₀ (show (3:ℚ)^n ≠ 0 by positivity)
  rw [h,mul_comm n 2,pow_mul,← mul_assoc,← mul_pow]
  norm_num

lemma b_three (n : ℕ) : (3:ℤ) ∣ b (n+1) := by
  rw [b]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _

def L : I := mk p
def B : I := mk b
def V : I := invOfUnit (1-4*X) 1
def W : I := X*V^3
def A : I := (subst W B)^2
def rational := PowerSeries.map (Int.castRingHom ℚ)

lemma mapC (n : ℕ) (f : I) : coeff n (rational f) = ((coeff n f:ℤ):ℚ) := by
  rw [rational,coeff_map,Int.coe_castRingHom]

lemma v_inv : (1-4*X)*V=1 := mul_invOfUnit _ _ (by simp)
lemma wzero : constantCoeff W=0 := by simp [W]
lemma l_spec : rational L = P := by
  ext n
  rw [mapC,L,coeff_mk,p_spec]

theorem integral :
    rational A =
      (subst (X*((1-4*X:Q)⁻¹)^3) (mk fun n => 27^n*(r n)^2 : Q))^2 := by
  have e : rational V = (1-4*X:Q)⁻¹ := by
    have h := congrArg rational v_inv
    rw [map_mul,map_sub,map_mul,map_one,map_ofNat] at h
    have x : rational X = X := by simp [rational]
    rw [x] at h
    calc
      _ = (1-4*X:Q)⁻¹ * ((1-4*X)*rational V) := by
        rw [← mul_assoc,PowerSeries.inv_mul_cancel _ (by simp),one_mul]
      _ = _ := by rw [h,mul_one]
  have j : rational B = (mk fun n => 27^n*(r n)^2 : Q) := by
    ext n
    rw [mapC,B,coeff_mk,coeff_mk,b_spec]
  have s : rational (subst W B) = subst (rational W) (rational B) :=
    PowerSeries.map_subst (h:=Int.castRingHom ℚ) (HasSubst.of_constantCoeff_zero' wzero) B
  rw [A,map_pow,s,j,W,map_mul,map_pow,e,show rational X=X by simp [rational]]

lemma lcubic : (1-9*X)*L^3=1 := by
  have h : rational ((1-9*X)*L^3) = rational 1 := by
    rw [map_mul,map_pow,l_spec,map_sub,map_one,map_mul,map_ofNat,show rational X=X by simp [rational]]
    exact cubic
  ext n
  have e := congrArg (coeff n) h
  rw [mapC,mapC] at e
  exact_mod_cast e

abbrev modp (m : ℕ) := PowerSeries.map (Int.castRingHom (ZMod m))

theorem multiple (n : ℕ) : (3:ℤ) ∣ coeff (n+1) A := by
  have e : modp 3 B = 1 := by
    ext j
    rw [modp,coeff_map,B,coeff_mk,Int.coe_castRingHom]
    cases j with
    | zero => simp [b]
    | succ j => simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (b_three j)
  have h : modp 3 A = 1 := by
    have s : modp 3 (subst W B) = subst (modp 3 W) (modp 3 B) :=
      PowerSeries.map_subst (h:=Int.castRingHom (ZMod 3)) (HasSubst.of_constantCoeff_zero' wzero) B
    have x : constantCoeff (modp 3 W) = 0 := by simp [W,modp]
    have one : subst (modp 3 W) (1:PowerSeries (ZMod 3)) = 1 := by
      simpa only [coe_substAlgHom] using map_one (substAlgHom (R:=ZMod 3) (HasSubst.of_constantCoeff_zero' x))
    rw [A,map_pow,s,e,one,one_pow]
  have q := congrArg (coeff (n+1)) h
  rw [modp,coeff_map,Int.coe_castRingHom,coeff_one,ite_eq_right (by omega)] at q
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp q

abbrev K := ZMod 2
abbrev R := PowerSeries K
abbrev F := modp 2 L

lemma twoR : (2:R)=0 := by
  have h : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  simpa only [map_ofNat,map_zero] using congrArg (C : K →+* R) h

theorem frob (f : R) (n : ℕ) :
    coeff n (f^2) = if 2 ∣ n then coeff (n/2) f else 0 := by
  rw [← PowerSeries.map_frobenius_expand 2 (by omega),coeff_map,frobenius_def,
    ZMod.pow_card,coeff_expand]

theorem parityGF : modp 2 A = F^2 := by
  have e : modp 2 B=F := by
    ext n
    simp only [modp,F,coeff_map,B,L,coeff_mk,Int.coe_castRingHom]
    have h := congrArg (Int.cast : ℤ → K) (linkB n)
    push_cast at h
    rw [show (3:K)=1 by rw [show (3:K)=2+1 by ring,show (2:K)=0 by simpa using CharP.cast_eq_zero K 2,zero_add],one_pow,one_mul,ZMod.pow_card] at h
    exact h
  have w : modp 2 W = X := by
    have h := congrArg (modp 2) v_inv
    rw [map_mul,map_sub,map_mul,map_one,map_ofNat,show (4:R)=0 by
      rw [show (4:R)=2+2 by ring,twoR,zero_add],zero_mul,sub_zero,one_mul] at h
    rw [W,map_mul,map_pow,h,one_pow,mul_one]
    simp [modp]
  have s : modp 2 (subst W B) = subst (modp 2 W) (modp 2 B) :=
    PowerSeries.map_subst (h:=Int.castRingHom K) (HasSubst.of_constantCoeff_zero' wzero) B
  rw [A,map_pow,s,w,e,X_subst]

theorem wave : F = F^4 + X*F^4 := by
  have h := congrArg (modp 2) lcubic
  rw [map_mul,map_pow,map_sub,map_one,map_mul,map_ofNat,show modp 2 X=X by simp [modp],
      show (9:R)=1 by rw [show (9:R)=4*2+1 by ring,twoR];ring] at h
  change (1-1*X)*F^3=1 at h
  have x : X+X=(0:R) := by rw [← two_mul,twoR,zero_mul]
  linear_combination -F*h - F^4*x

lemma fourth (n : ℕ) : coeff n (F^4) = if 4 ∣ n then coeff (n/4) F else 0 := by
  rw [show 4=2*2 by rfl,pow_mul,frob,frob]
  by_cases h : 2 ∣ n
  · simp only [ite_eq_left h,show 2 ∣ n/2 ↔ 2*2 ∣ n by omega,show n/2/2=n/(2*2) by omega]
  rw [ite_eq_right h,ite_eq_right (by omega)]

lemma reduce (n : ℕ) :
    coeff n F = if n%4 ≤ 1 then coeff (n/4) F else 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    conv => lhs; rw [wave,map_add,coeff_succ_X_mul,fourth,fourth]
    by_cases h : 4 ∣ n+1
    · rw [ite_eq_left h,ite_eq_right (by omega),ite_eq_left (by omega),add_zero]
    simp only [ite_eq_right h,zero_add,show n/4=(n+1)/4 by omega,
      show 4∣n ↔ (n+1)%4≤1 by omega]

/-- Read a binary integer as a word in base 4. -/
def digits (m : ℕ) : ℕ :=
  if h : m=0 then 0 else 4*digits (m/2) + m%2
termination_by m
decreasing_by omega

lemma radix (m : ℕ) : digits m = 4*digits (m/2) + m%2 := by
  by_cases h : m=0
  · subst m
    have e : digits 0=0 := by rw [digits];simp
    simp [e]
  · rw [digits,dite_eq_right h]

lemma tail (n : ℕ) : (∃ m, digits m=n) ↔ n%4≤1 ∧ ∃ j, digits j=n/4 := by
  constructor
  · rintro ⟨m,rfl⟩
    have h := radix m
    exact ⟨by omega,m/2,by omega⟩
  rintro ⟨h,j,e⟩
  refine ⟨2*j+n%4,?_⟩
  rw [radix,show (2*j+n%4)/2=j by omega,e]
  omega

lemma support (n : ℕ) : coeff n F = 1 ↔ ∃ m, digits m=n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · subst n
      have e : digits 0=0 := by rw [digits];simp
      exact iff_of_true (by rw [F,modp,coeff_map,L,coeff_mk,p];simp) ⟨0,e⟩
    rw [tail,← ih (n/4) (by omega)]
    conv => lhs;lhs;rw [reduce]
    split <;> simp_all

def member (x : ℕ) := ∃ m, x=8*digits m+1

theorem oddPositions (n : ℕ) : (coeff n A : ℤ) % 2 = 1 ↔
    ∃ x, member x ∧ (n+1=x ∨ n=x+1) := by
  have h := congrArg (coeff n) parityGF
  rw [modp,coeff_map,Int.coe_castRingHom,frob] at h
  have e : (coeff n A : ℤ) % 2 = 1 ↔ ((coeff n A:ℤ):K)=1 := by
    rw [← Int.cast_one (R:=K),ZMod.intCast_eq_intCast_iff]
    rfl
  rw [e,h]
  constructor
  · intro a
    have hn : 2 ∣ n := by by_contra hn;rw [ite_eq_right hn] at a;exact zero_ne_one a
    rw [ite_eq_left hn,support] at a
    obtain ⟨m,hm⟩ := a
    have t := radix m
    exact ⟨_,⟨m/2,rfl⟩,by omega⟩
  rintro ⟨x,⟨j,rfl⟩,hx⟩
  rw [ite_eq_left (by omega),support,tail]
  exact ⟨by omega,j,by omega⟩

#print axioms integral
#print axioms multiple
#print axioms cubic
#print axioms wave
#print axioms oddPositions

end CubicDigits
end
