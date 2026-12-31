/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Paul D. Hanna's parity question, OEIS A373310 (7 July 2024).
  A different digit rule, a counterexample and infinitely many further ones.
  We reason in characteristic two using additive polynomials and
  substitution with precision doubling. No coefficient table is needed.
-/
module
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Finset PowerSeries
namespace CatalanParity
abbrev K := ZMod 2
abbrev R := PowerSeries K
abbrev Z := PowerSeries ℤ
def red := PowerSeries.map (Int.castRingHom K)

def bit (i : ℕ) : K :=
  if i<3 then (if i=1 then 1 else 0) else bit (i/2)
termination_by i
decreasing_by omega

lemma recur (i : ℕ) (h : 3 ≤ i) : bit i = bit (i/2) := by
  rw [bit,ite_eq_right (by omega)]

lemma double (f : R) : f+f=0 := by
  have h : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have e : (2:R) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (C : K →+* R) h
  rw [← two_mul,e,zero_mul]

lemma plus (f g : R) : (f+g)^2=f^2+g^2 := by
  linear_combination double (f*g)

lemma frobPlus (f g : R) (i : ℕ) : (f+g)^(2^i)=f^(2^i)+g^(2^i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,pow_mul,ih,plus,pow_mul,pow_mul]
lemma square (c : K) : (C c:R)^2 = C c := by rw [← map_pow,ZMod.pow_card]

lemma stableC (c : K) (m : ℕ) : (C c:R)^(2^m)=C c := by
  induction m with
  | zero => simp
  | succ j h => rw [pow_succ,pow_mul,h,square]

def term (i : ℕ) : R := C (bit i)*X^(2^i)
def part (m : ℕ) : R := ∑ i ∈ range m, term i
def diag (m : ℕ) : R := ∑ i ∈ range m, C (bit i)*X^(2^(2*i))

lemma grows (m : ℕ) : part (m+1) = part m + term m := sum_range_succ _ _
lemma base0 : term 0=0 := by rw [term,bit];norm_num
lemma base1 : term 1=X^2 := by rw [term,bit];norm_num
lemma base2 : term 2=0 := by rw [term,bit];norm_num

lemma tail (m n : ℕ) (h : m≤n) : X^(2^m) ∣ part n - part m := by
  induction n,h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [grows,add_sub_right_comm]
    exact dvd_add ih (dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.pow_le_pow_right (by omega) h)) _)

lemma high (m : ℕ) : X^2 ∣ part m := by
  cases m with
  | zero => simp [part]
  | succ m =>
    have h := tail 1 (m+1) (by omega)
    simpa [part,base0] using h

lemma hs {f : R} (h : X^2 ∣ f) : HasSubst f :=
  HasSubst.of_constantCoeff_zero' (X_dvd_iff.mp ((dvd_pow_self X (by omega : 2 ≠ 0)).trans h))

def atP (m : ℕ) (y : R) : R := ∑ i ∈ range m, C (bit i)*y^(2^i)

lemma evaluate {y : R} (hy : X^2 ∣ y) (m : ℕ) : subst y (part m) = atP m y := by
  let E := substAlgHom (R:=K) (hs hy)
  have ev (b : R) : E b = subst y b := by unfold E;rw [coe_substAlgHom]
  rw [← ev]
  have x : E X = y := by rw [ev,subst_X (hs hy)]
  unfold part atP
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [term,map_mul,map_pow,x,ev,subst_C]
  rfl

lemma addP (m : ℕ) (x y : R) : atP m (x+y) = atP m x + atP m y := by
  simp only [atP,frobPlus,mul_add,sum_add_distrib]

lemma squareAt (m : ℕ) (x : R) : atP m (x^2) = (atP m x)^2 := by
  induction m with
  | zero => simp [atP]
  | succ m ih =>
    simp only [atP,sum_range_succ] at ih ⊢
    rw [plus,ih,mul_pow,square,← pow_mul,← pow_mul,mul_comm 2]

lemma commuteTerm (m i : ℕ) : atP m (term i) = C (bit i)*(part m)^(2^i) := by
  have e (c : K) : atP m (C c*X^(2^i)) = C c*(part m)^(2^i) := by
    induction i with
    | zero =>
      simp only [pow_zero,pow_one,atP,part,term,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have q := stableC c j
      rw [mul_pow,q]
      ring
    | succ i ih =>
      rw [pow_succ,pow_mul,pow_mul,← square c,← mul_pow,squareAt,ih,mul_pow,square]
  exact e _

theorem compose (m : ℕ) : atP m (part m) = diag m := by
  induction m with
  | zero => simp [atP,diag]
  | succ m ih =>
    have a (x : R) : atP (m+1) x = atP m x + C (bit m)*x^(2^m) := sum_range_succ _ _
    have b : C (bit m)*term m^(2^m) = C (bit m)*X^(2^(2*m)) := by
      have e := stableC (bit m) m
      rw [term,mul_pow,e,← mul_assoc,← sq,square,← pow_mul,← pow_add,← two_mul]
    rw [a,grows,addP,ih,commuteTerm,frobPlus,mul_add,b]
    rw [diag,diag,sum_range_succ]
    rw [add_assoc,← add_assoc (C (bit m)*part m^(2^m)),double,zero_add]

/-- Off-diagonal terms have canceled. Each surviving bit duplicates. -/
theorem duplicate (m : ℕ) (hm : 2≤m) :
    X^2+X^4+diag m+(diag m)^2 = part (2*m) := by
  induction m,hm using Nat.le_induction with
  | base =>
    have a : bit 0=0 := by rw [bit];norm_num
    have b : bit 1=1 := by rw [bit];norm_num
    have c : bit 2=0 := by rw [bit];norm_num
    have d : bit 3=1 := by rw [recur _ (by omega)];exact b
    norm_num [part,term,diag,sum_range_succ,a,b,c,d]
    linear_combination double ((X:R)^4)
  | succ m hm ih =>
    have e : diag (m+1) = diag m + C (bit m)*X^(2^(2*m)) := sum_range_succ _ _
    rw [e,plus,mul_pow,square,show 2*(m+1)=2*m+1+1 by omega,grows,grows,← ih,
      term,term,recur (2*m) (by omega),recur (2*m+1) (by omega),
      show 2*m/2=m by omega,show (2*m+1)/2=m by omega,← pow_mul,← pow_succ]
    ring
lemma atP_order (m t : ℕ) {x : R} (h : X^t ∣ x) : X^(2*t) ∣ atP m x := by
  unfold atP
  apply Finset.dvd_sum
  intro i _
  by_cases hi : i=0
  · subst i
    rw [show bit 0=0 by rw [bit];norm_num,map_zero,zero_mul]
    exact dvd_zero _
  apply dvd_mul_of_dvd_right
  rw [mul_comm 2,pow_mul]
  exact (pow_dvd_pow_of_dvd h 2).trans (pow_dvd_pow x
    (show 2≤2^i from Nat.pow_le_pow_right (n:=2) (by omega) (by omega : 1 ≤ i)))

lemma improve (m t : ℕ) {W : R} (hw : X^2 ∣ W) (e : X^t ∣ W-part m) :
    X^(2*t) ∣ subst W W - diag m := by
  have g := atP_order m t e
  have f : atP m W = atP m (W-part m) + diag m := by
    rw [← compose,← addP,sub_add_cancel]
  obtain ⟨B,hB⟩ := e
  have r : subst W W - diag m = W^t * subst W B + atP m (W-part m) := by
    have y := congrArg (subst W) hB
    rw [subst_sub (hs hw),subst_mul (hs hw),subst_pow (hs hw),subst_X (hs hw),evaluate hw,f] at y
    linear_combination y
  rw [r]
  exact dvd_add (dvd_mul_of_dvd_left (by rw [pow_mul];exact pow_dvd_pow_of_dvd hw _) _) g

def rule (W : R) := W=X^2+X^4+subst W W+(subst W W)^2

theorem approximate {W : R} (hw : X^2 ∣ W) (r : rule W) (m : ℕ) :
    X^(2^m) ∣ W-part m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m≤1
    · have p : part m=0 := by
        unfold part
        exact sum_eq_zero fun i hi => by rw [show i=0 by have := mem_range.mp hi;omega,base0]
      rw [p,sub_zero]
      exact (pow_dvd_pow X (show 2^m ≤ 2 from Nat.pow_le_pow_right (by omega) h)).trans hw
    by_cases h2 : m=2
    · subst m
      obtain ⟨B,hB⟩ := id hw
      have g : X^4 ∣ subst W W := by
        conv => rhs;arg 2;rw [hB]
        rw [subst_mul (hs hw),subst_pow (hs hw),subst_X (hs hw)]
        exact dvd_mul_of_dvd_left (by convert! pow_dvd_pow_of_dvd hw 2 using 1;ring) _
      have a : part 2=X^2 := by rw [grows,grows,base1,base0];simp [part]
      rw [a]
      have e : W-X^2=X^4+subst W W+(subst W W)^2 := by unfold rule at r;linear_combination r
      rw [e]
      exact dvd_add (dvd_add (dvd_refl _) g) (g.trans (dvd_pow_self _ (by omega)))
    obtain _|m := m
    · omega
    have hm : 2≤m := by omega
    have g := improve m (2^m) hw (ih m (by omega))
    rw [← pow_succ'] at g
    have e := tail (m+1) (2*m) (by omega)
    have t : W-part (m+1) = (part (2*m)-part (m+1)) +
        (subst W W-diag m)*(1+subst W W+diag m) := by
      rw [← duplicate m hm]
      unfold rule at r
      linear_combination r
    rw [t]
    exact dvd_add e (dvd_mul_of_dvd_left g _)

lemma powerInj : Function.Injective (fun i : ℕ => 2^i : ℕ → ℕ) :=
  (pow_right_strictMono₀ (by omega : (1:ℕ)<2)).injective

theorem coeffPower {W : R} (hw : X^2 ∣ W) (r : rule W) (i : ℕ) :
    coeff (2^i) W = bit i := by
  have e := X_pow_dvd_iff.mp (approximate hw r (i+1)) (2^i)
    (pow_right_strictMono₀ (by omega : (1:ℕ)<2) (Nat.lt_succ_self i))
  rw [map_sub,sub_eq_zero,part,map_sum,sum_eq_single i] at e
  · rw [e,term,coeff_C_mul,coeff_X_pow,ite_eq_left rfl,mul_one]
  · intro j _ ne
    rw [term,coeff_C_mul,coeff_X_pow,ite_eq_right (fun eq => ne (powerInj eq.symm)),mul_zero]
  · simp

theorem others {W : R} (hw : X^2 ∣ W) (r : rule W) (n : ℕ) (hn : ∀ i : ℕ, n≠2^i) :
    coeff n W=0 := by
  have e := X_pow_dvd_iff.mp (approximate hw r n) n (Nat.lt_two_pow_self)
  rw [map_sub,sub_eq_zero,part,map_sum] at e
  rw [e]
  exact sum_eq_zero fun i _ => by
    rw [term,coeff_C_mul,coeff_X_pow,ite_eq_right (hn i),mul_zero]

def Input (A D : Z) :=
  constantCoeff D=0 ∧ D=X+D^2 ∧ X^2 ∣ A-D ∧ subst (A-D) A=X^2

lemma redX : red X=X := by simp [red]
lemma reduce {A D : Z} (p : Input A D) : X^2 ∣ red (A-D) ∧ rule (red (A-D)) := by
  obtain ⟨_,c,hd,he⟩ := p
  let W:=red (A-D)
  have w : X^2 ∣ W := by
    obtain ⟨U,h⟩:=hd
    unfold W
    rw [h,map_mul,map_pow,redX]
    exact dvd_mul_right ..
  refine ⟨w,?_⟩
  have q:= hs w
  have a : HasSubst (A-D) :=
    HasSubst.of_constantCoeff_zero' (X_dvd_iff.mp ((dvd_pow_self X (by omega : 2≠0)).trans hd))
  have s : subst W (red A)=X^2 := by
    have v : red (subst (A-D) A)=subst W (red A) :=
      PowerSeries.map_subst (h:=Int.castRingHom K) a A
    rw [← v,he,map_pow,redX]
  have e : subst W W = X^2 - subst W (red D) := by
    conv => lhs;arg 2;rw [show W=red A-red D by unfold W;rw [map_sub]]
    rw [subst_sub q,s]
  have k : subst W (red D) = W+(subst W (red D))^2 := by
    have t:=congrArg red c
    rw [map_add,map_pow,redX] at t
    conv => lhs;rw [t]
    rw [subst_add q,subst_pow q,subst_X q]
  have t : subst W (red D)=X^2+subst W W := by
    linear_combination e - double (subst W W)
  rw [t,plus,← pow_mul] at k
  change W=X^2+X^4+subst W W+(subst W W)^2
  linear_combination -k - double ((X:R)^4) - double ((subst W W)^2)

lemma frob (f:R) (n : ℕ) : coeff n (f^2) = if 2 ∣ n then coeff (n/2) f else 0 := by
  rw [← PowerSeries.map_frobenius_expand 2 (by omega),coeff_map,frobenius_def,
    ZMod.pow_card,coeff_expand]

lemma catEq {A D : Z} (p : Input A D) : red D=X+(red D)^2 := by
  have t:=congrArg red p.2.1
  rwa [map_add,map_pow,redX] at t

lemma catPow {A D : Z} (p : Input A D) (i : ℕ) : coeff (2^i) (red D)=1 := by
  induction i with
  | zero => rw [catEq p,map_add,coeff_X,frob];norm_num
  | succ j h =>
    have hj : 0 < (2:ℕ)^j := by positivity
    rw [catEq p,map_add,coeff_X,frob,pow_succ,ite_eq_right (by omega),zero_add,
      ite_eq_left (by omega),Nat.mul_div_cancel _ (by omega),h]

lemma catRest {A D : Z} (p : Input A D) (n : ℕ) (hn : ∀ i : ℕ, n≠2^i) :
    coeff n (red D)=0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=0
    · rw [h,red,coeff_map,coeff_zero_eq_constantCoeff,p.1,map_zero]
    rw [catEq p,map_add,coeff_X,frob,ite_eq_right (by simpa using hn 0),zero_add]
    split
    · apply ih (n/2) (by omega)
      intro i eq
      apply hn (i+1)
      rw [pow_succ,← eq]
      omega
    · rfl

def oddAt (A : Z) (n : ℕ) := coeff n A % 2 = 1

lemma oddRed (A:Z) (n:ℕ) : oddAt A n ↔ coeff n (red A)=1 := by
  rw [red,coeff_map,Int.coe_castRingHom,← Int.cast_one (R:=K),ZMod.intCast_eq_intCast_iff]
  rfl

theorem parity {A D : Z} (p : Input A D) (n : ℕ) :
    oddAt A n ↔ ∃ i : ℕ, n=2^i ∧ bit i=0 := by
  obtain ⟨hw,r⟩ := reduce p
  rw [oddRed]
  by_cases h : ∃ i : ℕ, n=2^i
  · obtain ⟨i,rfl⟩ := h
    have b:=coeffPower hw r i
    rw [map_sub,map_sub,catPow p] at b
    constructor
    · intro g
      exact ⟨i,rfl,by rw [← b,g,sub_self]⟩
    · rintro ⟨j,hj,hb⟩
      have e : i=j:=powerInj hj
      rw [e,hb,sub_eq_zero] at b
      rw [e,b]
  · push Not at h
    have b:=others hw r n h
    rw [map_sub,map_sub,catRest p n h,sub_zero] at b
    simp [b,h]

/-- Membership in A279430. The binary representation of zero is '0'. -/
def middle (k : ℕ) := k=0 ∨ ∃ s : ℕ,
  2^(2*s)≤k^2 ∧ k^2<2^(2*s+1) ∧ (k^2/2^s)%2=0

def predicted (n : ℕ) := ∃ i : ℕ, n=2^i ∧ middle i

lemma failAt {A D : Z} (p : Input A D) (k : ℕ) (b : bit k=0) (m : ¬middle k) :
    oddAt A (2^k) ∧ ¬predicted (2^k) := by
  refine ⟨(parity p _).mpr ⟨k,rfl,b⟩,?_⟩
  rintro ⟨i,h,t⟩
  exact m ((show k=i from powerInj h).symm ▸ t)

lemma goodEleven : bit 11=0 := by
  rw [recur 11 (by omega)]
  change bit 5=0
  rw [recur 5 (by omega)]
  change bit 2=0
  rw [bit]
  norm_num

theorem counterexample {A D : Z} (p : Input A D) :
    oddAt A 2048 ∧ ¬predicted 2048 := by
  apply failAt p 11 goodEleven
  rintro (h|⟨s,a,b,d⟩)
  · omega
  have t := pow_right_strictMono₀ (by omega : (1:ℕ)<2)
  have u : 2*s<7 := t.lt_iff_lt.mp (lt_of_le_of_lt a (by norm_num))
  have v : 6<2*s+1 := t.lt_iff_lt.mp (lt_of_le_of_lt (by norm_num) b)
  rw [show s=3 by omega] at d
  norm_num at d

lemma familyBit (j : ℕ) : bit (23*2^j)=0 := by
  induction j with
  | zero =>
    rw [pow_zero,mul_one,recur 23 (by omega)]
    exact goodEleven
  | succ j ih =>
    have hj : 0<(2:ℕ)^j := by positivity
    rw [pow_succ,← mul_assoc,recur _ (by omega),Nat.mul_div_cancel _ (by omega),ih]

theorem family {A D : Z} (p : Input A D) (j : ℕ) :
    oddAt A (2^(23*2^j)) ∧ ¬predicted (2^(23*2^j)) := by
  apply failAt p _ (familyBit j)
  rintro (h|⟨s,a,b,_⟩)
  · have y : 0<23*2^j := by positivity
    omega
  have u : 2^(2*j+9) ≤ (23*2^j)^2 ∧ (23*2^j)^2 < 2^(2*j+10) := by
    rw [pow_add,pow_add,mul_pow,←pow_mul,mul_comm j 2]
    have h : 0<2^(2*j):=by positivity
    constructor <;> linarith
  have t := pow_right_strictMono₀ (by omega : (1:ℕ)<2)
  have l := t.lt_iff_lt.mp (lt_of_le_of_lt a u.2)
  have m := t.lt_iff_lt.mp (lt_of_le_of_lt u.1 b)
  omega

#print axioms compose
#print axioms approximate
#print axioms reduce
#print axioms parity
#print axioms counterexample
#print axioms family

end CatalanParity
end
