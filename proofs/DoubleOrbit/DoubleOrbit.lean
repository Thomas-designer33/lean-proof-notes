/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A372536 (Paul D. Hanna, 10 May 2024).
  Correct the lower endpoint in (1). Prove (2) and determine every
  remaining coefficient modulo nine, directly from the composition law.
-/
module
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace DoubleOrbit
open PowerSeries Finset
abbrev K := ZMod 9
abbrev R := PowerSeries K
abbrev S := PowerSeries ℤ

/-- W represents A^2/(1+3A)^2. The denominator is a unit. -/
def equation (A W : S) :=
  constantCoeff A = 0 ∧ coeff 1 A = 1 ∧
    W * (1+3*A)^2 = A^2 ∧ subst W A = X*A

lemma normalize (A W : S) (e : equation A W) :
    ∃ F : S, A = X*F ∧ constantCoeff F = 1 ∧ X^2 ∣ W ∧
      F*subst W F = (1+3*X*F)^2 := by
  obtain ⟨hz,h1,hw,ha⟩ := e
  obtain ⟨F,hf⟩ := X_dvd_iff.mpr hz
  have hu : IsUnit ((1+3*A)^2) := by simp [isUnit_iff_constantCoeff,hz]
  have hd : X^2 ∣ W := by
    rw [← hu.dvd_mul_right,hw,hf,mul_pow]
    exact dvd_mul_right _ _
  have hs := HasSubst.of_constantCoeff_zero'
    (X_dvd_iff.mp ((dvd_pow_self X (by omega : 2 ≠ 0)).trans hd))
  rw [hf,show (1:ℕ)=0+1 from rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff] at h1
  refine ⟨F,hf,h1,hd,?_⟩
  rw [hf,subst_mul hs,subst_X hs] at ha
  rw [hf] at hw
  have ne : F ≠ 0 := by
    intro h
    rw [h,map_zero] at h1
    exact zero_ne_one h1
  apply mul_left_cancel₀ (show X^2 * F ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) ne)
  linear_combination (1+3*X*F)^2*ha - subst W F*hw

def red : S →+* R := PowerSeries.map (Int.castRingHom K)

lemma nine : (9:R)=0 := by
  have h : (9:K) = 0 := by simpa using CharP.cast_eq_zero K 9
  simpa only [map_ofNat,map_zero] using congrArg (C : K →+* R) h

lemma red_coeff (A : S) (n : ℕ) :
    coeff n (red A) = ((coeff n A:ℤ):K) := by rw [red,coeff_map,Int.coe_castRingHom]

lemma red_sub (F W : S) (h : X^2 ∣ W) :
    red (subst W F) = subst (red W) (red F) :=
  PowerSeries.map_subst (h:=Int.castRingHom K) (HasSubst.of_constantCoeff_zero'
    (X_dvd_iff.mp ((dvd_pow_self X (by omega : 2 ≠ 0)).trans h))) F

lemma supported {W : R} (hw : X^2 ∣ W) : HasSubst W :=
  HasSubst.of_constantCoeff_zero'
    (X_dvd_iff.mp ((dvd_pow_self X (by omega : 2 ≠ 0)).trans hw))

abbrev ev (W : R) (hw : X^2 ∣ W) : R →ₐ[K] R :=
  substAlgHom (R:=K) (supported hw)

lemma ev_eq (W : R) (hw : X^2 ∣ W) (F : R) :
    ev W hw F = subst W F := by rw [ev,coe_substAlgHom]

lemma ev_X (W : R) (hw : X^2 ∣ W) : ev W hw X = W := by
  rw [ev_eq,subst_X (supported hw)]

lemma doubles {W H : R} (hw : X^2 ∣ W) {m : ℕ} (hd : X^m ∣ H) :
    X^(2*m) ∣ ev W hw H := by
  obtain ⟨G,rfl⟩ := hd
  rw [map_mul,map_pow,ev_X,pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hw _) _

/-- An error that equals a multiple of its own substituted series vanishes if its constant term is zero. -/
lemma zero_error (W V E : R) (hw : X^2 ∣ W) (he : constantCoeff E = 0)
    (h : E = -V*ev W hw E) : E = 0 := by
  have step (m : ℕ) : X^(m+1) ∣ E := by
    induction m with
    | zero => simpa using X_dvd_iff.mpr he
    | succ m ih =>
      rw [h]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow X (by omega : m+1+1 ≤ 2*(m+1))).trans
        (doubles hw ih)) _
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (step n) n (Nat.lt_succ_self n)

/-- The two residue identities needed to linearize the inner argument. -/
theorem reduce (A W F : S) (e : equation A W) (hf : A=X*F)
    (h0 : constantCoeff F=1) (hw : X^2 ∣ W) (he : F*subst W F=(1+3*X*F)^2) :
    ∃ h : X^2 ∣ red W, 3*red F=3 ∧ 3*red W=3*X^2 ∧
      red F-1 = 6*X-red F*ev (red W) h (red F-1) := by
  have hx : red X = X := map_X _
  have h : X^2 ∣ red W := by simpa only [map_pow,hx] using map_dvd red hw
  have hv : constantCoeff (red F) = 1 := by
    rw [← coeff_zero_eq_constantCoeff,red_coeff,coeff_zero_eq_constantCoeff,h0,Int.cast_one]
  have eh := congrArg red he
  rw [map_mul,red_sub _ _ hw,← ev_eq _ h] at eh
  simp only [map_pow,map_add,map_one,map_mul,map_ofNat,hx] at eh
  have ee : red F-1 = 6*X*red F-red F*ev (red W) h (red F-1) := by
    rw [map_sub,map_one]
    linear_combination eh + X^2*(red F)^2 * nine
  have e3 : 3*red F=3 := by
    have eg := zero_error (red W) (red F) (3*(red F-1)) h (by simp [hv]) (by
      rw [map_mul,map_ofNat]
      linear_combination 3*ee + 2*X*red F*nine)
    linear_combination eg
  have w3 : 3*red W=3*X^2 := by
    have ew := congrArg red e.2.2.1
    rw [hf] at ew
    simp only [map_pow,map_add,map_one,map_mul,map_ofNat,hx] at ew
    calc
      _ = 3*(red W*(1+3*(X*red F))^2) := by
        linear_combination -(2*red W*X*red F+3*red W*X^2*(red F)^2)*nine
      _ = 3*(X*red F)^2 := congrArg (3*·) ew
      _ = _ := by linear_combination X^2*(red F+1)*e3
  exact ⟨h,e3,w3,by linear_combination ee + 2*X*e3⟩

def B (L : ℕ) : R := ∑ i ∈ range L, 6*(-1)^i * X^(2^i)

lemma transport {U : R} (hu : 3*U=3*X^2) (n : ℕ) :
    3*U^n=3*(X^2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,← mul_assoc,ih]
    linear_combination (X^2)^n*hu

lemma recurrence (U V : R) (hw : X^2 ∣ U) (hv : 3*V=3) (hu : 3*U=3*X^2) (L : ℕ) :
    B (L+1) = 6*X - V*ev U hw (B L) := by
  rw [B,B,sum_range_succ',map_sum,mul_sum,sub_eq_add_neg,add_comm (6*X),
    ← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [map_mul,map_mul,map_ofNat,map_pow,map_neg,map_one,map_pow,ev_X,
      pow_succ (-1:R),pow_succ 2 i,mul_comm (2^i) 2,pow_mul]
    linear_combination 2*(-1)^i * (U^(2^i)*hv + transport hu (2^i))
  · simp

theorem approximation (U V : R) (hw : X^2 ∣ U) (h0 : constantCoeff V=1)
    (hv : 3*V=3) (hu : 3*U=3*X^2) (e : V-1=6*X-V*ev U hw (V-1)) (L : ℕ) :
    X^(2^L) ∣ V-1-B L := by
  induction L with
  | zero => simp [B,X_dvd_iff,h0]
  | succ L ih =>
    rw [recurrence U V hw hv hu,pow_succ',show V-1-(6*X-V*ev U hw (B L)) =
        -V*ev U hw (V-1-B L) by rw [map_sub];linear_combination e]
    exact dvd_mul_of_dvd_right (doubles hw ih) _

lemma coeff_B (L n : ℕ) :
    coeff n (B L) = ∑ i ∈ range L, if n = 2^i then (6:K)*(-1)^i else 0 := by
  rw [B,map_sum]
  apply sum_congr rfl
  intro i _
  have e : (6:R)*(-1)^i = C ((6:K)*(-1)^i) := by
    rw [map_mul,map_pow,map_ofNat,map_neg,map_one]
  rw [e,coeff_C_mul,coeff_X_pow]
  split <;> simp

/-- An exact expression for every coefficient past the first. -/
theorem formula (A W : S) (e : equation A W) (n L : ℕ) (hn : 0 < n) (hl : n < 2^L) :
    ((coeff (n+1) A:ℤ):K) =
    ∑ i ∈ range L, if n = 2^i then (6:K)*(-1)^i else 0 := by
  obtain ⟨F,hf,h0,hw,he⟩ := normalize _ _ e
  obtain ⟨h,hv,hu,hg⟩ := reduce _ _ _ e hf h0 hw he
  have hz : constantCoeff (red F)=1 := by
    rw [← coeff_zero_eq_constantCoeff,red_coeff,coeff_zero_eq_constantCoeff,h0,Int.cast_one]
  have z := X_pow_dvd_iff.mp (approximation _ _ h hz hv hu hg L) n hl
  rw [map_sub,map_sub,coeff_one,ite_eq_right hn.ne',sub_zero,sub_eq_zero,coeff_B,red_coeff] at z
  rw [hf,coeff_succ_X_mul]
  exact z

theorem on_powers (A W : S) (e : equation A W) (k : ℕ) :
    ((coeff (2^k+1) A:ℤ):K) = (6:K)*(-1)^k := by
  have ht : 2^k < (2:ℕ)^(k+1) :=
    (pow_right_strictMono₀ (by omega : 1 < (2:ℕ))) (Nat.lt_succ_self k)
  rw [formula _ W e _ (k+1) (by positivity) ht,
    sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self k))]
  · exact ite_eq_left rfl
  · intro i _ hi
    exact ite_eq_right (fun h =>
      hi ((pow_right_strictMono₀ (by omega : 1 < (2:ℕ))).injective h).symm)

theorem off_powers (A W : S) (e : equation A W) (n : ℕ) (hn : 0 < n)
    (hp : ∀ k : ℕ, n ≠ 2^k) : coeff (n+1) A ≡ 0 [ZMOD 9] := by
  have t : ((coeff (n+1) A:ℤ):K) = 0 := by
    rw [formula _ W e n n hn Nat.lt_two_pow_self]
    exact sum_eq_zero fun i _ => ite_eq_right (hp i)
  simpa using (ZMod.intCast_eq_intCast_iff (coeff (n+1) A) 0 9).mp (by simpa using t)

theorem corrected (A W : S) (e : equation A W) (n : ℕ) (hn : 1 < n) :
    coeff n A ≡ 0 [ZMOD 3] := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨F,hf,h0,hw,he⟩ := normalize _ _ e
  obtain ⟨_,hv,_⟩ := reduce _ _ _ e hf h0 hw he
  have ec : (3:R) = C (3:K) := (map_ofNat C 3).symm
  rw [ec] at hv
  have hz := congrArg (coeff m) hv
  rw [coeff_C_mul,red_coeff,coeff_C,ite_eq_right (by omega)] at hz
  have hd : (9:ℤ) ∣ 3*coeff m F := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*coeff m F) 9).mp (by simpa using hz)
    simpa using h
  rw [hf,coeff_succ_X_mul,Int.modEq_zero_iff_dvd]
  omega

theorem A372536 (A W : S) (e : equation A W) :
    (¬ ∀ n > 0, coeff n A ≡ 0 [ZMOD 3]) ∧
    (∀ n > 1, coeff n A ≡ 0 [ZMOD 3]) ∧
    ∀ k : ℕ, coeff (4^k+1) A ≡ 6 [ZMOD 9] ∧ coeff (2*4^k+1) A ≡ 3 [ZMOD 9] := by
  refine ⟨?_,corrected _ W e,fun k => ?_⟩
  · intro h
    have H := h 1 (by omega)
    rw [e.2.1,Int.modEq_zero_iff_dvd] at H
    omega
  · have a := on_powers _ W e (2*k)
    have b := on_powers _ W e (2*k+1)
    rw [pow_mul,show (2:ℕ)^2=4 from rfl,pow_mul,neg_one_sq,one_pow,mul_one] at a
    rw [pow_succ' (2:ℕ),pow_mul,show (2:ℕ)^2=4 from rfl,
      pow_succ (-1:K),pow_mul,neg_one_sq,one_pow,one_mul] at b
    have h9 : (9:K) = 0 := by simpa using CharP.cast_eq_zero K 9
    have bb : ((coeff (2*4^k+1) A:ℤ):K) = 3 := by linear_combination b - h9
    constructor
    · simpa using (ZMod.intCast_eq_intCast_iff (coeff (4^k+1) A) 6 9).mp (by simpa using a)
    · simpa using (ZMod.intCast_eq_intCast_iff (coeff (2*4^k+1) A) 3 9).mp (by simpa using bb)

#print axioms normalize
#print axioms reduce
#print axioms approximation
#print axioms formula
#print axioms on_powers
#print axioms off_powers
#print axioms A372536

end DoubleOrbit
end
