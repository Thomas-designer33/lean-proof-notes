/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Paul D. Hanna, OEIS A376226, conjectures C1 and C2.
  Reduce the composition law modulo 3. Its compositional inverse is a
  cubic. Taking the square of a geometric Frobenius sum gives the support.
-/
module
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace TernarySquare
open PowerSeries Finset
abbrev K := ZMod 3
abbrev R := PowerSeries K
abbrev S := PowerSeries ℤ

def relation (A : S) :=
  A * subst (X^2 + 4*X*A^2) A = subst (X^3 + 6*X*A^3) A

def red : S →+* R := PowerSeries.map (Int.castRingHom K)

lemma three : (3:R) = 0 := by
  have h : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  simpa only [map_ofNat,map_zero] using congrArg (C : K →+* R) h

lemma red_sub (A B : S) (h : constantCoeff B = 0) :
    red (subst B A) = subst (red B) (red A) :=
  PowerSeries.map_subst (h:=Int.castRingHom K) (HasSubst.of_constantCoeff_zero' h) A

theorem cube (f : R) : subst (X^3 : R) f = f^3 := by
  have e := map_frobenius_expand 3 (by omega) (f:=f)
  rw [ZMod.frobenius_zmod,map_id,id_eq,expand_apply] at e
  exact e

def W (f : R) := X^2+X*f^2
def P (f : R) := f*(1-f)^2

lemma red_coeff (A : S) (i : ℕ) : coeff i (red A) = ((coeff i A : ℤ) : K) := by
  rw [red,coeff_map,Int.coe_castRingHom]

theorem simplified (A : S) (h : relation A) (h1 : coeff 1 A = 1) :
    subst (W (red A)) (red A) = (red A)^2 := by
  have hx : red X = X := map_X _
  have h4 : (4:R) = 1 := by linear_combination three
  have h6 : (6:R) = 0 := by linear_combination 2*three
  have e := congrArg red h
  rw [map_mul,red_sub _ _ (by simp),red_sub _ _ (by simp)] at e
  simp only [map_add,map_mul,map_pow,hx,map_ofNat,h4,h6,zero_mul,add_zero,one_mul] at e
  rw [cube,pow_succ' (red A) 2] at e
  have hne : red A ≠ 0 := by
    intro hz
    have hc := red_coeff A 1
    rw [hz,map_zero,h1] at hc
    simp at hc
  exact mul_left_cancel₀ hne e

/-- The substitution at W doubles order, but multiplication by X times
a unit increases it only by one. A defect starting in degree two vanishes. -/
theorem vanish (E w J : R) (he : X^2 ∣ E) (hw : X^2 ∣ w) (hu : IsUnit J)
    (h : subst w E = E*X*J) : E = 0 := by
  have hz : HasSubst w := HasSubst.of_constantCoeff_zero'
    (X_dvd_iff.mp ((dvd_pow_self X (by omega : 2 ≠ 0)).trans hw))
  have step (r : ℕ) : X^(r+2) ∣ E := by
    induction r with
    | zero => exact he
    | succ r ih =>
      have e : X^(2*(r+2)) ∣ subst w E := by
        obtain ⟨q,hq⟩ := ih
        rw [hq,subst_mul hz,subst_pow hz,subst_X hz,pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hw _) _
      rw [h,hu.dvd_mul_right] at e
      apply X_pow_dvd_iff.mpr
      intro n hn
      rw [← coeff_succ_mul_X]
      exact X_pow_dvd_iff.mp e (n+1) (by omega)
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (step n) n (by omega)

lemma cubic (f : R) : P (f^2) = P f^2 + P f*f^2 := by
  unfold P
  linear_combination f^3*(1-f)^2 * three

lemma sub_one (w : R) (hw : HasSubst w) : subst w (1:R) = (1:R) := by
  rw [← coe_substAlgHom hw,map_one]

theorem inverse (f : R) (hf : constantCoeff f = 0) (h1 : coeff 1 f = 1)
    (h : subst (W f) f = f^2) : P f = X := by
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr hf
  have h0 : constantCoeff g = 1 := by
    rw [hg,show (1:ℕ)=0+1 from rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff] at h1
    exact h1
  let J := g*(1-f)^2+1+X*g^2
  have hu : IsUnit J := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    simp [J,hf,h0]
    have h3 : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
    intro h2
    apply one_ne_zero (α:=K)
    linear_combination h3 - h2
  have hw : X^2 ∣ W f := by
    rw [W,hg]
    exact ⟨1+X*g^2,by ring⟩
  have he : X^2 ∣ P f-X := by
    have ht : X ∣ g*(1-f)^2-1 := X_dvd_iff.mpr (by simp [hf,h0])
    rw [P,hg,show X*g*(1-X*g)^2-X = X*(g*(1-f)^2-1) by rw [hg];ring,pow_two]
    exact mul_dvd_mul_left _ ht
  have hz : HasSubst (W f) := HasSubst.of_constantCoeff_zero' (by simp [W])
  apply sub_eq_zero.mp
  apply vanish _ _ J he hw hu
  have e : subst (W f) (P f) = P (f^2) := by
    rw [P,subst_mul hz,subst_pow hz,subst_sub hz,sub_one _ hz,h,P]
  rw [subst_sub hz,e,subst_X hz,cubic,W]
  unfold J P
  rw [hg]
  ring

/-- Truncated sum of Frobenius iterates. -/
def B (L : ℕ) : R := ∑ i ∈ range L, X^(3^i)

lemma B_zero (L : ℕ) : constantCoeff (B L) = 0 := by
  rw [B,map_sum]
  apply sum_eq_zero
  intro i _
  rw [map_pow,constantCoeff_X,zero_pow (by positivity)]

theorem telescope (L : ℕ) : B L - (B L)^3 = X - X^(3^L) := by
  induction L with
  | zero => simp [B]
  | succ L ih =>
    rw [show B (L+1) = B L + X^(3^L) from sum_range_succ _ _,pow_succ 3 L,pow_mul]
    linear_combination ih - (B L*X^(3^L)*(B L+X^(3^L)))*three

lemma cancel_P (u v : R) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (m : ℕ) (h : X^m ∣ P u-P v) : X^m ∣ u-v := by
  let L := 1-2*(u+v)+u^2+u*v+v^2
  have hl : IsUnit L := by simp [isUnit_iff_constantCoeff,L,hu,hv]
  rw [← hl.dvd_mul_right,show (u-v)*L=P u-P v by unfold L P;ring]
  exact h

theorem compare (f : R) (h0 : constantCoeff f = 0) (h : P f = X) (L : ℕ) :
    X^(3^L) ∣ expand 2 (by omega) f - (B L)^2 := by
  apply cancel_P
  · rw [constantCoeff_expand,h0]
  · rw [map_pow,B_zero,zero_pow (by omega)]
  · have e := congrArg (expand 2 (by omega)) h
    rw [P,map_mul,map_pow,map_sub,map_one,expand_X] at e
    have q : P ((B L)^2) = (X-X^(3^L))^2 := by
      rw [← telescope,P]; ring
    rw [q,P,e]
    exact ⟨2*X-X^(3^L),by ring⟩

theorem square_coeff (f : R) (h0 : constantCoeff f = 0) (h : P f = X)
    (n L : ℕ) (hl : 2*n < 3^L) :
    coeff n f = ∑ p ∈ (range L) ×ˢ (range L),
        (if 2*n = 3^p.1 + 3^p.2 then (1:K) else 0) := by
  have e := X_pow_dvd_iff.mp (compare f h0 h L) (2*n) hl
  rw [map_sub,coeff_expand_mul,sub_eq_zero] at e
  rw [e,B,pow_two,sum_mul,map_sum,sum_product]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [← pow_add,coeff_X_pow]

/-- The larger exponent is forced by the size of a sum of two powers. -/
lemma ordered {i j k l : ℕ} (h : i ≤ j) (g : k ≤ l)
    (e : 3^i + 3^j = 3^k + 3^l) : i=k ∧ j=l := by
  have bound (u v a b : ℕ) (hb : a ≤ b) (he : 3^u + 3^v = 3^a + 3^b) : v ≤ b := by
    by_contra! hv
    have r := Nat.pow_le_pow_right (by omega : 3>0) (show b+1 ≤ v by omega)
    have := Nat.pow_le_pow_right (by omega : 3>0) hb
    rw [pow_succ] at r
    have hp : 0 < 3^b := by positivity
    have lt : 3^a+3^b < (3:ℕ)^v := by omega
    exact (not_le.mpr lt) (he ▸ Nat.le_add_left (3^v) (3^u))
  have ej := le_antisymm (bound _ _ _ _ g e) (bound _ _ _ _ h e.symm)
  subst l
  exact ⟨(pow_right_strictMono₀ (by omega : 1 < (3:ℕ))).injective
    (Nat.add_right_cancel e),rfl⟩

lemma unordered {i j k l : ℕ} (h : i ≤ j) (e : 3^i + 3^j = 3^k + 3^l) :
    (k,l) = (i,j) ∨ (k,l) = (j,i) := by
  rcases le_total k l with g | g
  · obtain ⟨rfl,rfl⟩ := ordered h g e
    exact Or.inl rfl
  · rw [Nat.add_comm (3^k)] at e
    obtain ⟨rfl,rfl⟩ := ordered h g e
    exact Or.inr rfl

def single (n : ℕ) := ∃ i : ℕ, n = 3^i
def mixed (n : ℕ) := ∃ i j : ℕ, i < j ∧ 2*n = 3^i + 3^j

lemma ne12 : (1:K) ≠ 2 := by
  intro he
  apply one_ne_zero (α:=K)
  linear_combination -he

lemma ne20 : (2:K) ≠ 0 := by
  have h3 : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  intro h2
  apply one_ne_zero (α:=K)
  linear_combination h3-h2

lemma classify (f : R) (h0 : constantCoeff f = 0) (h : P f = X) (n : ℕ) :
    (coeff n f = 1 ↔ single n) ∧ (coeff n f = 2 ↔ mixed n) := by
  let L := 2*n+1
  have hl : 2*n < 3^L := lt_trans (Nat.lt_succ_self (2*n)) (Nat.lt_pow_self (by omega))
  have mem {i : ℕ} (h : 3^i ≤ 2*n) : i ∈ range L := by
    rw [mem_range]
    by_contra! e
    exact (not_le.mpr hl) ((Nat.pow_le_pow_right (by omega : 3>0) e).trans h)
  have hm (hs : single n) : coeff n f = 1 := by
    obtain ⟨i,hi⟩ := hs
    have he : 2*n = 3^i+3^i := by omega
    have hmi : i ∈ range L := mem (by omega)
    rw [square_coeff _ h0 h n L hl, sum_eq_single_of_mem (i,i)
      (mem_product.mpr ⟨hmi,hmi⟩)]
    · exact ite_eq_left he
    · rintro ⟨k,l⟩ _ hn
      apply ite_eq_right
      intro eq
      exact hn ((unordered (le_refl i) (he.symm.trans eq)).elim id id)
  have hx (hs : mixed n) : coeff n f = 2 := by
    obtain ⟨i,j,hij,he⟩ := hs
    have hmi : i ∈ range L := mem ((Nat.le_add_right _ _).trans he.ge)
    have hmj : j ∈ range L := mem ((Nat.le_add_left _ _).trans he.ge)
    have ne : (i,j) ≠ (j,i) := fun e => hij.ne (congrArg Prod.fst e)
    rw [square_coeff _ h0 h n L hl,sum_eq_add_of_mem (i,j) (j,i)
      (mem_product.mpr ⟨hmi,hmj⟩) (mem_product.mpr ⟨hmj,hmi⟩) ne]
    · dsimp only
      rw [ite_eq_left he,ite_eq_left (he.trans (Nat.add_comm _ _))]
      ring
    · rintro ⟨k,l⟩ _ ⟨e1,e2⟩
      apply ite_eq_right
      intro eq
      exact (unordered hij.le (he.symm.trans eq)).elim e1 e2
  have hz (hs : ¬single n) (ht : ¬mixed n) : coeff n f = 0 := by
    rw [square_coeff _ h0 h n L hl]
    apply sum_eq_zero
    rintro ⟨i,j⟩ _
    apply ite_eq_right
    intro eq
    change 2*n=3^i+3^j at eq
    rcases lt_trichotomy i j with e | e | e
    · exact ht ⟨i,j,e,eq⟩
    · subst j
      exact hs ⟨i,by omega⟩
    · exact ht ⟨j,i,e,eq.trans (Nat.add_comm _ _)⟩
  refine ⟨⟨fun he => ?_,hm⟩,⟨fun he => ?_,hx⟩⟩
  · by_contra hn
    have ht : ¬mixed n := fun ht => ne12 (he.symm.trans (hx ht))
    exact one_ne_zero (he.symm.trans (hz hn ht))
  · by_contra hn
    have ht : ¬single n := fun ht => ne12 ((hm ht).symm.trans he)
    exact ne20 (he.symm.trans (hz ht hn))

theorem A376226 (A : S) (h0 : constantCoeff A = 0) (h1 : coeff 1 A = 1)
    (h : relation A) (n : ℕ) :
    (coeff n A ≡ 1 [ZMOD 3] ↔ single n) ∧
    (coeff n A ≡ 2 [ZMOD 3] ↔ mixed n) := by
  have hz : constantCoeff (red A) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,red_coeff,coeff_zero_eq_constantCoeff,h0,Int.cast_zero]
  have hu : coeff 1 (red A) = 1 := by rw [red_coeff,h1,Int.cast_one]
  have E := inverse _ hz hu (simplified _ h h1)
  have H := classify _ hz E n
  rw [red_coeff] at H
  have e1 : ((coeff n A:ℤ):K) = 1 ↔ coeff n A ≡ 1 [ZMOD 3] := by
    simpa using ZMod.intCast_eq_intCast_iff (coeff n A) 1 3
  have e2 : ((coeff n A:ℤ):K) = 2 ↔ coeff n A ≡ 2 [ZMOD 3] := by
    simpa using ZMod.intCast_eq_intCast_iff (coeff n A) 2 3
  exact ⟨e1.symm.trans H.1,e2.symm.trans H.2⟩

#print axioms simplified
#print axioms vanish
#print axioms inverse
#print axioms telescope
#print axioms square_coeff
#print axioms A376226

end TernarySquare
end
