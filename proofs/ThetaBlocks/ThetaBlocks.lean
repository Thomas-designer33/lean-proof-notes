/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Two alternating square-power equations, A354651 and A355151.
  Odd squares contribute one copy of the unknown series times a unit.
  Frobenius, lifted by one squaring, controls the support of this unit.
-/
module
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace ThetaBlocks
open PowerSeries Finset
noncomputable section

abbrev Series := ℤ⟦X⟧

/-- Sum over the odd squares, after factoring out A. -/
def U (A : Series) (N : ℕ) :=
  1 + ∑ i ∈ range N, A^((2*i+3)^2-1)

/-- Sum over the even squares. -/
def V (A : Series) (N : ℕ) :=
  ∑ i ∈ range N, A^((2*i+2)^2)

/-- Positive terms at odd squares, negative at even squares.
All terms past the cutoff have degree greater than N when X divides A. -/
def theta (A : Series) (N : ℕ) := A*U A N - V A N

def Equation (A R : Series) :=
  X ∣ A ∧ ∀ N n : ℕ, n ≤ N → coeff n (theta A N) = coeff n R

theorem theta_next (A : Series) (N : ℕ) :
    theta A (N+1) = theta A N + (A^((2*N+3)^2) - A^((2*N+2)^2)) := by
  have he : A * A^((2*N+3)^2-1) = A^((2*N+3)^2) := by
    rw [← pow_succ',Nat.sub_add_cancel (show 0 < (2*N+3)^2 by positivity)]
  unfold theta U V
  rw [sum_range_succ,sum_range_succ]
  linear_combination he

variable {A R : Series}

theorem constU (ha : X ∣ A) (N : ℕ) : coeff 0 (U A N) = 1 := by
  have hc := X_dvd_iff.mp ha
  rw [coeff_zero_eq_constantCoeff_apply,U,map_add,map_one,map_sum]
  suffices h : (∑ i ∈ range N, constantCoeff (A^((2*i+3)^2-1))) = 0 by rw [h,add_zero]
  apply sum_eq_zero
  intro i hi
  rw [map_pow,hc,zero_pow (by
    have h : (2*i+3)^2 = 4*i^2+12*i+9 := by ring
    omega)]

abbrev modTwo := PowerSeries.map (Int.castRingHom (ZMod 2))

private theorem expand_sq (F : (ZMod 2)⟦X⟧) :
    expand 2 (by omega) F = F^2 := by
  simpa using FiniteField.PowerSeries.expand_card F

/-- Integer Frobenius with its error term kept explicitly. -/
private theorem split_sq (A : Series) :
    ∃ B : Series, A^2 = expand 2 (by omega) A + 2*B := by
  let E := A^2 - expand 2 (by omega) A
  have hz : modTwo E = 0 := by
    unfold modTwo E
    rw [map_sub,map_pow,PowerSeries.map_expand,expand_sq,sub_self]
  have hc (n : ℕ) : (2 : ℤ) ∣ coeff n E := by
    have he := congrArg (coeff n) hz
    unfold modTwo at he
    rw [coeff_map,map_zero] at he
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he
  choose b hb using hc
  have he : E = 2 * mk b := by
    ext n
    rw [coeff_ofNat_mul,coeff_mk,hb]
  exact ⟨mk b,by unfold E at he; rw [sub_eq_iff_eq_add'.mp he]⟩

private theorem split_four (A : Series) :
    ∃ B : Series, A^4 = expand 2 (by omega) (A^2) + 4*B := by
  obtain ⟨B,hB⟩ := split_sq A
  refine ⟨expand 2 (by omega) A * B + B^2,?_⟩
  rw [map_pow,show A^4 = (A^2)^2 by ring,hB]
  ring

private theorem split_eight (A : Series) :
    ∃ B : Series, A^8 = expand 4 (by omega) (A^2) + 4*B := by
  obtain ⟨B,hB⟩ := split_four A
  obtain ⟨D,hD⟩ := split_four (A^2)
  refine ⟨expand 2 (by omega) B+D,?_⟩
  rw [show A^8 = (A^2)^4 by ring,hD,show (A^2)^2 = A^4 by ring,hB,
    map_add,map_mul,map_ofNat,← expand_mul]
  ring

private theorem odd_factor (i : ℕ) : ∃ j, (2*i+3)^2-1 = j*8 := by
  induction i with
  | zero => exact ⟨1,rfl⟩
  | succ i ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨j+i+2,?_⟩
    have h : (2*(i+1)+3)^2 = (2*i+3)^2 + (i+2)*8 := by ring
    have h' : 0 < (2*i+3)^2 := by positivity
    omega

theorem usupport (A : Series) (N n : ℕ) (hn : n%4 ≠ 0) :
    (4 : ℤ) ∣ coeff n (U A N) := by
  rw [U,map_add,coeff_one,ite_eq_right (by omega),zero_add,map_sum]
  apply dvd_sum
  intro i _
  obtain ⟨j,hj⟩ := odd_factor i
  obtain ⟨B,hB⟩ := split_eight (A^j)
  rw [hj,pow_mul,hB,map_add,coeff_expand_of_not_dvd _ _ _ (by omega),
    zero_add,coeff_ofNat_mul]
  exact dvd_mul_right _ _

theorem vsupport (A : Series) (N n : ℕ) (hn : n%2 ≠ 0) :
    (4 : ℤ) ∣ coeff n (V A N) := by
  rw [V,map_sum]
  apply dvd_sum
  intro i _
  obtain ⟨B,hB⟩ := split_four (A^((i+1)^2))
  rw [show (2*i+2)^2 = (i+1)^2*4 by ring,pow_mul,hB,map_add,
    coeff_expand_of_not_dvd _ _ _ (by omega),zero_add,coeff_ofNat_mul]
  exact dvd_mul_right _ _

private theorem expand_four (F : (ZMod 2)⟦X⟧) :
    expand 4 (by omega) F = F^4 := by
  change expand (2*2) (by omega) F = F^4
  rw [expand_mul 2 (by omega) 2 (by omega),expand_sq,expand_sq]
  ring

private theorem vnext (A : Series) (N : ℕ) :
    V A (2*(N+1)+1) = V A (2*N+1) +
      (A^((2*N+2)^2))^4 + (A^((2*N+3)^2))^4 := by
  rw [show 2*(N+1)+1 = (2*N+1)+1+1 by omega]
  unfold V
  rw [sum_range_succ,sum_range_succ _ (2*N+1),← pow_mul,← pow_mul,
    show (2*(2*N+1)+2)^2 = (2*N+2)^2*4 by ring,
    show (2*(2*N+1+1)+2)^2 = (2*N+3)^2*4 by ring]


/-- Over the field with two elements the even terms are a scaled copy. -/
theorem even_copy (A : Series) (N : ℕ) :
    modTwo (V A (2*N+1)) = expand 4 (by omega) (modTwo (theta A N)) := by
  induction N with
  | zero => simp [theta,U,V,expand_four]
  | succ N ih =>
    rw [vnext,theta_next,map_add,map_add,ih,map_pow,map_pow,map_add _ (theta _ _),
      map_sub,map_add,map_sub,expand_four,expand_four,expand_four]
    simp only [map_pow]
    ext n
    simp only [map_add,map_sub,CharTwo.sub_eq_add]
    ac_rfl

/-- A series with constant term 1, supported on multiples of 4 modulo d,
can be cancelled in a single residue class, to any finite precision. -/
theorem cancel {d : ℤ} (F G : Series) (h0 : coeff 0 G = 1)
    (hs : ∀ i, i%4 ≠ 0 → d ∣ coeff i G) (n : ℕ)
    (h : ∀ i ≤ n, i%4 = n%4 → d ∣ coeff i (F*G)) : d ∣ coeff n F := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := h n le_rfl rfl
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j G),
      sum_range_succ,Nat.sub_self,h0,mul_one] at hn
    refine (dvd_add_right ?_).mp hn
    apply dvd_sum
    intro i hi
    have hi' := mem_range.mp hi
    by_cases hp : (n-i)%4 = 0
    · exact dvd_mul_of_dvd_left (ih i hi' (fun j hj hji => h j (by omega) (by omega))) _
    · exact dvd_mul_of_dvd_right (hs _ hp) _


/-- The written title of A354651 has a nonzero constant on the right.
This proves the need to use its formula (1), i.e. x/(1-x) in one-sided form. -/
theorem constant_zero (h : Equation A R) : coeff 0 R = 0 := by
  rw [← h.2 0 0 le_rfl]
  simpa [theta,U,V,coeff_zero_eq_constantCoeff_apply] using X_dvd_iff.mp h.1

def Uniform (R : Series) :=
  (∀ n : ℕ, 0 < n → (↑(coeff n R : ℤ) : ZMod 2) = 1) ∧
  ∀ k : ℕ, (4 : ℤ) ∣ coeff (4*k+3) R - coeff (4*k+1) R

theorem parity (h : Equation A R) (hr : Uniform R) (N i : ℕ) (hi : i ≤ N) :
    (↑(coeff i (A*U A (2*N+1)) : ℤ) : ZMod 2) = if 4 ∣ i then 0 else 1 := by
  have he := congrArg (coeff i) (even_copy A N)
  unfold modTwo at he
  rw [coeff_map,coeff_expand,coeff_map,h.2 N _ (by omega)] at he
  have hg : A * U A (2*N+1) = theta A (2*N+1) + V A (2*N+1) := by
    rw [theta,sub_add_cancel]
  rw [hg,map_add,h.2 _ _ (by omega),Int.cast_add]
  simp only [Int.coe_castRingHom] at he
  rw [he]
  by_cases hi0 : i = 0
  · subst i
    simp [constant_zero h]
  rw [hr.1 i (by omega)]
  split_ifs with hd
  · rw [hr.1 _ (by omega)]
    rw [← CharTwo.sub_eq_add,sub_self]
  · rw [add_zero]

theorem odd_congr (h : Equation A R) (N i : ℕ) (hi : i ≤ N) (ho : i%2 ≠ 0) :
    (4 : ℤ) ∣ coeff i (A*U A N) - coeff i R := by
  rw [← h.2 N i hi,theta,map_sub,sub_sub_cancel]
  exact vsupport A N i ho

theorem cancel_difference {d : ℤ} (F G : Series) (h0 : coeff 0 G = 1)
    (hs : ∀ i, i%4 ≠ 0 → d ∣ coeff i G) (n e : ℕ) (he : e ≤ n%4)
    (h : ∀ i ≤ n, i%4 = n%4 →
      d ∣ coeff i (F*G) - coeff (i-e) (F*G)) :
    d ∣ coeff n F - coeff (n-e) F := by
  have lift (i : ℕ) (hi : i%4 = n%4) : e ≤ i := by omega
  have hc : d ∣ coeff n (F-X^e*F) := by
    apply cancel _ G h0 hs
    intro i hle hi
    rw [sub_mul,mul_assoc (X^e),map_sub,coeff_X_pow_mul',ite_eq_left (lift i hi)]
    exact h i hle hi
  rwa [map_sub,coeff_X_pow_mul',ite_eq_left (lift n rfl)] at hc

/-- The three conjectures, with the zero constant included. -/
def Blocks (A : Series) :=
  ∀ k : ℕ, (2 : ℤ) ∣ coeff (4*k) A ∧
    coeff (4*k+1) A ≡ coeff (4*k+2) A [ZMOD 2] ∧
    coeff (4*k+2) A ≡ coeff (4*k+3) A [ZMOD 2] ∧
    coeff (4*k+1) A ≡ coeff (4*k+3) A [ZMOD 4]

theorem blocks (h : Equation A R) (hr : Uniform R) : Blocks A := by
  intro k
  let N := 4*k+3
  let G := U A (2*N+1)
  have h0 : coeff 0 G = 1 := constU h.1 _
  have hs : ∀ i, i%4 ≠ 0 → (4 : ℤ) ∣ coeff i G := usupport _ _
  have hs' (i : ℕ) (hi : i%4 ≠ 0) : (2 : ℤ) ∣ coeff i G :=
    dvd_trans (by norm_num : (2 : ℤ) ∣ 4) (hs i hi)
  have hpair (n : ℕ) (hle : n ≤ N) (hrn : 2 ≤ n%4) :
      coeff (n-1) A ≡ coeff n A [ZMOD 2] := by
    apply Int.modEq_iff_dvd.mpr
    apply cancel_difference _ G h0 hs' n 1 (by omega)
    intro i hi he
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp
    unfold G
    rw [parity h hr N _ (by omega),parity h hr N _ (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega)]
  refine ⟨?_,hpair (4*k+2) (by unfold N; omega) (by omega),
    hpair (4*k+3) le_rfl (by omega),Int.modEq_iff_dvd.mpr ?_⟩
  · apply cancel _ G h0 hs'
    intro i hi he
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    unfold G
    rw [parity h hr N _ (by unfold N; omega),ite_eq_left (by omega)]
  · apply cancel_difference _ G h0 hs N 2 (by unfold N; omega)
    intro i hi he
    have ht : i%4 = 3 := by unfold N at he; omega
    have h₁ := odd_congr h (2*N+1) i (by omega) (by omega)
    have h₂ := odd_congr h (2*N+1) (i-2) (by omega) (by omega)
    have h₃ := hr.2 (i/4)
    rw [show 4*(i/4)+3=i by omega,show 4*(i/4)+1=i-2 by omega] at h₃
    unfold G
    omega

/-! Existence and uniqueness over the integers. -/

def tail (A : Series) (N : ℕ) := theta A N - A

private theorem improve (A B : Series) (ha : X ∣ A) (hb : X ∣ B) (n e : ℕ)
    (he : 2 ≤ e) (h : X^n ∣ A-B) : X^(n+1) ∣ A^e-B^e := by
  obtain ⟨p,rfl⟩ : ∃ p, e = (p+1)+1 := ⟨e-2,by omega⟩
  rw [pow_succ,pow_succ _ (p+1),pow_succ _ (p+1),
    show A^(p+1)*A - B^(p+1)*B =
      (A^(p+1)-B^(p+1))*A + (A-B)*B^(p+1) by ring]
  exact dvd_add (mul_dvd_mul (h.trans (sub_dvd_pow_sub_pow _ _ _)) ha)
    (mul_dvd_mul h (hb.trans (dvd_pow_self _ (by omega))))

theorem tail_congr {B : Series} (ha : X ∣ A) (hb : X ∣ B)
    (n N : ℕ) (h : X^n ∣ A-B) : coeff n (tail A N) = coeff n (tail B N) := by
  have hh (e : ℕ) (he : 2 ≤ e) : coeff n (A^e) = coeff n (B^e) := by
    have hp := X_pow_dvd_iff.mp (improve A B ha hb n e he h) n (by omega)
    rwa [map_sub,sub_eq_zero] at hp
  induction N with
  | zero => simp [tail,theta,U,V]
  | succ N ih =>
    have hl : (2*N+3)^2 = 4*N^2+12*N+9 := by ring
    have hr : (2*N+2)^2 = 4*N^2+8*N+4 := by ring
    unfold tail at *
    rw [theta_next,theta_next,add_sub_right_comm,add_sub_right_comm _ _ B,
      map_add,map_add,ih,map_sub,map_sub,map_sub,hh _ (by omega),hh _ (by omega)]

theorem stable (ha : X ∣ A) (n N : ℕ) (h : n ≤ N) :
    coeff n (theta A N) = coeff n (theta A n) := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hn ih =>
    have hv (e : ℕ) (he : n < e) : coeff n (A^e) = 0 :=
      X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd ha e) n he
    have hl : (2*N+3)^2 = 4*N^2+12*N+9 := by ring
    have hr : (2*N+2)^2 = 4*N^2+8*N+4 := by ring
    rw [theta_next,map_add,map_sub,hv _ (by omega),hv _ (by omega),
      sub_self,add_zero,ih]

def solve (R : Series) : Series :=
  mk fun n => Nat.strongRecOn (motive := fun _ => ℤ) n fun m recs =>
    coeff m R - coeff m (tail (mk fun i => if h : i < m then recs i h else 0) m)

theorem solve_coeff (R : Series) (n : ℕ) :
    coeff n (solve R) = coeff n R - coeff n
      (tail (mk fun i => if i < n then coeff i (solve R) else 0) n) := by
  unfold solve
  simp only [coeff_mk]
  rw [Nat.strongRecOn_eq]
  simp

theorem solution (h : coeff 0 R = 0) : Equation (solve R) R := by
  have hzero : coeff 0 (solve R) = 0 := by
    rw [solve_coeff]
    simp [tail,theta,U,V,h]
  have ha := X_dvd_iff.mpr (by rwa [← coeff_zero_eq_constantCoeff_apply] :
      constantCoeff (solve R) = 0)
  refine ⟨ha,?_⟩
  intro N n hN
  let P : Series := mk fun i => if i < n then coeff i (solve R) else 0
  have hp : X ∣ P := by
    rw [X_dvd_iff,← coeff_zero_eq_constantCoeff_apply]
    simp [P,hzero]
  have hh : X^n ∣ solve R - P := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub,show coeff i P = _ from coeff_mk _ _,ite_eq_left hi,sub_self]
  have hx := tail_congr ha hp n n hh
  have hs : coeff n (solve R) = coeff n R - coeff n (tail P n) := solve_coeff _ _
  rw [← hx,tail,map_sub] at hs
  rw [stable ha n N hN]
  omega

theorem unique {B : Series} (ha : Equation A R) (hb : Equation B R) : A = B := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hh : X^n ∣ A-B := by
      rw [X_pow_dvd_iff]
      intro i hi
      rw [map_sub,ih _ hi,sub_self]
    have hx := tail_congr ha.1 hb.1 n n hh
    rw [tail,tail,map_sub,map_sub,ha.2 n n le_rfl,hb.2 n n le_rfl] at hx
    exact sub_right_injective hx

/-- x/(1-s*x), with s=1 in A354651 and s=-1 in A355151. -/
def rhs (s : ℤ) : Series := mk fun n => if n=0 then 0 else s^(n-1)

theorem geometric (s : ℤ) : (1-C s*X)*rhs s = X := by
  rw [sub_mul,one_mul,mul_assoc]
  ext n
  rw [map_sub,coeff_C_mul,← pow_one (X : Series),coeff_X_pow_mul',coeff_X_pow]
  cases n with
  | zero => simp [rhs]
  | succ n =>
    rw [ite_eq_left (by omega),Nat.succ_sub_one]
    cases n with
    | zero => simp [rhs]
    | succ n => simp [rhs,pow_succ']

/-- Restore the factor of 2 from positive and negative indices.
The two numerators are 1-3X and 1-X respectively. -/
theorem bilateral (s : ℤ) :
    (1-C s*X)*(1-2*rhs s) = 1-(C s+2)*X := by
  linear_combination -2 * geometric s

theorem uniform_rhs {s : ℤ} (hs : s^2 = 1) : Uniform (rhs s) := by
  constructor
  · intro n hn
    have hcast : (s : ZMod 2) = 1 := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl
      · rw [Int.cast_one]
      · rw [Int.cast_neg,Int.cast_one,CharTwo.neg_eq]
    simp [rhs,hn.ne',hcast]
  · intro k
    simp [rhs,pow_add,hs]

theorem thetaBlocks (s : ℤ) (hs : s^2 = 1) :
    (∃! A, Equation A (rhs s)) ∧ ∀ A, Equation A (rhs s) → Blocks A :=
  ⟨⟨solve (rhs s),solution (by simp [rhs]),fun _ h =>
    unique h (solution (by simp [rhs]))⟩,fun _ h => blocks h (uniform_rhs hs)⟩

theorem A354651 : Equation (solve (rhs 1)) (rhs 1) ∧ Blocks (solve (rhs 1)) := by
  have H := solution (R := rhs 1) (by simp [rhs])
  exact ⟨H,blocks H (uniform_rhs (by norm_num))⟩

theorem A355151 : Equation (solve (rhs (-1))) (rhs (-1)) ∧ Blocks (solve (rhs (-1))) := by
  have H := solution (R := rhs (-1)) (by simp [rhs])
  exact ⟨H,blocks H (uniform_rhs (by norm_num))⟩

#print axioms constant_zero
#print axioms geometric
#print axioms bilateral
#print axioms blocks
#print axioms solution
#print axioms unique
#print axioms thetaBlocks
#print axioms A354651
#print axioms A355151

end
end ThetaBlocks
end
