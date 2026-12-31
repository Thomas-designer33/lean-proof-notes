/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A289428 (P. Bala, 25 Dec 2019) and Table 2 of
  V. Pilaud and V. Pons, Permutrees, arXiv:1606.09643.
  We take factorial-Catalan numbers in the recursive description
  of Corollary 21 and Proposition 24. The two fork orientations
  have equal counts and each fork carries multiplicity two.
-/
module
public import ListFraction
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Finset PowerSeries
namespace ForkTotals
abbrev W := List Bool
abbrev R := PowerSeries ℚ

/-- A false letter is a unary node. A true letter has two orientations. -/
def total : ℕ → (W → ℚ) → ℚ
  | 0,F => F []
  | n+1,F => total n (fun w => F (false::w)) + 2*total n (fun w => F (true::w))

/-- Sum the possible choices of root in the suffix. -/
def roots (F : W → ℚ) (u : W) : W → ℚ
  | [] => 0
  | b::v => (if b then F u * F v else F (u++v)) + roots F (u++[b]) v

def Counts (F : W → ℚ) := F [] = 1 ∧ ∀ w, w ≠ [] → F w = roots F [] w
def pref (F : W → ℚ) (u : W) (n : ℕ) := total n (fun w => F (u++w))
def a (F : W → ℚ) (n : ℕ) := total n F

variable (F : W → ℚ)

lemma plus (n : ℕ) (f g : W → ℚ) :
    total n (fun w => f w + g w) = total n f + total n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [total,total,total,ih,ih]; ring

lemma scale (n : ℕ) (c : ℚ) (f : W → ℚ) :
    total n (fun w => c * f w) = c * total n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [total,total,ih,ih]; ring

lemma split (n : ℕ) (u : W) :
    pref F u (n+1) = pref F (u++[false]) n + 2*pref F (u++[true]) n := by
  simp only [pref,total,List.append_assoc,List.cons_append,List.nil_append]

lemma peel (n : ℕ) (u : W) : total (n+1) (roots F u) =
    pref F u n + 2*F u*a F n + total n (roots F (u++[false])) +
      2*total n (roots F (u++[true])) := by
  rw [total]
  simp only [roots,Bool.false_eq_true,↓reduceIte,plus,scale,pref,a]
  ring

theorem marked (n : ℕ) (u : W) : total (n+1) (roots F u) =
    (n+1:ℚ)*pref F u n + 2*∑ k ∈ range (n+1), pref F u k*a F (n-k) := by
  induction n generalizing u with
  | zero => simp [pref,total,roots,a]
  | succ n ih =>
    rw [peel,ih,ih,sum_range_succ' (fun k => pref F u k * a F (n.succ-k))]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,split,add_mul,sum_add_distrib,
      mul_assoc,← mul_sum]
    rw [Nat.succ_eq_add_one n,show pref F u 0 = F u by simp [pref,total]]
    push_cast
    ring

theorem recurrence (h : Counts F) (n : ℕ) : a F (n+1) =
    (n+1:ℚ)*a F n + 2*∑ k ∈ range (n+1), a F k*a F (n-k) := by
  have e : a F (n+1) = total (n+1) (roots F []) := by
    rw [a,total,total]
    simp only [h.2 (_::_) (List.cons_ne_nil _ _)]
  rw [e,marked]
  simp [pref,a]

def A := mk (a F)

theorem riccati (h : Counts F) : A F =
    1 + X*A F + X^2*derivative (A F) + 2*X*(A F)^2 := by
  ext n
  cases n with
  | zero => simp [A,a,total,h.1]
  | succ n =>
    rw [map_add,map_add,map_add,coeff_one,coeff_succ_X_mul,pow_two X,mul_assoc X X,
      coeff_succ_X_mul,mul_assoc (2:R) X, two_mul,map_add,coeff_succ_X_mul,
      pow_two,coeff_mul n (A F) (A F),Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (A F) * coeff j (A F))]
    have e : coeff n (X*derivative (A F)) = n*a F n := by
      cases n with
      | zero => simp
      | succ n => rw [coeff_succ_X_mul,coeff_derivative,A,coeff_mk];push_cast;ring
    rw [e]
    simp only [A,coeff_mk,Nat.succ_ne_zero,↓reduceIte,recurrence F h n]
    ring
def θ (B : R) := X*derivative B

lemma theta_coeff (B : R) (n : ℕ) : coeff n (θ B) = n * coeff n B := by
  cases n with
  | zero => simp [θ]
  | succ n =>
    rw [θ,coeff_succ_X_mul,coeff_derivative]
    push_cast
    ring

lemma product (U V : R) : θ (U*V) = θ U * V + U * θ V := by
  rw [θ,θ,θ,Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

lemma zeroProduct {U V : R} {n : ℕ} (h : ∀ k ≤ n, coeff k V = 0) :
    coeff n (U*V) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  have e := Finset.mem_antidiagonal.mp hp
  rw [h p.2 (by omega),mul_zero]

lemma unique {E V : R} (h : E = X*(V*E+θ E)) : E = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have e := congrArg (coeff n) h
    cases n with
    | zero => simpa using e
    | succ n =>
      rw [coeff_succ_X_mul,map_add,theta_coeff,zeroProduct (fun k hk => ih k (by omega)),
        ih n (by omega),mul_zero,add_zero] at e
      exact e

abbrev H := ListFraction.H (1:ℚ) 1
abbrev G := ListFraction.G (1:ℚ) 2

lemma twice (n : ℕ) : 2 * coeff n G = (n+2:ℚ)*coeff n H := by
  have h := Nat.choose_succ_right_eq (n+2) 1
  rw [Nat.choose_one_right,show n+2-1=n+1 by omega] at h
  unfold G H
  rw [ListFraction.G,ListFraction.H,coeff_mk,coeff_mk,Nat.choose_one_right,
    show 2+n=n+2 by omega]
  have k := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at k ⊢
  linear_combination ListFraction.P (1:ℚ) 2 n * k

lemma first : θ H = 2*(G-H) := by
  ext n
  rw [theta_coeff,two_mul,map_add,map_sub]
  linear_combination -twice n

lemma nextH (n : ℕ) : coeff (n+1) H = (n+2:ℚ)*(n+3)*ListFraction.P (1:ℚ) 2 n := by
  rw [H,ListFraction.H,coeff_mk,Nat.choose_one_right,ListFraction.back]
  push_cast
  ring

lemma second : G-H = X*(3*G+θ G) := by
  ext n
  cases n with
  | zero => simp [G,H,ListFraction.G,ListFraction.H,ListFraction.P]
  | succ n =>
    rw [map_sub,coeff_succ_X_mul,map_add,theta_coeff,show (3:R) = ((3:ℕ):R) by norm_num,
      coeff_natCast_mul]
    have h := twice n
    have k := twice (n+1)
    rw [nextH] at k
    rw [nextH]
    rw [H,ListFraction.H,coeff_mk,Nat.choose_one_right] at h
    push_cast at h k ⊢
    linear_combination (1/2:ℚ)*k - ((n+3)/2:ℚ)*h

theorem ratio (h : Counts F) : A F * H = G := by
  apply sub_eq_zero.mp
  apply unique (V:=3+2*A F)
  have e : θ (A F*H-G) = θ (A F)*H + A F*θ H - θ G := by
    rw [← product,θ,map_sub,mul_sub]
    rfl
  rw [e]
  have r : A F = 1 + X*A F + X*θ (A F) + 2*X*(A F)^2 := by
    rw [θ,← mul_assoc X X,← sq]
    exact riccati F h
  linear_combination H*r - second - X*A F*first

abbrev α := ListFraction.w (1:ℚ)
abbrev T (d : ℕ) := WallFraction.frac α d 4

theorem weights (j : ℕ) : α (4+2*j) = j+3 ∧ α (4+2*j+1) = j+3 := by
  rw [show 4+2*j=2*(j+2) by omega]
  have h := ListFraction.weights (1:ℚ) (j+2)
  rw [α,h.1,h.2]
  push_cast
  constructor <;> ring

theorem fraction (h : Counts F) (d : ℕ) :
    IsUnit (T d).2 ∧ X^(d+1) ∣ (T d).2*A F - (T d).1 := by
  constructor
  · simp [T,PowerSeries.isUnit_iff_constantCoeff,WallFraction.norm]
  have uh : IsUnit H := by simp [PowerSeries.isUnit_iff_constantCoeff,H,ListFraction.H,ListFraction.P]
  have e : (T d).2*G - (T d).1*H =
      X^(d+1)*C (∏ i ∈ range (d+1), α (4+i)) * ListFraction.f (1:ℚ) (4+d+2) :=
    WallFraction.residual α _ (ListFraction.ladder 1) d 4
  rw [← ratio F h,← mul_assoc,← sub_mul] at e
  apply (uh.dvd_mul_right).mp
  rw [e,mul_assoc]
  exact dvd_mul_right _ _

def primitive : R := mk fun n => 2^n * a F n / (n:ℚ)
def B := subst (primitive F) (PowerSeries.exp ℚ)

lemma pzero : constantCoeff (primitive F) = 0 := by
  simp [primitive]

lemma bzero : constantCoeff (B F) = 1 := by
  have e := constantCoeff_subst_of_constantCoeff_zero (pzero F) (PowerSeries.exp ℚ)
  rw [constantCoeff_exp,map_one] at e
  exact e

lemma thetaP (h : Counts F) : θ (primitive F) = rescale 2 (A F) - 1 := by
  ext n
  rw [theta_coeff,primitive,map_sub,coeff_rescale,A,coeff_mk,coeff_mk,coeff_one]
  by_cases hn : n=0
  · simp [hn,a,total,h.1]
  rw [ite_eq_right hn]
  have hp : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

lemma thetaB (h : Counts F) : θ (B F) = (rescale 2 (A F) - 1)*B F := by
  rw [← thetaP F h,B,θ,θ,derivative_subst (HasSubst.of_constantCoeff_zero (pzero F)),
    derivative_exp]
  ring

lemma thetaH (h : Counts F) : θ (rescale 2 H) = 2*(rescale 2 (A F)-1)*rescale 2 H := by
  have d : θ (rescale 2 H) = rescale 2 (θ H) := by
    ext n
    rw [theta_coeff,coeff_rescale,coeff_rescale,theta_coeff]
    ring
  rw [d,first,← ratio F h,map_mul,map_sub,map_mul,map_ofNat]
  ring

lemma uniqueTheta {E V : R} (h : θ E = V * E) (he : constantCoeff E = 0)
    (hv : constantCoeff V = 0) : E = 0 := by
  obtain ⟨U,rfl⟩ := X_dvd_iff.mpr hv
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply,he]
    | succ n =>
      have e := congrArg (coeff (n+1)) h
      rw [theta_coeff,mul_assoc,coeff_succ_X_mul,
        zeroProduct (fun k _ => ih k (by omega))] at e
      exact (mul_eq_zero.mp e).resolve_left (by positivity)

theorem square (h : Counts F) : B F ^ 2 = rescale 2 H := by
  apply sub_eq_zero.mp
  apply uniqueTheta (V:=2*(rescale 2 (A F)-1))
  · rw [pow_two,show ∀ u v : R, θ (u-v) = θ u - θ v from fun u v => by
        rw [θ,map_sub,mul_sub];rfl,product,thetaB F h,thetaH F h]
    ring
  · rw [map_sub,map_pow,bzero,← coeff_zero_eq_constantCoeff_apply,coeff_rescale]
    simp [H,ListFraction.H,ListFraction.P]
  · rw [map_mul,map_sub,map_one,← coeff_zero_eq_constantCoeff_apply (rescale 2 (A F)),coeff_rescale]
    simp [A,a,total,h.1]

lemma fourH (n : ℕ) (hn : n ≠ 0) : ∃ w : ℤ, coeff n (rescale 2 H) = 4*(w:ℚ) := by
  rw [coeff_rescale,H,ListFraction.H,coeff_mk,Nat.choose_one_right]
  obtain _|n := n
  · contradiction
  cases n with
  | zero =>
    refine ⟨3,?_⟩
    norm_num [ListFraction.P]
  | succ n =>
    refine ⟨2^n * (1+(n+2:ℤ)) * ∏ i ∈ range (n+2), (1+↑(2+i:ℕ):ℤ),?_⟩
    unfold ListFraction.P
    push_cast
    rw [pow_add]
    ring

lemma fourSum {ι : Type} (s : Finset ι) (g : ι → ℚ)
    (e : ∀ p ∈ s, ∃ z : ℤ, g p = 4*(z:ℚ)) : ∃ z : ℤ, ∑ p ∈ s, g p = 4*(z:ℚ) := by
  choose! z hz using e
  refine ⟨∑ i ∈ s, z i, ?_⟩
  rw [Int.cast_sum,mul_sum]
  exact sum_congr rfl hz

theorem evenCoefficients (h : Counts F) (n : ℕ) :
    ∃ z : ℤ, coeff n (B F-1) = 2*(z:ℚ) := by
  have zero : coeff 0 (B F-1) = 0 := by rw [coeff_zero_eq_constantCoeff_apply,map_sub,bzero,map_one,sub_self]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · exact ⟨0,by simp [hn,zero]⟩
    obtain ⟨w,hw⟩ := fourH n hn
    have e : ∃ z : ℤ, coeff n ((B F-1)*(B F-1)) = 4*(z:ℚ) := by
      rw [coeff_mul]
      apply fourSum
      intro p hp
      have s := Finset.mem_antidiagonal.mp hp
      by_cases hi : p.1 = 0
      · exact ⟨0, by rw [hi,zero];ring⟩
      by_cases hj : p.2 = 0
      · exact ⟨0, by rw [hj,zero];ring⟩
      obtain ⟨i,ei⟩ := ih p.1 (by omega)
      obtain ⟨j,ej⟩ := ih p.2 (by omega)
      refine ⟨i*j,?_⟩
      rw [ei,ej,Int.cast_mul]
      ring
    obtain ⟨v,hv⟩ := e
    have d : rescale 2 H = 1+(B F-1)+(B F-1)+(B F-1)*(B F-1) := by
      rw [← square F h];ring
    rw [d,map_add,map_add,map_add,coeff_one,ite_eq_right hn,hv] at hw
    refine ⟨w-v,?_⟩
    rw [Int.cast_sub]
    linear_combination (1/2:ℚ)*hw

theorem integrality (h : Counts F) (n : ℕ) : ∃ z : ℤ, coeff n (B F) = (z:ℚ) := by
  obtain ⟨z,hz⟩ := evenCoefficients F h n
  rw [map_sub,coeff_one] at hz
  refine ⟨2*z + if n=0 then 1 else 0,?_⟩
  push_cast
  linear_combination hz

#print axioms recurrence
#print axioms ratio
#print axioms weights
#print axioms fraction
#print axioms square
#print axioms evenCoefficients
#print axioms integrality

/-- Give the recurrence a concrete solution without any count oracle. -/
def level : ℕ → W → ℚ
  | 0,_ => 1
  | n+1,w => if w=[] then 1 else roots (level n) [] w

def count (w : W) := level w.length w

lemma congrRoots {U V : W → ℚ} (u v : W)
    (e : ∀ w : W, w.length < u.length+v.length → U w = V w) :
    roots U u v = roots V u v := by
  induction v generalizing u with
  | nil => rfl
  | cons b v ih =>
    simp only [List.length_cons] at e
    rw [roots,roots,e u (by omega),e v (by omega),e (u++v) (by simp)]
    rw [ih (u++[b]) (by
      intro w hw
      simp only [List.length_append,List.length_singleton] at hw
      exact e w (by omega))]

lemma stable (n m : ℕ) (w : W) (hn : w.length ≤ n) (hm : w.length ≤ m) :
    level n w = level m w := by
  induction n generalizing m w with
  | zero =>
    have hw : w=[] := List.length_eq_zero_iff.mp (by omega)
    subst w
    cases m <;> simp [level]
  | succ n ih =>
    cases m with
    | zero =>
      have hw : w=[] := List.length_eq_zero_iff.mp (by omega)
      rw [hw];simp [level]
    | succ m =>
      rw [level,level]
      congr 1
      apply congrRoots
      intro v hv
      simp at hv
      exact ih m v (by omega) (by omega)

theorem wellDefined : Counts count := by
  refine ⟨rfl, fun w hw => ?_⟩
  unfold count
  rw [stable w.length (w.length+1) w le_rfl (by omega),level,ite_eq_right hw]
  apply congrRoots
  intro v hv
  simp at hv
  exact stable w.length v.length v (by omega) le_rfl

theorem exponential (n : ℕ) : ∃ z : ℤ, coeff n (B count) = (z:ℚ) :=
  integrality count wellDefined n

#print axioms wellDefined
#print axioms exponential

end ForkTotals
end
