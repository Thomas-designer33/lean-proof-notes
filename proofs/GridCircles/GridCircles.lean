/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Distinct circles through triples on a 2 by n grid.
  Scott R. Shannon and N. J. A. Sloane, OEIS A384700.
  https://oeis.org/A384700
-/
module
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace GridCircles
open Finset
variable {n s t x y a b : ℕ}

/-- Twice the distance of a column from the common axis x = s/2. -/
def key (s x : ℕ) := (2*(x:ℤ) - s).natAbs

theorem same : key s x = key s y ↔ x=y ∨ x+y=s := by
  unfold key
  rw [Int.natAbs_eq_natAbs_iff]
  omega

def keys (n s : ℕ) := (range n).image (key s)

def pairs (n s : ℕ) :=
  ((range n).filter fun x => x ≤ s ∧ s < 2*x).image (key s)

theorem one : a ∈ keys n s ↔ ∃ x < n, key s x = a := by
  simp [keys]

theorem two : a ∈ pairs n s ↔
    ∃ x y : ℕ, x < y ∧ y < n ∧ key s x = a ∧ key s y = a := by
  simp only [pairs, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨y,⟨hy,h,hs⟩,e⟩
    exact ⟨s-y,y,by omega,hy, (same.mpr (Or.inr (by omega))).trans e,e⟩
  · rintro ⟨x,y,h,hy,hx,e⟩
    have := same.mp (hx.trans e.symm)
    exact ⟨y,⟨hy,by omega,by omega⟩,e⟩

theorem sub : pairs n s ⊆ keys n s := by
  intro k hk
  obtain ⟨x,y,_,hy,_,h⟩ := two.mp hk
  exact one.mpr ⟨y,hy,h⟩

/-- Arbitrary choices in the two rows, except when both are singletons. -/
def slice (n s : ℕ) : Finset (ℕ × ℕ) :=
  let K := keys n s
  let U := K \ pairs n s
  (K ×ˢ K) \ (U ×ˢ U)

theorem belongs : (a,b) ∈ slice n s ↔
    a ∈ keys n s ∧ b ∈ keys n s ∧ (a ∈ pairs n s ∨ b ∈ pairs n s) := by
  simp only [slice, mem_sdiff, mem_product]
  tauto

abbrev Code := (_ : ℕ) × (ℕ × ℕ)

def codes (n : ℕ) : Finset Code := (range (2*n-1)).sigma (slice n)

/-- Reflection of the columns changes s into 2(n-1)-s. -/
theorem mirror (h : s+t+2=2*n) : slice n s = slice n t := by
  have f (i : ℕ) (hi : i < n) : key s i = key t (n-1-i) := by
    unfold key
    rw [Int.natAbs_eq_natAbs_iff]
    omega
  have k : keys n s = keys n t := by
    ext a
    rw [one,one]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨n-1-i,by omega,(f i hi).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨n-1-i,by omega,by rw [f _ (by omega), show n-1-(n-1-i)=i by omega]⟩
  have p : pairs n s = pairs n t := by
    ext a
    rw [two,two]
    constructor
    · rintro ⟨i,j,hij,hj,ei,ej⟩
      exact ⟨n-1-j,n-1-i,by omega,by omega,(f j hj).symm.trans ej,
        (f i (by omega)).symm.trans ei⟩
    · rintro ⟨i,j,hij,hj,ei,ej⟩
      exact ⟨n-1-j,n-1-i,by omega,by omega,
        by rw [f _ (by omega), show n-1-(n-1-j)=j by omega,ej],
        by rw [f _ (by omega), show n-1-(n-1-i)=i by omega,ei]⟩
  unfold slice
  rw [k,p]

theorem key_card (h : s < n) : (keys n s).card = n-(s+1)/2 := by
  have e : keys n s = (Ico ((s+1)/2) n).image (key s) := by
    ext a
    rw [one, mem_image]
    simp only [mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨max i (s-i),⟨by omega,by omega⟩,same.mpr (by omega)⟩
    · rintro ⟨i,⟨_,hi⟩,e⟩
      exact ⟨i,hi,e⟩
  rw [e, card_image_of_injOn, Nat.card_Ico]
  intro i hi j hj eq
  simp only [mem_coe, mem_Ico] at hi hj
  have := same.mp eq
  omega

theorem pair_card (h : s < n) : (pairs n s).card = (s+1)/2 := by
  have e : ((range n).filter fun x => x ≤ s ∧ s < 2*x) = Ioc (s/2) s := by
    ext i
    simp only [mem_filter,mem_range,mem_Ioc]
    omega
  rw [pairs,e,card_image_of_injOn,Nat.card_Ioc]
  · omega
  intro i hi j hj eq
  simp only [mem_coe,mem_Ioc] at hi hj
  have := same.mp eq
  omega

def term (n s : ℕ) : ℤ :=
  let p : ℤ := ((s+1)/2 : ℕ)
  2*n*p - 3*p^2

theorem slice_card (h : s<n) : ((slice n s).card : ℤ) = term n s := by
  let K := keys n s
  let U := K \ pairs n s
  have u : U.card + (pairs n s).card = K.card := card_sdiff_add_card_eq_card sub
  have ku : U ⊆ K := sdiff_subset
  have e : (slice n s).card + (U ×ˢ U).card = (K ×ˢ K).card :=
    card_sdiff_add_card_eq_card (by
      intro z hz
      exact mem_product.mpr ⟨ku (mem_product.mp hz).1,ku (mem_product.mp hz).2⟩)
  rw [card_product,card_product] at e
  have k : (K.card : ℤ) = n - (((s+1)/2 : ℕ):ℤ) := by
    unfold K
    rw [key_card h]
    omega
  rw [pair_card h] at u
  have u' : (U.card : ℤ) = n - 2*(((s+1)/2 : ℕ):ℤ) := by omega
  have e' := congrArg (fun x : ℕ => (x:ℤ)) e
  simp only [Nat.cast_add,Nat.cast_mul,u',k] at e'
  unfold term
  linarith only [e']

/-- The two occurrences of each interior distance make the sum telescope. -/
theorem half (n m : ℕ) : ∑ s ∈ range (2*m), term n s =
    2*(n:ℤ)*m^2-2*(m:ℤ)^3-m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih]
    simp only [term,show (2*m+1)/2=m by omega,show (2*m+1+1)/2=m+1 by omega]
    push_cast
    ring

theorem total (n : ℕ) : ((codes (n+1)).card : ℤ) + term (n+1) n =
    2 * ∑ s ∈ range (n+1), term (n+1) s := by
  let g (s : ℕ) := ((slice (n+1) s).card : ℤ)
  have left : ∑ s ∈ range (n+1), g s = ∑ s ∈ range (n+1), term (n+1) s :=
    sum_congr rfl fun s hs => slice_card (mem_range.mp hs)
  have right : ∑ s ∈ range n, g (n+1+s) = ∑ s ∈ range n, g s := by
    rw [← sum_range_reflect g n]
    refine sum_congr rfl fun s hs => ?_
    have := mem_range.mp hs
    unfold g
    rw [mirror (s:=n+1+s) (t:=n-1-s) (by omega)]
  rw [codes,card_sigma,Nat.cast_sum,show 2*(n+1)-1=n+1+n by omega,sum_range_add]
  change (∑ s ∈ range (n+1), g s) + (∑ s ∈ range n, g (n+1+s)) + _ = _
  rw [right,←left, sum_range_succ]
  have last : g n = term (n+1) n := slice_card (by omega)
  rw [last]
  ring

/- The normalized circle is 4(x²+y²)=4Sx+(D−C+4)y+C.
   At y=0,1 it has constant terms C,D in 4x²−4Sx.
   The following correspondence works over every characteristic-zero domain. -/
section Equation
variable {R : Type*} [CommRing R] [CharZero R]

def hit (S C : R) (x : ℕ) : Prop := 4*(x:R)^2=4*S*x+C
def once (n : ℕ) (S C : R) : Prop := ∃ x < n, hit S C x
def twice (n : ℕ) (S C : R) : Prop :=
  ∃ x y : ℕ, x < y ∧ y < n ∧ hit S C x ∧ hit S C y

def throughThree (n : ℕ) (S C D : R) : Prop :=
  once n S C ∧ once n S D ∧ (twice n S C ∨ twice n S D)

def coeff (R : Type*) [CommRing R] (s a : ℕ) : R := (a:R)^2 - (s:R)^2

def equation (R : Type*) [CommRing R] (z : Code) : R × R × R :=
  (z.1,coeff R z.1 z.2.1,coeff R z.1 z.2.2)

theorem coeff_inj (s : ℕ) : Function.Injective (coeff R s) := by
  intro a b h
  have w : ((a^2:ℕ):R) = (b^2:ℕ) := by
    push_cast
    exact sub_left_inj.mp h
  have hw : a^2=b^2 := Nat.cast_injective (R:=R) w
  nlinarith

theorem equation_inj : Function.Injective (equation R) := by
  rintro ⟨s,a,b⟩ ⟨t,c,d⟩ h
  simp only [equation,Prod.mk.injEq] at h
  have : s=t := Nat.cast_injective h.1
  subst t
  obtain rfl := coeff_inj s h.2.1
  obtain rfl := coeff_inj s h.2.2
  rfl

omit [CharZero R] in
theorem coeff_key (s x : ℕ) : coeff R s (key s x) = 4*(x:R)^2 - 4*s*x := by
  have hh := congrArg (fun i : ℤ => (i:R)) (Int.natAbs_sq (2*(x:ℤ)-s))
  change ((((key s x:ℕ):ℤ)^2:ℤ):R) = (((2*(x:ℤ)-s)^2:ℤ):R) at hh
  unfold coeff
  push_cast at hh
  rw [hh]
  ring

omit [CharZero R] in
theorem hit_iff {C : R} : hit (s:R) C x ↔ coeff R s (key s x) = C := by
  rw [hit,coeff_key,sub_eq_iff_eq_add']

theorem once_iff : once n (s:R) (coeff R s a) ↔ a ∈ keys n s := by
  simp only [once,hit_iff,(coeff_inj (R:=R) s).eq_iff,one]

theorem twice_iff : twice n (s:R) (coeff R s a) ↔ a ∈ pairs n s := by
  simp only [twice,hit_iff,(coeff_inj (R:=R) s).eq_iff,two]

theorem axis [IsDomain R] {S C : R} (h : twice n S C) :
    ∃ s < 2*n-1, (s:R)=S := by
  obtain ⟨i,j,hij,hj,hi,hj'⟩ := h
  have ne : (i:R) - j ≠ 0 :=
    sub_ne_zero.mpr fun e => (ne_of_lt hij) (Nat.cast_injective e)
  have e : (4:R)*((i:R)-j)*((i:R)+j-S) = 0 := by
    unfold hit at hi hj'
    linear_combination hi - hj'
  refine ⟨i+j,by omega,?_⟩
  rw [Nat.cast_add]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) ne))

variable [DecidableEq R]
def circles (R : Type*) [CommRing R] [DecidableEq R] (n : ℕ) :=
  (codes n).image (equation R)

theorem circle_iff [IsDomain R] {S C D : R} :
    (S,C,D) ∈ circles R n ↔ throughThree n S C D := by
  rw [circles,mem_image]
  constructor
  · rintro ⟨⟨s,a,b⟩,hm,e⟩
    simp only [equation, Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl⟩
    rw [throughThree,once_iff,once_iff,twice_iff,twice_iff]
    exact belongs.mp (mem_sigma.mp hm).2
  · rintro h
    obtain ⟨s,hs,rfl⟩ := h.2.2.elim axis axis
    obtain ⟨x,_,hx⟩ := h.1
    obtain ⟨y,_,hy⟩ := h.2.1
    obtain rfl := hit_iff.mp hx
    obtain rfl := hit_iff.mp hy
    rw [throughThree,once_iff,once_iff,twice_iff,twice_iff] at h
    exact ⟨⟨s,key s x,key s y⟩,mem_sigma.mpr ⟨mem_range.mpr hs,belongs.mpr h⟩,rfl⟩

theorem count (R : Type*) [CommRing R] [CharZero R] [DecidableEq R]
    (n : ℕ) : (circles R n).card = (codes n).card :=
  card_image_of_injective _ equation_inj
end Equation


theorem shannon_sloane (R : Type*) [CommRing R] [CharZero R] [DecidableEq R]
    (n : ℕ) : 4*((circles R n).card:ℤ) + (n:ℤ)^2 + 4*n =
    2*(n:ℤ)^3 + 3*((n%2:ℕ):ℤ) := by
  rw [count]
  cases n with
  | zero => simp [codes]
  | succ n =>
    have h := total n
    obtain ⟨m, hm⟩ : ∃ m, n=2*m ∨ n=2*m+1 := ⟨n/2,by omega⟩
    rcases hm with rfl|rfl
    · rw [sum_range_succ,half] at h
      simp only [term,show (2*m+1)/2=m by omega] at h
      rw [show (2*m+1)%2=1 by omega]
      push_cast at h ⊢
      linarith only [h]
    · rw [show 2*m+1+1=2*(m+1) by omega,half] at h
      simp only [term,show (2*m+1+1)/2=m+1 by omega] at h
      rw [show (2*m+1+1)%2=0 by omega,show 2*m+1+1=2*(m+1) by omega]
      push_cast at h ⊢
      linarith only [h]

#print axioms circle_iff
#print axioms shannon_sloane
end GridCircles
