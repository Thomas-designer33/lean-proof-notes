/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A372646, a question of John Tyler Rascoe.
  Encode the parts by their adjacent signs, with minimum fixed at one.
-/
module
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace OneStepCompositions
noncomputable section
open Finset

variable {m : ℕ}

/-- Positive compositions of arbitrary total, with m+1 parts,
    containing a one, and with every adjacent difference equal to ±1. -/
abbrev Column (m : ℕ) := {f : Fin (m+1) → ℤ //
  (∀ i, 1 ≤ f i) ∧ (∃ i, f i = 1) ∧
  ∀ i : Fin m, f i.succ = f i.castSucc+1 ∨ f i.succ = f i.castSucc-1}

def signs (x : Column m) : Fin m → Bool :=
  fun i => if x.val i.castSucc < x.val i.succ then true else false

def delta (w : Fin m → Bool) (i : Fin m) : ℤ := if w i then 1 else -1

theorem step (x : Column m) (i : Fin m) :
    x.val i.succ = x.val i.castSucc + delta (signs x) i := by
  have h := x.property.2.2 i
  by_cases hs : x.val i.castSucc < x.val i.succ <;> simp [signs,delta,hs] <;> omega

/-- Prescribed steps determine all heights up to an additive constant. -/
theorem unique_shift (x y : Column m) (h : signs x = signs y) (i : Fin (m+1)) :
    x.val i - y.val i = x.val 0 - y.val 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [step x i,step y i,h]; omega

theorem signs_injective : Function.Injective (@signs m) := by
  intro x y he
  obtain ⟨i,hi⟩ := x.property.2.1
  obtain ⟨j,hj⟩ := y.property.2.1
  have h1 := unique_shift x y he i
  have h2 := unique_shift x y he j
  have h3 := x.property.1 j
  have h4 := y.property.1 i
  apply Subtype.ext
  funext t
  have := unique_shift x y he t
  omega

def height (w : Fin m → Bool) (t : Fin (m+1)) : ℤ :=
  ∑ i ∈ range t.val, if h : i < m then delta w ⟨i,h⟩ else 0

theorem height_step (w : Fin m → Bool) (i : Fin m) :
    height w i.succ = height w i.castSucc + delta w i := by
  simp only [height,Fin.val_succ,Fin.val_castSucc,sum_range_succ,dite_eq_left i.isLt]


/-- Translate the lowest vertex to height one. -/
def bottom (w : Fin m → Bool) : Fin (m+1) :=
  (univ.exists_min_image (height w) univ_nonempty).choose

def recover (w : Fin m → Bool) : Column m := by
  let f := fun i => height w i - height w (bottom w) + 1
  refine ⟨f,?_,⟨bottom w,by simp [f]⟩,?_⟩
  · intro i
    have h : height w (bottom w) ≤ height w i :=
      (univ.exists_min_image (height w) univ_nonempty).choose_spec.2 i (mem_univ i)
    unfold f
    omega
  · intro i
    unfold f
    rw [height_step]
    unfold delta
    split <;> omega

@[simp] theorem recover_signs (w : Fin m → Bool) : signs (recover w) = w := by
  funext i
  unfold signs
  change (if height w i.castSucc - height w (bottom w) + 1 <
      height w i.succ - height w (bottom w) + 1 then true else false) = w i
  rw [height_step]
  cases hi : w i <;> simp [delta,hi]

def word (m : ℕ) : Column m ≃ (Fin m → Bool) where
  toFun := signs
  invFun := recover
  left_inv x := signs_injective (recover_signs (signs x))
  right_inv := recover_signs

/-- A positive step places a cut between the corresponding adjacent units. -/
def cuts (m : ℕ) : (Fin m → Bool) ≃ Finset (Fin m) where
  toFun w := univ.filter fun i => w i = true
  invFun s i := if i ∈ s then true else false
  left_inv w := by funext i; simp
  right_inv s := by ext i; simp

def fromSigns (m : ℕ) : (Fin m → Bool) ≃ Composition (m+1) :=
  (cuts m).trans ((compositionEquiv (m+1)).trans (compositionAsSetEquiv (m+1))).symm

/-- The corrected statement uses compositions of the number of parts. -/
def corrected (m : ℕ) : Column m ≃ Composition (m+1) :=
  (word m).trans (fromSigns m)

/-- Reserving the first direction leaves a composition of one less. -/
def splitFirst (m : ℕ) : Column (m+1) ≃ Bool × Composition (m+1) :=
  (word (m+1)).trans ((Fin.consEquiv (n := m) (fun _ => Bool)).symm.trans
    (Equiv.prodCongr (Equiv.refl Bool) (fromSigns m)))

instance columnFintype (m : ℕ) : Fintype (Column m) :=
  Fintype.ofEquiv _ (corrected m).symm

theorem column_card (m : ℕ) : Fintype.card (Column m) = 2^m := by
  rw [Fintype.card_congr (corrected m),composition_card,Nat.add_sub_cancel]

theorem twice (m : ℕ) :
    Fintype.card (Column (m+1)) = 2 * Fintype.card (Composition (m+1)) := by
  rw [Fintype.card_congr (splitFirst m),Fintype.card_prod,Fintype.card_bool]

theorem no_equiv (m : ℕ) : ¬ Nonempty (Column (m+1) ≃ Composition (m+1)) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e
  have hp : 0 < Fintype.card (Composition (m+1)) := by
    rw [composition_card]
    exact pow_pos (by norm_num) _
  rw [twice] at h
  omega

def weight (x : Column m) := ∑ i, x.val i

/-- Pointwise highest and lowest possible parts when part j is one. -/
def high (j i : Fin (m+1)) : ℤ := 1 + |(i.val : ℤ)-j.val|
def low (j i : Fin (m+1)) : ℤ := 1 + ((i.val : ℤ)-j.val)%2

def roof (j : Fin (m+1)) : Column m := by
  refine ⟨high j,?_,⟨j,by simp [high]⟩,?_⟩
  · intro i
    exact le_add_of_nonneg_right (abs_nonneg _)
  · intro i
    simp only [high, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,Nat.cast_one]
    by_cases h : (i.val : ℤ) < j.val
    · rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]; omega

theorem lipschitz (x : Column m) (i j : Fin (m+1)) (h : i ≤ j) :
    x.val j ≤ x.val i + (j.val : ℤ)-i.val ∧
    x.val i ≤ x.val j + (j.val : ℤ)-i.val := by
  induction j using Fin.induction with
  | zero =>
    have hi : i = 0 := le_antisymm h (Fin.zero_le i)
    subst i
    simp
  | succ j ih =>
    by_cases he : i = j.succ
    · subst i; omega
    have hlt := lt_of_le_of_ne h he
    rw [Fin.lt_def,Fin.val_succ] at hlt
    have := ih (show i ≤ j.castSucc by rw [Fin.le_def,Fin.val_castSucc]; omega)
    have hs := x.property.2.2 j
    simp only [Fin.val_succ,Fin.val_castSucc] at *
    omega

theorem parity (x : Column m) (i : Fin (m+1)) :
    (x.val i - i.val)%2 = x.val 0%2 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hs := x.property.2.2 i
    simp only [Fin.val_castSucc,Fin.val_succ] at *
    omega

theorem envelopes (x : Column m) {j : Fin (m+1)} (hj : x.val j = 1) (i : Fin (m+1)) :
    low j i ≤ x.val i ∧ x.val i ≤ high j i ∧ 2 ∣ x.val i - low j i := by
  have hi := x.property.1 i
  have h1 := parity x i
  have h2 := parity x j
  unfold low high
  rcases le_total i j with h|h
  · have := lipschitz x i j h
    rw [abs_of_nonpos (by omega)]
    omega
  · have := lipschitz x j i h
    rw [abs_of_nonneg (by omega)]
    omega


def floorSum (j : Fin (m+1)) := ∑ i, low j i
def roofSum (j : Fin (m+1)) := ∑ i, high j i

theorem weight_bounds (x : Column m) {j : Fin (m+1)} (hj : x.val j = 1) :
    floorSum j ≤ weight x ∧ weight x ≤ roofSum j ∧ 2 ∣ weight x - floorSum j := by
  refine ⟨sum_le_sum fun i _ => (envelopes x hj i).1,
    sum_le_sum fun i _ => (envelopes x hj i).2.1,?_⟩
  unfold weight floorSum
  rw [← sum_sub_distrib]
  exact dvd_sum fun i _ => (envelopes x hj i).2.2

/-- Lower any global maximum by two. Its neighbors are exactly one
    unit below it. The same argument works at either endpoint. -/
theorem lower_peak (x : Column m) {j : Fin (m+1)} (hj : x.val j = 1)
    (h : floorSum j < weight x) :
    ∃ y : Column m, y.val j = 1 ∧ weight y = weight x - 2 := by
  obtain ⟨i,_,hi⟩ := exists_lt_of_sum_lt (show ∑ t, low j t < ∑ t, x.val t from h)
  obtain ⟨p,_,hp⟩ := univ.exists_max_image x.val univ_nonempty
  have ht := hp i (mem_univ i)
  have hd := (envelopes x hj i).2.2
  have h3 : 3 ≤ x.val p := by unfold low at hi hd; omega
  let f := fun t => x.val t - if t = p then 2 else 0
  have hj' : f j = 1 := by
    have hn : j ≠ p := by intro he; rw [he] at hj; omega
    simp [f,hn,hj]
  have hpos (t) : 1 ≤ f t := by
    have := x.property.1 t
    unfold f
    split
    · subst t; omega
    · omega
  have hstep (t : Fin m) : f t.succ = f t.castSucc+1 ∨ f t.succ = f t.castSucc-1 := by
    have ha := hp t.succ (mem_univ _)
    have hb := hp t.castSucc (mem_univ _)
    have hc := x.property.2.2 t
    unfold f
    by_cases h1 : t.succ = p
    · have h2 : t.castSucc ≠ p := by intro he; rw [h1,he] at hc; omega
      rw [h1] at hc
      rw [ite_eq_left h1,ite_eq_right h2,h1]
      omega
    · rw [ite_eq_right h1]
      by_cases h2 : t.castSucc = p
      · rw [h2] at hc
        rw [ite_eq_left h2,h2]
        omega
      · rw [ite_eq_right h2]
        omega
  refine ⟨⟨f,hpos,⟨j,hj'⟩,hstep⟩,hj',?_⟩
  change (∑ t, f t) = (∑ t, x.val t) - 2
  simp only [f,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]

theorem descend {j : Fin (m+1)} (q : ℕ) (x : Column m) (hj : x.val j = 1)
    (h : floorSum j ≤ weight x - 2*q) :
    ∃ y : Column m, y.val j = 1 ∧ weight y = weight x - 2*q := by
  induction q generalizing x with
  | zero => exact ⟨x,hj,by simp⟩
  | succ q ih =>
    obtain ⟨y,hy,he⟩ := lower_peak x hj (by omega)
    obtain ⟨z,hz,hz'⟩ := ih y hy (by omega)
    exact ⟨z,hz,by omega⟩

/-- At a prescribed position of a one, the attainable weights form
    a complete arithmetic progression of difference two. -/
theorem fixed_support (j : Fin (m+1)) (n : ℤ) :
    (∃ x : Column m, x.val j = 1 ∧ weight x = n) ↔
    floorSum j ≤ n ∧ n ≤ roofSum j ∧ 2 ∣ n-floorSum j := by
  constructor
  · rintro ⟨x,hj,rfl⟩
    exact weight_bounds x hj
  · rintro ⟨hl,hu,hp⟩
    have hj : (roof j).val j = 1 := by change high j j = 1; simp [high]
    have hp' := (weight_bounds (roof j) hj).2.2
    change 2 ∣ roofSum j - floorSum j at hp'
    let q := (roofSum j-n).toNat/2
    have he : weight (roof j) - 2*q = n := by
      change roofSum j - 2*q = n
      unfold q
      omega
    rw [← he]
    exact descend q (roof j) hj (by omega)

/-- Discrete summation with a potential indexed by the vertex position. -/
theorem telescope {k : ℕ} (f : Fin k → ℤ) (g : ℕ → ℤ)
    (h : ∀ i : Fin k, f i = g (i.val+1) - g i.val) :
    ∑ i, f i = g k - g 0 := by
  rw [sum_fin_eq_sum_range]
  calc
    _ = ∑ i ∈ range k, (g (i+1) - g i) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [dite_eq_left hi']
      exact h ⟨i,hi'⟩
    _ = _ := sum_range_sub g k

theorem floor_formula (j : Fin (m+1)) :
    floorSum j = (m:ℤ)+1 + ((m:ℤ)+1+(j.val:ℤ)%2)/2 := by
  let g (t : ℕ) := (t:ℤ) + ((t:ℤ)+(j.val:ℤ)%2)/2
  have h (i : Fin (m+1)) : low j i = g (i.val+1) - g i.val := by
    unfold g low
    omega
  unfold floorSum
  rw [telescope _ _ h]
  unfold g
  omega

theorem roof_formula (j : Fin (m+1)) :
    2*roofSum j = ((m : ℤ)+1)*(m+2) - 2*j.val*((m : ℤ)-j.val) := by
  let g (t : ℕ) := 2*(t:ℤ) + if t ≤ j.val then
    -((j.val:ℤ)-t)*(j.val-t+1) else ((t:ℤ)-j.val)*(t-j.val-1)
  have h (i : Fin (m+1)) : 2*high j i = g (i.val+1) - g i.val := by
    unfold high g
    push_cast
    by_cases hi : i.val < j.val
    · rw [abs_of_nonpos (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
      ring
    · rw [abs_of_nonneg (by omega),ite_eq_right (by omega)]
      split
      · have he : i.val = j.val := by omega
        rw [he]
        ring
      · ring
  unfold roofSum
  rw [mul_sum,telescope _ _ h]
  unfold g
  rw [ite_eq_right (by omega),ite_eq_left (Nat.zero_le _)]
  push_cast
  ring

/-- The first band starts at the sum of 1,2,1,2,... . The second
    band is needed only for odd lengths and starts one unit higher. -/
def band (k n d : ℤ) : Prop :=
  k+(k+d)/2 ≤ n ∧ 2*n ≤ k*(k+1)-2*d*(k-2) ∧ 2 ∣ n-(k+(k+d)/2)

theorem support (n : ℤ) :
    (∃ x : Column m, weight x = n) ↔
    band ((m:ℤ)+1) n 0 ∨ (2 ≤ m ∧ m%2 = 0 ∧ band ((m:ℤ)+1) n 1) := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨j,hj⟩ := x.property.2.1
    obtain ⟨h1,h2,h3⟩ := weight_bounds x hj
    rw [floor_formula] at h1 h3
    have hh := roof_formula j
    have hu : 2*weight x ≤ ((m:ℤ)+1)*(m+2) - 2*j.val*((m:ℤ)-j.val) := by omega
    by_cases he : m%2 = 0 ∧ j.val%2 = 1
    · have hl : 1 ≤ (j.val:ℤ) := by omega
      have ht : (j.val:ℤ)+1 ≤ m := by omega
      refine Or.inr ⟨by omega,he.1,by omega,?_,by omega⟩
      nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)]
    · left
      have hn := mul_nonneg (Int.natCast_nonneg j.val) (show 0 ≤ (m:ℤ)-j.val by omega)
      exact ⟨by omega,by linarith only [hu,hn],by omega⟩
  · rintro (⟨h1,h2,h3⟩|⟨hm,_,h1,h2,h3⟩)
    · have he : 2*roofSum (0 : Fin (m+1)) = ((m:ℤ)+1)*(m+2) := by
        simpa using roof_formula (0 : Fin (m+1))
      obtain ⟨x,_,hw⟩ := (fixed_support (0 : Fin (m+1)) n).mpr (by
        rw [floor_formula,Fin.val_zero]
        exact ⟨by omega,by linarith only [h2,he],by omega⟩)
      exact ⟨x,hw⟩
    · let j : Fin (m+1) := ⟨1,by omega⟩
      have hj : j.val = 1 := rfl
      have he := roof_formula j
      rw [hj,Nat.cast_one] at he
      obtain ⟨x,_,hw⟩ := (fixed_support j n).mpr (by
        rw [floor_formula,hj]
        exact ⟨by omega,by linarith only [he,h2],by omega⟩)
      exact ⟨x,hw⟩

/-- Count the weight-n part of the column. -/
def entry (n : ℤ) (m : ℕ) : ℕ := (univ.filter fun x : Column m => weight x = n).card

theorem entry_pos (n : ℤ) (m : ℕ) :
    0 < entry n m ↔
    band ((m:ℤ)+1) n 0 ∨ (2 ≤ m ∧ m%2 = 0 ∧ band ((m:ℤ)+1) n 1) := by
  rw [← support]
  simp [entry,card_pos,Finset.Nonempty]

theorem one_part : Nonempty (Column 0 ≃ Composition 0) := by
  apply Fintype.card_eq.mp
  rw [column_card,composition_card]

theorem rascoe (m : ℕ) : Nonempty (Column m ≃ Composition m) ↔ m = 0 := by
  constructor
  · intro h
    by_contra h0
    exact no_equiv (m-1) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)])
  · rintro rfl
    exact one_part

/-- Sum over the possible totals in the entire column. -/
theorem column_sum (m : ℕ) :
    ∑ n ∈ Icc (3*((m:ℤ)+1)/2) (((m:ℤ)+1)*(m+2)/2), entry n m = 2^m := by
  rw [← column_card m,← card_univ]
  symm
  apply card_eq_sum_card_fiberwise (f := fun x : Column m => weight x)
  intro x _
  obtain ⟨j,hj⟩ := x.property.2.1
  obtain ⟨hl,hu,_⟩ := weight_bounds x hj
  rw [floor_formula] at hl
  have hh := roof_formula j
  have hn := mul_nonneg (Int.natCast_nonneg j.val) (show 0 ≤ (m:ℤ)-j.val by omega)
  have hb : 2*weight x ≤ ((m:ℤ)+1)*(m+2) := by linarith only [hu,hh,hn]
  apply mem_Icc.mpr
  change 3*((m:ℤ)+1)/2 ≤ weight x ∧ weight x ≤ ((m:ℤ)+1)*(m+2)/2
  omega

#print axioms column_sum
#print axioms recover_signs
#print axioms signs_injective
#print axioms corrected
#print axioms splitFirst
#print axioms column_card
#print axioms twice
#print axioms rascoe
#print axioms lower_peak
#print axioms fixed_support
#print axioms roof_formula
#print axioms floor_formula
#print axioms entry_pos

end
end OneStepCompositions
end
