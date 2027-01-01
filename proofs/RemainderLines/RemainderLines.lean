/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A318126. Integer-knot interpolation of the remainders n mod k.
  The quotient drops across two steps telescope beyond a square-root
  threshold. Exact cancellations are confined to a cube-root interval.
-/
module
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section
namespace RemainderLines
open Finset Filter
open scoped Topology

def y (n k : ℕ) : ℤ := (n%k : ℕ)
def slope (n k : ℕ) := y n (k+1) - y n k

/-- A cut indexed by k is placed at the vertex k+1. Without a cut
between slopes i and j, every sample from i to j+1 lies on one line. -/
def Fits (n : ℕ) (cuts : Finset ℕ) : Prop :=
  ∀ i j : ℕ, 0 < i → i ≤ j → (∀ k, i ≤ k → k < j → k ∉ cuts) →
    ∃ m b : ℤ, ∀ k : ℕ, i ≤ k → k ≤ j+1 → y n k = m*k+b

def bends (n : ℕ) := (Ico 1 (n+1)).filter (fun k => slope n k ≠ slope n (k+1))
def pieces (n : ℕ) := (bends n).card + 1

theorem flat {n k : ℕ} (h : n < k) : slope n k = 0 := by
  simp [slope,y,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (show n < k+1 by omega)]

theorem fits (n : ℕ) : Fits n (bends n) := by
  intro i j hi hij hn
  have eq (k : ℕ) (hik : i ≤ k) (hkj : k ≤ j) : slope n k = slope n i := by
    induction k, hik using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      apply Eq.trans _ (ih (by omega))
      by_cases h : k ≤ n
      · exact (not_ne_iff.mp (fun hne => hn k hk hkj
          (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hne⟩))).symm
      · rw [flat (show n < k+1 by omega),flat (by omega)]
  refine ⟨slope n i, y n i - slope n i*i,?_⟩
  intro k hik hkj
  induction k, hik using Nat.le_induction with
  | base => ring
  | succ k hk ih =>
    have hs := eq k hk (by omega)
    have hu := ih (by omega)
    rw [Nat.cast_succ]
    change y n (k+1) - y n k = slope n i at hs
    linarith

theorem minimal {n : ℕ} {cuts : Finset ℕ} (hf : Fits n cuts) :
    pieces n ≤ cuts.card + 1 := by
  apply Nat.add_le_add_right
  apply card_le_card
  intro k hk
  obtain ⟨h,hne⟩ := mem_filter.mp hk
  obtain ⟨h1,_⟩ := mem_Ico.mp h
  by_contra hmiss
  obtain ⟨m,b,he⟩ := hf k (k+1) h1 (by omega) (by
    intro i hi hi'
    rwa [show i = k by omega])
  apply hne
  rw [slope,slope,he k (by omega) (by omega), he (k+1) (by omega) (by omega),
    he (k+1+1) (by omega) (by omega)]
  push_cast
  ring

/-- A change of slope requires a change in the quotient across two steps. -/
def candidates (n : ℕ) :=
  (Ico 1 (n+1)).filter (fun k => n/(k+2) < n/k)
def lost (n : ℕ) := candidates n \ bends n
def pivot (n : ℕ) := Nat.sqrt (2*n+1)

theorem line (n k : ℕ) : y n k = (n:ℤ) - k*((n/k:ℕ):ℤ) := by
  apply eq_sub_of_add_eq
  unfold y
  exact_mod_cast Nat.mod_add_div n k

theorem slope_eq (n k : ℕ) :
    slope n k = (k:ℤ)*((n/k:ℕ):ℤ) - (k+1:ℤ)*((n/(k+1):ℕ):ℤ) := by
  rw [slope,line,line,Nat.cast_succ]
  ring

theorem necessary (n : ℕ) : bends n ⊆ candidates n := by
  intro k hk
  obtain ⟨h,hne⟩ := mem_filter.mp hk
  have hp : 0 < k := (mem_Ico.mp h).1
  refine mem_filter.mpr ⟨h,?_⟩
  have h1 : n/(k+1) ≤ n/k := Nat.div_le_div_left (by omega) hp
  have h2 : n/(k+2) ≤ n/(k+1) := Nat.div_le_div_left (by omega) (by omega)
  by_contra! bad
  apply hne
  rw [slope_eq,slope_eq,show n/k=n/(k+1) by omega,
    show n/(k+1+1)=n/(k+1) from (by omega : n/(k+2)=n/(k+1)),Nat.cast_succ]
  ring


theorem pivot_info (n : ℕ) :
    0 < pivot n ∧ pivot n ≤ n+1 ∧
    pivot n * pivot n ≤ 2*n+1 ∧ 2*n+1 < (pivot n+1)*(pivot n+1) := by
  have h := Nat.sqrt_le (2*n+1)
  have ht := Nat.lt_succ_sqrt (2*n+1)
  unfold pivot
  refine ⟨Nat.le_sqrt.mpr (by omega),?_,h,ht⟩
  nlinarith

theorem before {n k : ℕ} (hk : 0 < k) (h : k < pivot n) : n/(k+2) < n/k := by
  have hm := (pivot_info n).2.2.1
  have hb : k*(k+2) ≤ 2*n := by nlinarith
  apply (Nat.le_div_iff_mul_le hk).mpr
  apply le_of_mul_le_mul_right _ (show 0 < k+2 by omega)
  nlinarith only [hb,Nat.mul_le_mul_left k (Nat.mul_div_le n (k+2))]

theorem after {n k : ℕ} (h : pivot n ≤ k) : n/k ≤ n/(k+2) + 1 := by
  have hm := (pivot_info n).2.2.2
  have hb : 2*n < k*(k+2) := by nlinarith
  have hk := (pivot_info n).1.trans_le h
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hk).mpr
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ k+2 by omega)
  nlinarith only [hb,Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ n
    (show 0 < k+2 by omega)) hk]

def flag (n k : ℕ) := if n/(k+2) < n/k then 1 else 0

theorem tail (n t : ℕ) (ht : pivot n ≤ t) :
    (∑ k ∈ Ico (pivot n) t, flag n k) + n/t + n/(t+1) =
      n/pivot n + n/(pivot n+1) := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [sum_Ico_succ_top ht]
    have h1 := after ht
    have h2 : n/(t+2) ≤ n/t := Nat.div_le_div_left (by omega) ((pivot_info n).1.trans_le ht)
    change _ + n/(t+1) + n/(t+2) = _
    unfold flag at *
    split <;> omega

theorem candidate_count (n : ℕ) :
    (candidates n).card + 1 = pivot n + n/pivot n + n/(pivot n+1) := by
  obtain ⟨h,h',_⟩ := pivot_info n
  have hcard : (candidates n).card = ∑ k ∈ Ico 1 (n+1), flag n k := by
    simp only [flag,candidates,sum_boole,Nat.cast_id]
  have hhead : ∑ k ∈ Ico 1 (pivot n), flag n k = pivot n - 1 := by
    have hi (k : ℕ) (hk : k ∈ Ico 1 (pivot n)) : flag n k = 1 := by
      obtain ⟨h1,h2⟩ := mem_Ico.mp hk
      exact ite_eq_left (before h1 h2)
    rw [sum_congr rfl hi,sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
  have he := tail n _ h'
  rw [Nat.div_eq_of_lt (by omega : n < n+1),Nat.div_eq_of_lt (by omega : n < n+1+1)] at he
  rw [hcard,← sum_Ico_consecutive _ h h',hhead]
  omega

theorem count (n : ℕ) : pieces n + (lost n).card = pivot n + n/pivot n + n/(pivot n+1) := by
  have h := card_sdiff_add_card_eq_card (necessary n)
  rw [← candidate_count,pieces,lost]
  omega

/-- Three collinear points with a genuine quotient change force a large
drop in the second quotient. -/
theorem cancellation {n k : ℕ} (hk : k ∈ lost n) :
    k + 2*(n/(k+2)) ≤ 2*(n/(k+1)) := by
  obtain ⟨h,hb⟩ := mem_sdiff.mp hk
  obtain ⟨hi,hq⟩ := mem_filter.mp h
  have he : slope n k = slope n (k+1) :=
    not_ne_iff.mp fun hn => hb (mem_filter.mpr ⟨hi,hn⟩)
  rw [slope_eq,slope_eq,Nat.cast_succ,show k+1+1=k+2 by rfl] at he
  have hv : n/(k+2) ≤ n/(k+1) := Nat.div_le_div_left (by omega) (by omega)
  have hr : k * (n/k + n/(k+2)) + 2*(n/(k+2)) =
      k * (2*(n/(k+1))) + 2*(n/(k+1)) := by
    zify
    push_cast at he
    linarith only [he]
  have hd : 2*(n/(k+1)) < n/k + n/(k+2) := by
    by_contra! h'
    have hmul := Nat.mul_le_mul_left k h'
    omega
  have hh := Nat.mul_le_mul_left k (show 2*(n/(k+1))+1 ≤ n/k+n/(k+2) from hd)
  rw [Nat.mul_add,Nat.mul_one] at hh
  omega

theorem early {n k : ℕ} (hk : k ∈ lost n) : (k-2)^3 ≤ 2*n := by
  have h := cancellation hk
  let D := (k+1)*(k+2)
  have h1 : D * (n/(k+1)) ≤ n*(k+2) := by
    dsimp [D]
    nlinarith only [Nat.mul_le_mul_right (k+2) (Nat.mul_div_le n (k+1))]
  have h2 : n*(k+1) < D * (n/(k+2)+1) := by
    dsimp [D]
    nlinarith only [Nat.mul_lt_mul_of_pos_right
      (Nat.lt_mul_div_succ n (show 0 < k+2 by omega)) (show 0 < k+1 by omega)]
  have he : D*k < 2*n+2*D := by
    nlinarith only [h1,h2,Nat.mul_le_mul_left D h]
  by_cases hl : k < 2
  · simp [Nat.sub_eq_zero_of_le hl.le]
  have he' : D*(k-2) ≤ 2*n := by
    rw [Nat.mul_sub]
    rw [Nat.mul_comm D 2]
    omega
  calc
    _ = ((k-2)*(k-2))*(k-2) := by ring
    _ ≤ D * (k-2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    _ ≤ _ := he'

theorem loss (n : ℕ) : ((lost n).card - 2)^3 ≤ 2*n := by
  by_cases h : (lost n).Nonempty
  · let k := (lost n).max' h
    have hk : k ∈ lost n := max'_mem _ _
    have hn : (lost n).card ≤ k := by
      have hs : lost n ⊆ Ico 1 (k+1) := by
        intro j hj
        exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp (mem_sdiff.mp hj).1).1).1,
          Nat.lt_succ_of_le (le_max' _ _ hj)⟩
      simpa using card_le_card hs
    apply le_trans _ (early hk)
    gcongr
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- The real inequality behind the sharp upper bound. -/
theorem enclosure {x m n u v : ℝ} (hx : 1 < x) (hm : 1 ≤ m) (hs : x^2 = 2*n)
    (ha : m*m ≤ 2*n+1) (hb : 2*n+1 < (m+1)*(m+1))
    (hu : u*m ≤ n) (hu' : n < m*(u+1))
    (hv : v*(m+1) ≤ n) (hv' : n < (m+1)*(v+1)) (hu0 : 0 ≤ u) :
    2*x-3 < m+u+v ∧ m+u+v < 2*x := by
  have hmp : 0 < m := by linarith
  have hp : 0 < m+1 := by linarith
  constructor
  · apply lt_of_mul_lt_mul_right _ hp.le
    nlinarith only [hu',hv',hu0,hs,sq_nonneg (m+1-x)]
  have hx' : x < m+1 := by nlinarith
  have l : -x < (m-x)*(m+1) := by
    nlinarith only [mul_pos hmp (sub_pos.mpr hx')]
  have r : (m-x)*(m+1) < x := by
    by_cases h : m ≤ x
    · nlinarith only [hx,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le]
    · nlinarith only [ha,hs,hx,mul_pos (sub_pos.mpr (not_le.mp h)) (sub_pos.mpr hx)]
  have hsmall : (m-x)^2*(m+1) < n := by
    have hsq : ((m-x)*(m+1))^2 < x^2 := by
      nlinarith only [mul_pos (sub_pos.mpr r) (sub_pos.mpr l)]
    apply lt_of_mul_lt_mul_right _ hp.le
    have hn : 0 ≤ n := by nlinarith
    nlinarith only [hsq,hs,mul_nonneg (sub_nonneg.mpr hm) hn]
  apply lt_of_mul_lt_mul_right _ (mul_pos hmp hp).le
  nlinarith only [hsmall, mul_le_mul_of_nonneg_right hu hp.le,
    mul_le_mul_of_nonneg_right hv hmp.le,congrArg (fun a : ℝ => a*(m+1)) hs]

noncomputable def scale (n : ℕ) := Real.sqrt (2*n)

theorem scale_sq (n : ℕ) : (scale n)^2 = 2*n := Real.sq_sqrt (by positivity)

theorem scale_pos {n : ℕ} (hn : 0 < n) : 1 < scale n := by
  have hr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ scale n := Real.sqrt_nonneg _
  nlinarith [scale_sq n]

theorem near (n : ℕ) (hn : 0 < n) :
    2*scale n - 3 < (pieces n:ℝ) + (lost n).card ∧
    (pieces n:ℝ) + (lost n).card < 2*scale n := by
  rw [← Nat.cast_add,count,Nat.cast_add,Nat.cast_add]
  obtain ⟨hp,_,ha,hb⟩ := pivot_info n
  apply enclosure (scale_pos hn) (m := (pivot n : ℝ))
    (by exact_mod_cast (show 1 ≤ pivot n from hp)) (scale_sq n)
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast Nat.div_mul_le_self n (pivot n)
  · exact_mod_cast Nat.lt_mul_div_succ n hp
  · exact_mod_cast Nat.div_mul_le_self n (pivot n+1)
  · exact_mod_cast Nat.lt_mul_div_succ n (Nat.succ_pos (pivot n))
  · positivity

theorem twice (n : ℕ) : Real.sqrt (8*n) = 2*scale n := by
  unfold scale
  rw [show 8*(n:ℝ) = 2^2 * (2*n) by ring,Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

theorem upper (n : ℕ) (hn : 0 < n) : (pieces n:ℝ) < Real.sqrt (8*n) := by
  rw [twice]
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (near n hn).2

/-- A cube-root error is smaller than any fixed fraction of the scale
once the scale is large enough. -/
theorem negligible {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (hx : 1 < δ^3*scale n) :
    ((lost n).card:ℝ) < δ*scale n+2 := by
  let u := (((lost n).card - 2:ℕ):ℝ)
  have hu : u^3 ≤ (scale n)^2 := by
    rw [scale_sq]
    unfold u
    exact_mod_cast loss n
  have hpos : 0 < scale n := pos_of_mul_pos_right (by linarith : 0 < δ^3*scale n) (by positivity)
  have hs : (scale n)^2 < (δ*scale n)^3 := by
    calc
      _ < (δ^3*scale n) * (scale n)^2 := by
        simpa using mul_lt_mul_of_pos_right hx (pow_pos hpos 2)
      _ = _ := by ring
  have hut : u < δ*scale n := by
    by_contra! h
    have hh : (δ*scale n)^3 ≤ u^3 := by gcongr
    exact hs.not_ge (hh.trans hu)
  have h2 : ((lost n).card:ℝ) ≤ u+2 := by
    unfold u
    exact_mod_cast (by omega : (lost n).card ≤ (lost n).card - 2 + 2)
  linarith

theorem asymptotic :
    Tendsto (fun n : ℕ => (pieces n:ℝ) / Real.sqrt (8*n)) atTop (𝓝 1) := by
  have hs : Tendsto scale atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ)<2 by norm_num))
  apply tendsto_order.2
  constructor
  · intro b hb
    let δ := 1-b
    have hd : 0 < δ := sub_pos.mpr hb
    filter_upwards [eventually_ge_atTop 1,
      (hs.const_mul_atTop (pow_pos hd 3)).eventually (eventually_gt_atTop 1),
      (hs.const_mul_atTop hd).eventually (eventually_gt_atTop 5)] with n hn h1 h5
    have hx : 0 < 2*scale n := by linarith [scale_pos hn]
    rw [twice,lt_div_iff₀ hx]
    have he := negligible hd n h1
    dsimp [δ] at he h5
    linarith only [he,h5,(near n hn).1]
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0 < Real.sqrt (8*n) := by rw [twice]; linarith [scale_pos hn]
    exact lt_trans ((div_lt_one hp).mpr (upper n hn)) hb

theorem A318126 (n : ℕ) (hn : 0 < n) :
    Fits n (bends n) ∧ (∀ cuts, Fits n cuts → pieces n ≤ cuts.card+1) ∧
    (pieces n:ℝ) < Real.sqrt (8*n) :=
  ⟨fits n,fun _ => minimal,upper n hn⟩

#print axioms fits
#print axioms minimal
#print axioms count
#print axioms cancellation
#print axioms early
#print axioms loss
#print axioms near
#print axioms upper
#print axioms asymptotic
#print axioms A318126

end RemainderLines
end
