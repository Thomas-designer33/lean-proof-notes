/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A011791. Sponaugle's half-plane conjecture (3 December 2026).
  Write p = 3*j - 2*i. Successive nonempty layers in p-coordinates
  determine a directed animal. We relate the layer recurrence to the
  independence polynomial of a finite interval with jumps 1 and 3.
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section
noncomputable section
open Finset PowerSeries
open scoped Classical
namespace HalfAnimals
abbrev SetN := Finset ℕ
abbrev Series := PowerSeries ℚ

/-- One time step in the distance from the boundary. -/
def jump (i j : ℕ) := i+1=j ∨ j+1=i ∨ i+3=j ∨ j+3=i

lemma flip {i j : ℕ} (h : jump i j) : jump j i := by unfold jump at *; omega

def near (i : ℕ) := (range (i+4)).filter (jump i)
def nexts (S : SetN) := S.biUnion near

@[simp] lemma mem_near {i j : ℕ} : j ∈ near i ↔ jump i j := by
  simp only [near,mem_filter,mem_range,jump]
  omega

@[simp] lemma mem_nexts {j : ℕ} {S : SetN} :
    j ∈ nexts S ↔ ∃ i ∈ S, jump i j := by simp [nexts]

def mono (S : SetN) := ∀ i ∈ S, ∀ j ∈ S, i%2=j%2
def free (S : SetN) := ∀ i ∈ S, ∀ j ∈ S, ¬jump i j

lemma mono.free {S : SetN} (h : mono S) : free S := by
  intro i hi j hj
  have := h _ hi _ hj
  unfold jump
  omega

lemma mono.sub {S T : SetN} (h : mono S) (ht : T ⊆ S) : mono T :=
  fun i hi j hj => h i (ht hi) j (ht hj)

lemma mono.step {S : SetN} (h : mono S) : mono (nexts S) := by
  intro i hi j hj
  obtain ⟨u,hu,eu⟩ := mem_nexts.mp hi
  obtain ⟨v,hv,ev⟩ := mem_nexts.mp hj
  have := h _ hu _ hv
  unfold jump at *
  omega

lemma free_insert {a : ℕ} {S : SetN} :
    free (insert a S) ↔ free S ∧ ∀ i ∈ S, ¬jump a i := by
  constructor
  · intro h
    exact ⟨fun _ hi _ hj => h _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj),
      fun _ hi => h _ (mem_insert_self _ _) _ (mem_insert_of_mem hi)⟩
  · rintro ⟨h,k⟩ i hi j hj hij
    rcases mem_insert.mp hi with rfl | hmi
    · rcases mem_insert.mp hj with rfl | hmj
      · unfold jump at hij; omega
      · exact k _ hmj hij
    rcases mem_insert.mp hj with rfl | hmj
    · exact k _ hmi (flip hij)
    exact h _ hmi _ hmj hij

/-- The occupation activity is chosen so that -z = X*(1+z). -/
def z : Series := (1+X : Series)⁻¹ - 1

lemma activity : -z = X*(1+z) := by
  have h : (1+X : Series)*(1+X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  unfold z
  linear_combination -h

def val (S : SetN) : Series := if free S then z^S.card else 0
def Z (U : SetN) := ∑ S ∈ U.powerset, val S

lemma val_insert {a : ℕ} {S : SetN} (h : a ∉ S) :
    val (insert a S) = if ∀ i ∈ S, ¬jump a i then z*val S else 0 := by
  simp only [val,free_insert,card_insert_of_notMem h,pow_succ]
  by_cases ha : ∀ i ∈ S, ¬jump a i
  · rw [ite_eq_left ha]
    by_cases hs : free S
    · rw [ite_eq_left (And.intro hs ha),ite_eq_left hs,mul_comm]
    · simp [hs]
  · simp [ha]

/-- Split independent sets by occupancy of one vertex. -/
theorem deletion {a : ℕ} {U : SetN} (h : a ∉ U) :
    Z (insert a U) = Z U + z*Z (U \ near a) := by
  rw [Z,sum_powerset_insert h]
  congr 1
  have e : (U \ near a).powerset = U.powerset.filter (fun S => ∀ i ∈ S, ¬jump a i) := by
    ext S
    simp [subset_iff,forall_and]
  rw [Z,e,sum_filter,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [val_insert (notMem_mono (mem_powerset.mp hS) h)]
  split <;> simp

/-- A signed weight for forcing a complete layer. -/
def gas (U S : SetN) := (-z)^S.card * Z ((U \ S) \ nexts S)

@[simp] lemma gas_zero (U : SetN) : gas U ∅ = Z U := by simp [gas,nexts]

lemma nexts_insert (a : ℕ) (T : SetN) :
    nexts (insert a T) = near a ∪ nexts T := by
  ext i
  simp

lemma gas_insert (U T : SetN) {a : ℕ} (ha : a ∉ T) :
    gas U (insert a T) = -z * gas (U.erase a \ near a) T := by
  rw [gas,gas,card_insert_of_notMem ha,pow_succ',nexts_insert,mul_assoc]
  rw [show (U \ insert a T) \ (near a ∪ nexts T) =
      ((U.erase a \ near a) \ T) \ nexts T by
    ext i
    simp only [mem_sdiff,mem_insert,mem_erase,mem_union]
    tauto]

lemma peel {a : ℕ} {V : SetN} (h : a ∈ V) :
    Z V = Z (V.erase a) + z*Z (V.erase a \ near a) := by
  simpa only [insert_erase h] using deletion (notMem_erase a V)

/-- Inclusion-exclusion on a set of sites of the same parity.
    Summing signed forced occupations means forbidding those sites. -/
theorem forbid (U S : SetN) (hS : mono S) (hu : S ⊆ U) :
    ∑ T ∈ S.powerset, gas U T = Z (U \ S) := by
  induction S using Finset.induction_on generalizing U with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨haU,hSU⟩ := insert_subset_iff.mp hu
    have hp := hS.sub (subset_insert a S)
    have hs : S ⊆ U.erase a \ near a := by
      intro i hi
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne_of_mem_of_not_mem hi ha,hSU hi⟩,
        fun h => hS.free a (mem_insert_self _ _) _ (mem_insert_of_mem hi) (mem_near.mp h)⟩
    have e : ∑ T ∈ S.powerset, gas U (insert a T) =
        -z * ∑ T ∈ S.powerset, gas (U.erase a \ near a) T := by
      rw [mul_sum]
      exact sum_congr rfl fun _ hT => gas_insert U _ (notMem_mono (mem_powerset.mp hT) ha)
    have eq1 : U \ insert a S = (U \ S).erase a := by
      ext i; simp; tauto
    have eq2 : (U.erase a \ near a) \ S = (U \ S).erase a \ near a := by
      ext i; simp only [mem_sdiff,mem_erase]; tauto
    rw [sum_powerset_insert ha,e,ih U hp hSU,ih _ hp hs,eq1,eq2,
      peel (mem_sdiff.mpr ⟨haU,ha⟩)]
    ring

/-- Removing isolated vertices multiplies the partition function by
    a known power of 1+z. -/
lemma isolated (V S : SetN) (hv : S ⊆ V)
    (h : ∀ a ∈ S, ∀ i ∈ V, ¬jump a i) :
    Z V = (1+z)^S.card * Z (V \ S) := by
  induction S using Finset.induction_on generalizing V with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨haV,hSV⟩ := insert_subset_iff.mp hv
    have sub : S ⊆ V.erase a :=
      fun _ hi => mem_erase.mpr ⟨ne_of_mem_of_not_mem hi ha,hSV hi⟩
    have e : V.erase a \ near a = V.erase a := by
      ext i
      exact ⟨fun hi => (mem_sdiff.mp hi).1,fun hi => mem_sdiff.mpr ⟨hi,fun he =>
        h a (mem_insert_self _ _) i (mem_erase.mp hi).2 (mem_near.mp he)⟩⟩
    have ee : V \ insert a S = V.erase a \ S := by ext i; simp; tauto
    rw [peel haV,e,ee,ih _ sub (fun _ hj _ hi =>
      h _ (mem_insert_of_mem hj) _ (mem_erase.mp hi).2),card_insert_of_notMem ha,pow_succ]
    ring

/-- A trace is a list of nonempty layers. The empty trace has no source. -/
abbrev Trace := List SetN
def source : Trace → SetN
  | [] => ∅
  | A::_ => A

def valid : Trace → Prop
  | [] => True
  | A::l => A ≠ ∅ ∧ source l ⊆ nexts A ∧ valid l

def size : Trace → ℕ
  | [] => 0
  | A::l => A.card + size l

lemma length_le {l : Trace} (h : valid l) : l.length ≤ size l := by
  induction l with
  | nil => exact le_rfl
  | cons A l ih =>
    obtain ⟨ha,_,hv⟩ := h
    have := card_pos.mpr (ne_empty_iff_nonempty.mp ha)
    specialize ih hv
    rw [List.length_cons,size]
    omega

/-- Finite height cutoff. Membership is characterized in mem_paths. -/
def paths (S : SetN) : ℕ → Finset Trace
  | 0 => if S = ∅ then {[]} else ∅
  | h+1 => if S = ∅ then {[]} else
      (nexts S).powerset.biUnion fun T => (paths T h).image (List.cons S)

@[simp] lemma paths_empty (h : ℕ) : paths ∅ h = {[]} := by cases h <;> simp [paths]

theorem mem_paths {S : SetN} {n : ℕ} {l : Trace} :
    l ∈ paths S n ↔ source l = S ∧ valid l ∧ l.length ≤ n := by
  induction n generalizing S l with
  | zero =>
    cases l <;> by_cases h : S = ∅ <;> simp [paths,h,source,valid,eq_comm]
  | succ n ih =>
    by_cases h : S = ∅
    · subst S
      cases l <;> simp [source,valid]
      rintro rfl h; simp at h
    rw [paths,ite_eq_right h]
    cases l with
    | nil => simp [source,Ne.symm h]
    | cons A l =>
      simp only [mem_biUnion,mem_powerset,mem_image,ih,List.cons.injEq,valid,
        source,List.length_cons,Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨T,ht,r,⟨hr,vr,lr⟩,rfl,rfl⟩
        exact ⟨rfl,⟨h,hr.symm ▸ ht,vr⟩,lr⟩
      · rintro ⟨rfl,⟨_,ht,vr⟩,lr⟩
        exact ⟨source l,ht,l,⟨rfl,vr,lr⟩,rfl,rfl⟩

/-- Count actual traces by their total number of sites. -/
def count (S : SetN) (d : ℕ) := ((paths S d).filter fun l => d = size l).card

/- A second wall. The coefficient at degree n is given exactly by an
independence-polynomial quotient at fixed width. -/
def inside (U : SetN) (l : Trace) := ∀ S ∈ l, S ⊆ U
def area (U : SetN) (l : Trace) : Series := if inside U l then X^size l else 0
def restricted (U S : SetN) (h : ℕ) := ∑ l ∈ paths S h, area U l

@[simp] lemma restricted_empty (U : SetN) (h : ℕ) :
    restricted U ∅ h = 1 := by simp [restricted,area,inside,size]

lemma clipped (U S : SetN) (h : ℕ) (hs : ¬ S ⊆ U) : restricted U S h = 0 := by
  apply sum_eq_zero
  intro l hl
  have e := (mem_paths.mp hl).1
  rw [area,ite_eq_right]
  intro hi
  cases l with
  | nil => simp [source] at e; simp [← e] at hs
  | cons T l =>
    rw [source] at e
    exact hs (e ▸ hi T (by simp))

lemma restricted_step (U S : SetN) (h : ℕ) (hs : S ≠ ∅) (hu : S ⊆ U) :
    restricted U S (h+1) =
      X^S.card * ∑ T ∈ (nexts S ∩ U).powerset, restricted U T h := by
  have dis : (↑(nexts S).powerset : Set SetN).PairwiseDisjoint
      (fun T => (paths T h).image (List.cons S)) := by
    intro T _ R _ hne
    apply disjoint_left.mpr
    intro l hl hr
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hl
    obtain ⟨v,hv,ev⟩ := mem_image.mp hr
    obtain rfl := (List.cons.inj ev).2
    exact hne ((mem_paths.mp hu').1.symm.trans (mem_paths.mp hv).1)
  have e : ∑ T ∈ (nexts S ∩ U).powerset, restricted U T h =
      ∑ T ∈ (nexts S).powerset, restricted U T h := by
    apply sum_subset (powerset_mono.mpr inter_subset_left)
    intro T ht hn
    exact clipped U T h (fun he =>
      hn (mem_powerset.mpr (subset_inter (mem_powerset.mp ht) he)))
  rw [e,restricted,paths,ite_eq_right hs,sum_biUnion dis,mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_image (fun _ _ _ _ H => (List.cons.inj H).2),restricted,mul_sum]
  apply sum_congr rfl
  intro l _
  by_cases hl : inside U l
  · have he : inside U (S::l) := by simpa only [inside,List.forall_mem_cons] using And.intro hu hl
    simp [area,hl,he,size,pow_add]
  · have h' : ¬ inside U (S::l) := fun he => hl (fun T ht => he T (List.mem_cons_of_mem S ht))
    simp [area,hl,h']

lemma restricted_gas (U S : SetN) (hm : mono S) (hu : S ⊆ U) :
    gas U S = X^S.card * ∑ T ∈ (nexts S ∩ U).powerset, gas U T := by
  have hs : S ⊆ U \ nexts S := by
    intro i hi
    refine mem_sdiff.mpr ⟨hu hi,fun h => ?_⟩
    obtain ⟨j,hj,hji⟩ := mem_nexts.mp h
    exact hm.free j hj _ hi hji
  have eq : (U \ S) \ nexts S = (U \ nexts S) \ S := by
    ext i; simp only [mem_sdiff]; tauto
  have ev : U \ (nexts S ∩ U) = U \ nexts S := by
    ext i; simp only [mem_sdiff,mem_inter]; tauto
  rw [gas,forbid _ _ (hm.step.sub inter_subset_left) inter_subset_right,ev,
    isolated _ S hs (fun a ha i hi h => (mem_sdiff.mp hi).2 (mem_nexts.mpr ⟨a,ha,h⟩)),
    eq,activity,mul_pow,mul_assoc]

lemma restricted_bridge (U S : SetN) (h : ℕ) (hm : mono S) (hu : S ⊆ U) :
    X^(h+1) ∣ gas U S - Z U * restricted U S h := by
  induction h generalizing S with
  | zero =>
    by_cases hs : S = ∅
    · simp [hs]
    have hp := card_pos.mpr (ne_empty_iff_nonempty.mp hs)
    rw [restricted,paths,ite_eq_right hs,sum_empty,mul_zero,sub_zero,gas,activity,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hp) _) _
  | succ h ih =>
    by_cases hs : S = ∅
    · simp [hs]
    have hp := card_pos.mpr (ne_empty_iff_nonempty.mp hs)
    have H : X^(h+1) ∣ ∑ T ∈ (nexts S ∩ U).powerset,
        (gas U T - Z U*restricted U T h) := by
      apply Finset.dvd_sum
      intro T ht
      have sub := mem_powerset.mp ht
      exact ih T (hm.step.sub (sub.trans inter_subset_left)) (sub.trans inter_subset_right)
    rw [sum_sub_distrib,← mul_sum] at H
    rw [restricted_gas _ _ hm hu,restricted_step _ _ _ hs hu,mul_left_comm (Z _),← mul_sub,
      pow_succ' X (h+1)]
    exact mul_dvd_mul (dvd_pow_self _ hp.ne') H


def bounded (U S : SetN) (n : ℕ) : Finset Trace :=
  (paths S n).filter fun l => inside U l ∧ n = size l

def F (U S : SetN) : Series := mk fun n => ((bounded U S n).card:ℚ)

lemma restricted_coeff (U S : SetN) (d h : ℕ) (hh : d ≤ h) :
    coeff d (restricted U S h) = coeff d (F U S) := by
  have e : (paths S h).filter (fun l => inside U l ∧ d = size l) =
      bounded U S d := by
    ext l
    simp only [bounded,mem_filter,mem_paths]
    constructor
    · rintro ⟨⟨hs,hv,_⟩,hi,he⟩
      exact ⟨⟨hs,hv,he.symm ▸ length_le hv⟩,hi,he⟩
    · rintro ⟨⟨hs,hv,hl⟩,hi,he⟩
      exact ⟨⟨hs,hv,hl.trans hh⟩,hi,he⟩
  have c (l : Trace) : coeff d (area U l) =
      if inside U l ∧ d = size l then 1 else 0 := by
    by_cases he : inside U l <;> simp [area,he,coeff_X_pow]
  simp only [restricted,map_sum,c,sum_boole,e,F,coeff_mk]

/-- Exact formula in any finite set of transverse positions, for any source
    of a single parity. No assumption that the positions form an interval. -/
theorem finite_domain (U S : SetN) (hm : mono S) (hu : S ⊆ U) :
    Z U * F U S = gas U S := by
  symm
  apply sub_eq_zero.mp
  ext d
  have E : X^(d+1) ∣ restricted U S d - F U S := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub,restricted_coeff U S i d (by omega),sub_self]
  have H : X^(d+1) ∣ gas U S - Z U * F U S := by
    convert dvd_add (restricted_bridge U S d hm hu) (dvd_mul_of_dvd_right E (Z U)) using 1
    ring
  rw [map_zero]
  exact X_pow_dvd_iff.mp H d (Nat.lt_succ_self d)

def fits (S : SetN) (h w : ℕ) := ∀ i ∈ S, i+3*h < w

lemma fits.step {S : SetN} {h w : ℕ} (hf : fits S (h+1) w) :
    fits (nexts S) h w := by
  intro j hj
  obtain ⟨i,hi,e⟩ := mem_nexts.mp hj
  specialize hf i hi
  unfold jump at e
  omega

lemma fits.sub {S : SetN} {h w : ℕ} (hf : fits S h w) :
    S ⊆ range w := fun i hi => mem_range.mpr (by have := hf i hi; omega)


lemma auto_inside {l : Trace} {w h : ℕ} (hv : valid l) (hl : l.length ≤ h)
    (hf : fits (source l) h w) : inside (range w) l := by
  induction l generalizing h with
  | nil => simp [inside]
  | cons S l ih =>
    cases h with
    | zero => simp at hl
    | succ h =>
      rw [source] at hf
      have g : fits (source l) h w :=
        fun i hi => hf.step _ (hv.2.1 hi)
      have he := ih hv.2.2 (by simpa using hl) g
      intro T ht
      rcases List.mem_cons.mp ht with rfl | hT
      · exact hf.sub
      · exact he _ hT

lemma agree (w d : ℕ) (hw : 3*d < w) :
    coeff d (F (range w) {0}) = (count {0} d:ℚ) := by
  rw [F,coeff_mk,count,bounded]
  congr 2
  refine filter_congr ?_
  intro l hl
  obtain ⟨he,hv,ht⟩ := mem_paths.mp hl
  exact and_iff_right (auto_inside hv ht (by rw [he];simpa [fits] using hw))

def A : Series := mk fun n => (count {0} (n+1):ℚ)
def P : Series := 1+X*A
def Q (w : ℕ) := Z (range w)

lemma count_source (d : ℕ) : coeff d (X*A) = (count {0} d:ℚ) := by
  cases d with
  | zero => simp [count,paths]
  | succ d => rw [coeff_succ_X_mul,A,coeff_mk]

lemma boundary (w : ℕ) (hw : 0 < w) :
    gas (range w) {0} = Z (Ico 1 w) - Q w := by
  have e : Ico 1 w = (range w).erase 0 := by ext i; simp; omega
  have hm : 0 ∈ range w := mem_range.mpr hw
  rw [Q,peel hm,e,show ({0} : SetN) = insert 0 ∅ from rfl,
    gas_insert _ _ (notMem_empty _),gas_zero]
  ring


/-- An exact congruence for the boundary ratio. -/
theorem boundary_ratio (h w : ℕ) (hw : 3*h < w) :
    X^(h+1) ∣ Z (Ico 1 w) - Q w*P := by
  have hw' : 0 < w := by omega
  have H := finite_domain (range w) {0} (by simp [mono]) (by simp [hw'])
  rw [boundary w hw'] at H
  have E : X^(h+1) ∣ F (range w) {0} - X*A := by
    apply X_pow_dvd_iff.mpr
    intro m hm
    rw [map_sub,agree w m (by omega),count_source,sub_self]
  rw [show Z (Ico 1 w) = Z (range w)*F (range w) {0} + Q w from (eq_sub_iff_add_eq.mp H).symm]
  convert dvd_mul_of_dvd_right E (Q w) using 1
  rw [P,Q]
  ring

lemma shifts (k : ℕ) (U : SetN) : Z (U.image (k+·)) = Z U := by
  have hinj : Function.Injective (k+· : ℕ → ℕ) := fun _ _ h => Nat.add_left_cancel h
  have hh : Function.Injective (Finset.image (k+·) : SetN → SetN) := by
    intro S T he
    ext i
    constructor
    · intro hi
      have h : k+i ∈ S.image (k+·) := mem_image_of_mem _ hi
      rw [he] at h
      obtain ⟨b,hb,eq⟩ := mem_image.mp h
      exact hinj eq ▸ hb
    · intro hi
      have h : k+i ∈ T.image (k+·) := mem_image_of_mem _ hi
      rw [← he] at h
      obtain ⟨b,hb,eq⟩ := mem_image.mp h
      exact hinj eq ▸ hb
  rw [Z,Z,powerset_image,sum_image hh.injOn]
  apply sum_congr rfl
  intro S _
  have ef : free (S.image (k+·)) ↔ free S := by
    constructor
    · intro H i hi j hj e
      apply H (k+i) (mem_image_of_mem _ hi) (k+j) (mem_image_of_mem _ hj)
      unfold jump at *
      omega
    · intro H i hi j hj e
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
      apply H u hu v hv
      unfold jump at *
      omega
  rw [val,val,ef,card_image_of_injective _ hinj]

lemma interval (k n : ℕ) : Z (Ico k (n+k)) = Q n := by
  rw [Q,← shifts k (range n)]
  congr 1
  ext i
  simp only [mem_Ico,mem_image,mem_range]
  constructor
  · intro h; exact ⟨i-k,by omega,by omega⟩
  · rintro ⟨j,hj,rfl⟩; omega

lemma Q_unit (n : ℕ) : IsUnit (Q n) := by
  have hz : constantCoeff z = 0 := by simp [z]
  suffices constantCoeff (Q n) = 1 by
    rw [isUnit_iff_constantCoeff,this]; exact isUnit_one
  induction n with
  | zero => simp [Q,Z,val,free]
  | succ n ih =>
    rw [Q,range_add_one,deletion (notMem_range_self),map_add,map_mul,hz,zero_mul,add_zero]
    exact ih


/-- Exact generating function with a second wall at p=w+1. -/
theorem strip_formula (w : ℕ) :
    Q (w+1) * (1+F (range (w+1)) {0}) = Q w := by
  have h := finite_domain (range (w+1)) {0} (by simp [mono]) (by simp)
  rw [boundary (w+1) (by omega),interval] at h
  rw [mul_add,mul_one,Q,h]
  exact add_sub_cancel _ _

/-- After occupying 0, site 2 can either be empty or start a new
    occupied boundary. Its only forbidden neighbors to the right are 3,5. -/
theorem renewal (n : ℕ) :
    Q (n+4) = Q (n+3) + z*(Q n + Q (n+2) - Q (n+1)) := by
  let w := n+4
  have e : range w = insert 0 (Ico 1 w) := by
    ext i; simp only [mem_range,mem_insert,mem_Ico]; dsimp [w]; omega
  have u : Ico 1 w \ near 0 = insert 2 (Ico 4 w) := by
    ext i; simp only [mem_sdiff,mem_Ico,mem_near,mem_insert,jump]; dsimp [w]; omega
  have v : Ico 2 w = insert 2 (Ico 3 w) := by
    ext i; simp only [mem_Ico,mem_insert]; dsimp [w]; omega
  have t : Ico 3 w \ near 2 = Ico 4 w \ near 2 := by
    ext i; simp only [mem_sdiff,mem_Ico,mem_near,jump]; omega
  have h := deletion (a:=2) (U:=Ico 3 w) (by simp)
  rw [← v,t] at h
  change Z (range w) = _
  rw [e,deletion (by simp),u,deletion (by simp)]
  rw [← interval 1 (n+3),← interval 2 (n+2),← interval 3 (n+1),← interval 4 n]
  change Z (Ico 1 w) + z*(Z (Ico 4 w) + z*Z (Ico 4 w \ near 2)) =
    Z (Ico 1 w) + z*(Z (Ico 4 w) + Z (Ico 2 w) - Z (Ico 3 w))
  rw [h]
  ring

theorem descend (h w r : ℕ) (hw : 3*h ≤ w) :
    X^(h+1) ∣ Q w - Q (w+r)*P^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have H := boundary_ratio h (w+r+1) (by omega)
    rw [interval 1 (w+r)] at H
    convert dvd_add ih (dvd_mul_of_dvd_right H (P^r)) using 1
    rw [pow_succ]
    ring_nf

theorem balance : 1-P = z*(P^4+P^2-P^3) := by
  apply sub_eq_zero.mp
  ext h
  let w := 3*h
  have E : X^(h+1) ∣ Q (w+4)*((1-P)-z*(P^4+P^2-P^3)) := by
    have H := dvd_add (descend h (w+3) 1 (by omega))
      (dvd_mul_of_dvd_right (dvd_sub (dvd_add (descend h w 4 (by omega))
        (descend h (w+2) 2 (by omega))) (descend h (w+1) 3 (by omega))) z)
    convert H using 1
    linear_combination renewal w
  rw [map_zero]
  exact X_pow_dvd_iff.mp ((Q_unit _).dvd_mul_left.mp E) h (Nat.lt_succ_self _)

theorem quartic : P-1 = X*(1-P+P^2-P^3+P^4) := by
  linear_combination -(1+X)*balance + (P^4+P^2-P^3)*activity

theorem A011791 :
    A = 1+2*X*A+4*X^2*A^2+3*X^3*A^3+X^4*A^4 ∧ P^2 = 1+X+X*P^5 := by
  constructor
  · apply X_mul_inj.mp
    have e := quartic
    rw [P] at e
    linear_combination e
  · linear_combination (1+P)*quartic

/- Original coordinates. A finite directed animal has one row for each
height from zero to its maximum. A child has a predecessor in the previous
row precisely when it is reached by a step (k,1) with 0 ≤ k ≤ 3.
Every row is a set, so different paths to one point count only once. -/

def allowed (j : ℕ) (S : SetN) := ∀ i ∈ S, 2*i ≤ 3*j
def onCone (j : ℕ) (S : SetN) := ∀ p ∈ S, p ≤ 3*j ∧ p%2=j%2

def original : ℕ → Trace → Prop
  | _,[] => True
  | j,S::l => S ≠ ∅ ∧ allowed j S ∧
      (∀ k ∈ source l, ∃ i ∈ S, i ≤ k ∧ k ≤ i+3) ∧ original (j+1) l

def enc (j : ℕ) (S : SetN) := S.image fun i => 3*j-2*i
def dec (j : ℕ) (S : SetN) := S.image fun p => (3*j-p)/2

def rows (f : ℕ → SetN → SetN) : ℕ → Trace → Trace
  | _,[] => []
  | j,S::l => f j S :: rows f (j+1) l

lemma source_enc (j : ℕ) (l : Trace) : source (rows enc j l) = enc j (source l) := by
  cases l <;> simp [rows,source,enc]
lemma source_dec (j : ℕ) (l : Trace) : source (rows dec j l) = dec j (source l) := by
  cases l <;> simp [rows,source,dec]

lemma valid_enc {j : ℕ} {l : Trace} (h : original j l) :
    valid (rows enc j l) ∧ size (rows enc j l) = size l ∧
    rows dec j (rows enc j l) = l := by
  induction l generalizing j with
  | nil => simp [rows,valid,size]
  | cons S l ih =>
    rw [original] at h
    obtain ⟨hn,hs,hp,ht⟩ := h
    obtain ⟨hv,hm,hd⟩ := ih ht
    have hl : allowed (j+1) (source l) := by
      cases l with
      | nil => simp [source,allowed]
      | cons T l => exact ht.2.1
    have e : source (rows enc (j+1) l) ⊆ nexts (enc j S) := by
      rw [source_enc]
      intro p hip
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hip
      obtain ⟨i,hi,lo,up⟩ := hp k hk
      refine mem_nexts.mpr ⟨3*j-2*i,mem_image_of_mem _ hi,?_⟩
      have := hs i hi
      have := hl k hk
      unfold jump
      omega
    have f : dec j (enc j S) = S := by
      rw [enc,dec,image_image]
      calc
        _ = S.image id := by
          apply image_congr
          intro i hi
          have := hs i hi
          simp only [Function.comp_apply,id_eq]
          omega
        _ = S := by simp
    have c : (enc j S).card = S.card := by
      apply card_image_of_injOn
      intro a ha b hb he
      have := hs a ha
      have := hs b hb
      dsimp at he
      omega
    simp only [rows,valid,size,c,f,hd,hm]
    exact ⟨⟨by simpa [enc] using hn,e,hv⟩,by simp⟩

lemma valid_dec {j : ℕ} {l : Trace} (h : valid l) (hc : onCone j (source l)) :
    original j (rows dec j l) ∧ rows enc j (rows dec j l) = l := by
  induction l generalizing j with
  | nil => simp [rows,original]
  | cons S l ih =>
    rw [valid] at h
    rw [source] at hc
    have hn : onCone (j+1) (source l) := by
      intro p hp
      obtain ⟨i,hi,he⟩ := mem_nexts.mp (h.2.1 hp)
      have := hc i hi
      unfold jump at he
      omega
    obtain ⟨ht,hr⟩ := ih h.2.2 hn
    have f : enc j (dec j S) = S := by
      rw [dec,enc,image_image]
      calc
        _ = S.image id := by
          apply image_congr
          intro p hp
          have := hc p hp
          simp only [Function.comp_apply,id_eq]
          omega
        _ = S := by simp
    rw [rows,rows,original,f,hr,source_dec]
    refine ⟨⟨by simpa [dec] using h.1,?_,?_,ht⟩,rfl⟩
    · intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      have := hc p hp
      omega
    · intro k hk
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
      obtain ⟨i,hi,he⟩ := mem_nexts.mp (h.2.1 hp)
      refine ⟨(3*j-i)/2,mem_image_of_mem _ hi,?_⟩
      have := hc i hi
      have := hn p hp
      unfold jump at he
      omega

def Animal (d : ℕ) := {l : Trace // source l = {0} ∧ original 0 l ∧ size l = d}

def encodeAnimal (d : ℕ) :
    Animal d ≃ ↥((paths {0} d).filter fun l => d = size l) where
  toFun l := by
    obtain ⟨hv,hs,_⟩ := valid_enc l.property.2.1
    have e := hs.trans l.property.2.2
    exact ⟨rows enc 0 l.val,mem_filter.mpr ⟨mem_paths.mpr
      ⟨by rw [source_enc,l.property.1]; simp [enc],hv,(length_le hv).trans e.le⟩,e.symm⟩⟩
  invFun l := by
    obtain ⟨hm,hs⟩ := mem_filter.mp l.property
    obtain ⟨he,hv,_⟩ := mem_paths.mp hm
    obtain ⟨ho,hr⟩ := valid_dec (j:=0) hv (by rw [he];simp [onCone])
    have e := (valid_enc ho).2.1
    rw [hr] at e
    exact ⟨rows dec 0 l.val,by rw [source_dec,he]; simp [dec],ho,e.symm.trans hs.symm⟩
  left_inv l := Subtype.ext (valid_enc l.property.2.1).2.2
  right_inv l := by
    obtain ⟨he,hv,_⟩ := mem_paths.mp (mem_filter.mp l.property).1
    exact Subtype.ext (valid_dec (j:=0) hv (by rw [he];simp [onCone])).2

theorem cardinality (d : ℕ) : Nat.card (Animal d) = count {0} d := by
  rw [Nat.card_congr (encodeAnimal d),Nat.card_eq_fintype_card,Fintype.card_coe,count]

theorem animal_coeff (n : ℕ) : coeff n A = (Nat.card (Animal (n+1)):ℚ) := by
  rw [A,coeff_mk,cardinality]

/-- The equation with exponent five determines the branch at P(0)=1. -/
theorem uniqueness (B : Series) (hc : constantCoeff B = 1)
    (he : B^2 = 1+X+X*B^5) : B = P := by
  let L := B+P-X*(B^4+B^3*P+B^2*P^2+B*P^3+P^4)
  have hu : IsUnit L := by
    rw [isUnit_iff_constantCoeff]
    simp [L,hc,P,show (1:ℚ)+1 ≠ 0 by norm_num]
  have h : L*(B-P) = L*0 := by
    dsimp [L]
    linear_combination he - A011791.2
  exact sub_eq_zero.mp (hu.mul_left_cancel h)

/-- The four offsets in the original lattice. -/
theorem step_iff (i k : ℕ) :
    i ≤ k ∧ k ≤ i+3 ↔ ∃ d : ℕ, d ≤ 3 ∧ k = i+d := by
  constructor
  · intro h; exact ⟨k-i, by omega, by omega⟩
  · rintro ⟨d,hd,rfl⟩; omega

/-- A011791 with coefficients counted directly in (i,j)-coordinates. -/
def animals : Series := mk fun n => (Nat.card (Animal (n+1)):ℚ)

theorem main :
    let B := animals
    let R : Series := 1+X*B
    B = 1+2*X*B+4*X^2*B^2+3*X^3*B^3+X^4*B^4 ∧
    R^2 = 1+X+X*R^5 ∧
    ∀ Y : Series, constantCoeff Y = 1 → Y^2 = 1+X+X*Y^5 → Y = R := by
  have e : animals = A := by
    ext n
    rw [animals,coeff_mk,animal_coeff]
  rw [e]
  exact ⟨A011791.1,A011791.2,uniqueness⟩

#print axioms forbid
#print axioms restricted_gas
#print axioms finite_domain
#print axioms Q_unit
#print axioms strip_formula
#print axioms boundary_ratio
#print axioms renewal
#print axioms A011791
#print axioms step_iff
#print axioms encodeAnimal
#print axioms cardinality
#print axioms uniqueness
#print axioms main

end HalfAnimals
end
