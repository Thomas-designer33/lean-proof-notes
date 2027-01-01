/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A339390. From exchangeability of path words to an exact ratio limit.
  We use deletion of prefixes of the same displacement, without asymptotic
  estimates for factorials or an assumed scalar recurrence.
-/
module
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.List.Rotate
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace DiagonalPathRatio
noncomputable section

open Finset Filter Topology

inductive Step where
  | X | Y | Z | D | T
  deriving DecidableEq, Fintype

open Step

abbrev Word := List Step
abbrev Family := Finset Word
abbrev State := Step → Set.Icc (0:ℝ) 1
abbrev Test := State → ℝ

variable {w v p : Word} {n i : ℕ} {W : Family} {a : Step}

def Ends (n : ℕ) (w : Word) :=
  w.count X = w.count Y ∧ w.count X = w.count Z ∧
  w.count X + w.count D + 2*w.count T = n

theorem total (w : Word) :
    w.count X + w.count Y + w.count Z + w.count D + w.count T = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases a <;> simp <;> omega

theorem bounds (h : Ends n w) : n ≤ 2*w.length ∧ w.length ≤ 3*n := by
  have := total w
  unfold Ends at h
  omega

def routes (n : ℕ) : Family :=
  ((List.finite_length_le Step (3*n)).subset (show {w | Ends n w} ⊆ _ from
    fun _ h => (bounds h).2)).toFinset

@[simp] theorem mem_routes : w ∈ routes n ↔ Ends n w := by simp [routes]

def count (n : ℕ) := (routes n).card

theorem count_pos (n : ℕ) : 0 < count n := by
  refine card_pos.mpr ⟨List.replicate n D,mem_routes.mpr ?_⟩
  simp [Ends,List.count_replicate]

def freq (w : Word) : State := fun a =>
  ⟨(w.count a : ℝ)/w.length,div_nonneg (by positivity) (by positivity),by
    by_cases hw : w.length = 0
    · simp [hw]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < w.length),one_mul]
    exact_mod_cast List.count_le_length⟩

def atStep (a : Step) (s : State) : ℝ := s a

theorem continuous_atStep (a : Step) : Continuous (atStep a) :=
  continuous_subtypeVal.comp (continuous_apply a)

theorem in_range (s : State) (a : Step) : 0 ≤ atStep a s ∧ atStep a s ≤ 1 :=
  (s a).property

def Symmetric (W : Family) := ∀ ⦃u v⦄, u ∈ W → u.Perm v → v ∈ W

theorem symmetric_routes (n : ℕ) : Symmetric (routes n) := by
  intro u v hu hv
  simpa only [mem_routes,Ends,hv.count_eq] using hu

theorem freq_perm (h : w.Perm v) : freq w = freq v := by
  ext a
  simp only [freq,h.count_eq,h.length_eq]


theorem count_sum (w : Word) (a : Step) :
    ∑ i ∈ range w.length, (if w[i]? = some a then (1:ℝ) else 0) = w.count a := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq,ih]
    by_cases h : b = a <;> simp [h]

/-- On marked words, move the marked position to the front and keep its index.
This exactly transports occurrence counts to first-letter counts. -/
abbrev Mark := Σ _ : Word, ℕ
def marks (W : Family) : Finset Mark := W.sigma fun w => range w.length

def turn (p : Mark) : Mark := ⟨p.1.rotate p.2,p.2⟩
def unturn (p : Mark) : Mark := ⟨p.1.rotate (p.1.length - p.2),p.2⟩

theorem marks_mem {m : Mark} : m ∈ marks W ↔ m.1 ∈ W ∧ m.2 < m.1.length := by
  simp [marks]

theorem occurrences (W : Family) (f : Test) (a : Step) :
    ∑ w ∈ W, atStep a (freq w) * f (freq w) =
      ∑ m ∈ marks W, if m.1[m.2]? = some a then f (freq m.1)/m.1.length else 0 := by
  rw [marks,sum_sigma]
  apply sum_congr rfl
  intro w _
  change (w.count a : ℝ) / w.length * f (freq w) =
    ∑ i ∈ range w.length, if w[i]? = some a then f (freq w)/w.length else 0
  rw [← count_sum,div_mul_eq_mul_div,Finset.sum_mul,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  split <;> simp [div_eq_mul_inv]

theorem rotate_sum (hW : Symmetric W) (f : Test) (a : Step) :
    ∑ w ∈ W, atStep a (freq w) * f (freq w) =
      ∑ w ∈ W, if w[0]? = some a then f (freq w) else 0 := by
  rw [occurrences]
  trans ∑ m ∈ marks W, if m.1[0]? = some a then f (freq m.1)/m.1.length else 0
  · apply sum_nbij' turn unturn
    · intro m hm
      obtain ⟨hw,hi⟩ := marks_mem.mp hm
      exact marks_mem.mpr ⟨hW hw (List.rotate_perm _ _).symm,by simpa [turn] using hi⟩
    · intro m hm
      obtain ⟨hw,hi⟩ := marks_mem.mp hm
      exact marks_mem.mpr ⟨hW hw (List.rotate_perm _ _).symm,by simpa [unturn] using hi⟩
    · intro ⟨w,i⟩ hm
      have hi : i < w.length := (marks_mem.mp hm).2
      simp [turn,unturn,Nat.add_sub_of_le hi.le]
    · intro ⟨w,i⟩ hm
      have hi : i < w.length := (marks_mem.mp hm).2
      simp [turn,unturn,Nat.sub_add_cancel hi.le]
    · intro ⟨w,i⟩ hm
      have hi : i < w.length := (marks_mem.mp hm).2
      have he : (w.rotate i)[0]? = w[i]? := by
        rw [List.getElem?_rotate (by omega),zero_add,Nat.mod_eq_of_lt hi]
      simp only [turn,he,freq_perm (List.rotate_perm w i),List.length_rotate]
  · rw [marks,sum_sigma]
    apply sum_congr rfl
    intro w _
    simp only [sum_const,card_range,nsmul_eq_mul]
    by_cases hw : w[0]? = some a
    · have hp : 0 < w.length := (List.getElem?_eq_some_iff.mp hw).choose
      rw [ite_eq_left hw,ite_eq_left hw,mul_div_cancel₀ _ (by positivity)]
    · simp [hw]

/-- Retain the suffixes of precisely the words with a specified first step. -/
def after (W : Family) (a : Step) := (W.filter fun w => w[0]? = some a).image List.tail

theorem head_eq (h : w[0]? = some a) : a :: w.tail = w := by
  cases w with
  | nil => simp at h
  | cons b w => simp at h; simp [h]

@[simp] theorem after_mem : w ∈ after W a ↔ a::w ∈ W := by
  rw [after,mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    rwa [head_eq he]
  · exact fun h => ⟨a::w,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem after_small (W : Family) (a : Step) : (after W a).card ≤ W.card :=
  card_image_le.trans (card_filter_le ..)

theorem after_symmetric (hW : Symmetric W) (a : Step) : Symmetric (after W a) := by
  intro u v hu he
  exact after_mem.mpr (hW (after_mem.mp hu) (he.cons a))

theorem transport (hW : Symmetric W) (f : Test) (a : Step) :
    ∑ w ∈ W, atStep a (freq w) * f (freq w) =
      ∑ v ∈ after W a, f (freq (a::v)) := by
  rw [rotate_sum hW,← sum_filter,after,sum_image]
  · apply sum_congr rfl
    intro w hw
    rw [head_eq (mem_filter.mp hw).2]
  · intro w hw v hv he
    rw [← head_eq (mem_filter.mp hw).2,← head_eq (mem_filter.mp hv).2,he]

theorem scale (a : Step) (w : Word) :
    (w.length:ℝ) * atStep a (freq w) = w.count a := by
  by_cases he : w.length = 0
  · have := List.length_eq_zero_iff.mp he
    simp [this]
  · exact mul_div_cancel₀ _ (by positivity)

/-- Deleting one letter changes every empirical frequency by at most 1/length. -/
theorem perturb (w : Word) (a b : Step) :
    |atStep b (freq (a::w)) - atStep b (freq w)| ≤ 1 / ((w.length:ℝ)+1) := by
  have hc : ((a::w).count b : ℝ) = (w.count b : ℝ) + (if a = b then 1 else 0) := by
    by_cases he : a = b <;> simp [he]
  have hm := scale b (a::w)
  rw [List.length_cons,Nat.cast_succ,hc] at hm
  have hz := scale b w
  have ht := in_range (freq w) b
  rw [le_div_iff₀ (by positivity),← abs_of_pos (show 0 < (w.length:ℝ)+1 by positivity),← abs_mul,abs_le]
  split at hm <;> constructor <;> nlinarith

theorem test_close {f : Test} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ v : Word, N ≤ v.length → ∀ a : Step,
      |f (freq (a::v)) - f (freq v)| ≤ ε := by
  obtain ⟨δ,hδ,hfδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε he
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N,fun v hv a => ?_⟩
  rw [← Real.dist_eq]
  apply le_of_lt
  apply hfδ
  rw [dist_pi_lt_iff hδ]
  intro b
  rw [Subtype.dist_eq,Real.dist_eq]
  exact lt_of_le_of_lt (perturb v a b)
    (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hv 1)) hN)

def suffixes (W : Family) : Word → Family
  | [] => W
  | a::p => suffixes (after W a) p

@[simp] theorem mem_suffixes : v ∈ suffixes W p ↔ p ++ v ∈ W := by
  induction p generalizing W with
  | nil => simp [suffixes]
  | cons a p ih => rw [suffixes,ih,after_mem,List.cons_append]

def weight : Word → Test
  | [] => fun _ => 1
  | a::p => fun s => atStep a s * weight p s

theorem cont_weight (p : Word) : Continuous (weight p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact (continuous_atStep a).mul ih

def value (W : Family) (f : Test) := ∑ w ∈ W, f (freq w)

theorem delete_one (a : Step) {f : Test} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ W : Family, Symmetric W → (∀ w ∈ W, N ≤ w.length) →
      |value W (fun s => atStep a s * f s) - value (after W a) f| ≤ W.card * ε := by
  obtain ⟨N,hN⟩ := test_close hf he
  refine ⟨N+1,fun W hW hl => ?_⟩
  rw [value,value,transport hW,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ after W a, ε := by
      apply sum_le_sum
      intro v hv
      exact hN v (Nat.le_of_succ_le_succ (hl _ (after_mem.mp hv))) a
    _ = (after W a).card * ε := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast after_small W a) he.le

/-- Replace any fixed prefix by its product of empirical frequencies.
The bound is uniform over permutation-invariant families of long words. -/
theorem delete_prefix (p : Word) (f : Test) (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ W : Family, Symmetric W → (∀ w ∈ W, N ≤ w.length) →
      |value W (fun s => weight p s * f s) - value (suffixes W p) f| ≤ W.card * ε := by
  induction p generalizing ε with
  | nil =>
    refine ⟨0,fun W _ _ => ?_⟩
    simp only [weight,one_mul,suffixes,sub_self,abs_zero]
    positivity
  | cons a p ih =>
    obtain ⟨N,hN⟩ := ih (half_pos he)
    obtain ⟨M,hM⟩ := delete_one a ((cont_weight p).mul hf) (half_pos he)
    refine ⟨max (N+1) M,fun W hW hl => ?_⟩
    have ht := hN _ (after_symmetric hW a) (fun v hv =>
      Nat.le_of_succ_le_succ ((max_le_iff.mp (hl _ (after_mem.mp hv))).1))
    have hu := hM W hW (fun w hw => (max_le_iff.mp (hl w hw)).2)
    have hc : ((after W a).card:ℝ) * (ε/2) ≤ W.card * (ε/2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast after_small W a) (half_pos he).le
    simp only [weight,suffixes,mul_assoc]
    exact (abs_sub_le _ _ _).trans ((add_le_add hu (ht.trans hc)).trans (by linarith))


def mean (n : ℕ) (f : Test) := value (routes n) f / (count n : ℝ)

theorem count_real (n : ℕ) : (0:ℝ) < count n := by exact_mod_cast count_pos n

/-- Two prefixes of the same displacement have exactly the same suffixes. -/
theorem exchange (p q : Word) (same : ∀ n, suffixes (routes n) p = suffixes (routes n) q)
    (f : Test) (hf : Continuous f) :
    Tendsto (fun n => mean n (fun s => (weight p s - weight q s)*f s)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨M,hM⟩ := delete_prefix p f hf he'
  obtain ⟨N,hN⟩ := delete_prefix q f hf he'
  refine ⟨2 * max M N, fun n hn => ?_⟩
  have hl : ∀ w ∈ routes n, max M N ≤ w.length := by
    intro w hw
    have := (bounds (mem_routes.mp hw)).1
    omega
  have hp := hM _ (symmetric_routes n) (fun w hw => (max_le_iff.mp (hl w hw)).1)
  have hq := hN _ (symmetric_routes n) (fun w hw => (max_le_iff.mp (hl w hw)).2)
  rw [same] at hp
  rw [abs_sub_comm] at hq
  have hc := count_real n
  rw [Real.dist_eq,sub_zero,mean,abs_div,abs_of_pos hc,div_lt_iff₀ hc]
  simp only [sub_mul,value,sum_sub_distrib]
  have ha := (abs_sub_le _ _ _).trans (add_le_add hp hq)
  refine lt_of_le_of_lt ha ?_
  change (count n:ℝ)*(ε/3) + count n*(ε/3) < ε*count n
  nlinarith

theorem short_exchange (n : ℕ) :
    suffixes (routes n) [D] = suffixes (routes n) [X,Y,Z] := by
  ext w
  simp only [mem_suffixes,mem_routes,Ends,List.cons_append,List.nil_append]
  simp
  omega

theorem long_exchange (n : ℕ) :
    suffixes (routes n) [T] = suffixes (routes n) [D,D] := by
  ext w
  simp only [mem_suffixes,mem_routes,Ends,List.cons_append,List.nil_append]
  simp
  omega

theorem after_D (n : ℕ) : after (routes (n+1)) D = routes n := by
  ext w
  simp [Ends]
  omega

theorem ratio_mean (n : ℕ) : mean (n+1) (atStep D) = (count n:ℝ)/count (n+1) := by
  have hh := transport (symmetric_routes (n+1)) (fun _ => 1) D
  simp only [mul_one,after_D,sum_const,nsmul_eq_mul] at hh
  rw [mean,value,hh]; rfl

theorem route_state (hw : w ∈ routes (n+1)) :
    atStep X (freq w) = atStep Y (freq w) ∧ atStep X (freq w) = atStep Z (freq w) ∧
    3 * atStep X (freq w) + atStep D (freq w) + atStep T (freq w) = 1 := by
  have h := mem_routes.mp hw
  have hp : 0 < w.length := by have := (bounds h).1; omega
  obtain ⟨hy,hz,_⟩ := h
  have hc : 3*(w.count X:ℝ)+w.count D+w.count T = w.length := by
    exact_mod_cast (show 3*w.count X+w.count D+w.count T = w.length by have := total w; omega)
  refine ⟨by simp [atStep,freq,hy],by simp [atStep,freq,hz],?_⟩
  have ht : (w.length : ℝ) ≠ 0 := by positivity
  simp only [atStep,freq]
  field_simp
  linarith

/- A divided difference converts the two prefix comparisons into the ratio. -/
def shape (t : ℝ) := 3*t + t^3 + t^6

def K (t x : ℝ) := x^2 + x*t + t^2
def slope (t x : ℝ) := 3 + K t x * (1 + x^3 + t^3)

theorem slope_pos {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) : 0 < slope t x := by
  unfold slope K
  positivity

theorem difference (t x : ℝ) : shape x - shape t = (x-t)*slope t x := by
  unfold shape slope K
  ring

theorem unique_pos {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (he : shape x = shape t) : x = t :=
  sub_eq_zero.mp ((mul_eq_zero.mp ((difference t x).symm.trans (sub_eq_zero.mpr he))).resolve_right
    (slope_pos ht hx.le).ne')

def testA (t : ℝ) (s : State) :=
  1 - K t (atStep X s) / slope t (atStep X s) * (1+atStep D s+(atStep X s)^3)

def testB (t : ℝ) (s : State) := -(K t (atStep X s) / slope t (atStep X s))

theorem tests {t : ℝ} (ht : 0 < t) : Continuous (testA t) ∧ Continuous (testB t) := by
  have hx := continuous_atStep X
  have hd := continuous_atStep D
  have hk : Continuous (fun s => K t (atStep X s)) := by unfold K; fun_prop
  have hs : Continuous (fun s => slope t (atStep X s)) := by unfold slope; fun_prop
  have hv := hk.div hs (fun s => (slope_pos ht (in_range s X).1).ne')
  refine ⟨?_,hv.neg⟩
  exact continuous_const.sub (hv.mul ((continuous_const.add hd).add (hx.pow 3)))

theorem balance {t : ℝ} (ht : 0 < t) (he : shape t = 1) (hw : w ∈ routes (n+1)) :
    (weight [D] (freq w)-weight [X,Y,Z] (freq w))*testA t (freq w) +
    (weight [T] (freq w)-weight [D,D] (freq w))*testB t (freq w) =
      atStep D (freq w)-t^3 := by
  obtain ⟨hy,hz,hc⟩ := route_state hw
  have hs := (slope_pos ht (in_range (freq w) X).1).ne'
  simp only [testA,testB,weight,mul_one,← hy,← hz]
  generalize atStep X (freq w) = x at *
  generalize atStep D (freq w) = y at *
  generalize atStep T (freq w) = z at *
  have hxy := difference t x
  rw [he,← hc] at hxy
  have hK : (x-t)*K t x = x^3-t^3 := by unfold K; ring
  unfold shape at hxy
  field_simp
  linear_combination K t x * hxy + slope t x * hK

theorem mean_balance {t : ℝ} (ht : 0 < t) (he : shape t = 1) (n : ℕ) :
    mean (n+1) (fun s => (weight [D] s-weight [X,Y,Z] s)*testA t s) +
    mean (n+1) (fun s => (weight [T] s-weight [D,D] s)*testB t s) =
      (count n:ℝ)/count (n+1)-t^3 := by
  rw [← ratio_mean]
  have hc := (count_real (n+1)).ne'
  rw [mean,mean,mean,← add_div,value,value,value,← sum_add_distrib]
  have hh := sum_congr (s₁ := routes (n+1)) rfl (fun w hw => balance ht he hw)
  rw [hh,sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div]
  rw [show ((routes (n+1)).card:ℝ) = count (n+1) from rfl,mul_div_cancel_left₀ _ hc]

theorem limit {t : ℝ} (ht : 0 < t) (he : shape t = 1) :
    Tendsto (fun n => (count (n+1):ℝ)/count n) atTop (𝓝 (t^3)⁻¹) := by
  have ha := exchange _ _ short_exchange (testA t) (tests ht).1
  have hb := exchange _ _ long_exchange (testB t) (tests ht).2
  have hu := ((ha.add hb).comp (tendsto_add_atTop_nat 1)).add_const (t^3)
  simp only [Function.comp_def,mean_balance ht he,sub_add_cancel,zero_add] at hu
  simpa only [inv_div] using hu.inv₀ (by positivity)

theorem root_exists : ∃ t : ℝ, t ∈ Set.Icc (3218496573/10000000000) (3218496574/10000000000) ∧
    shape t = 1 := by
  have hc : Continuous shape := by unfold shape; fun_prop
  exact intermediate_value_Icc (by norm_num) hc.continuousOn (by constructor <;> norm_num [shape])

theorem A339390 :
    ∃ t : ℝ, 0 < t ∧ 3*t+t^3+t^6 = 1 ∧
      29994446/1000000 < (t^3)⁻¹ ∧ (t^3)⁻¹ < 29994447/1000000 ∧
      Tendsto (fun n => (count (n+1):ℝ)/count n) atTop (𝓝 (t^3)⁻¹) := by
  obtain ⟨t,⟨hl,hu⟩,he⟩ := root_exists
  have ht : 0 < t := by linarith
  refine ⟨t,ht,he,?_,?_,limit ht he⟩
  · have hh := pow_le_pow_left₀ ht.le hu 3
    exact lt_of_lt_of_le (by norm_num) (inv_anti₀ (by positivity) hh)
  · have hh := pow_le_pow_left₀ (by norm_num) hl 3
    exact lt_of_le_of_lt (inv_anti₀ (by norm_num) hh) (by norm_num)

#print axioms transport
#print axioms delete_prefix
#print axioms exchange
#print axioms balance
#print axioms unique_pos
#print axioms limit
#print axioms A339390

/- A joint law for every fixed prefix, including unbalanced ones. -/
def Negligible (f : Test) :=
  ∀ g : Test, Continuous g →
    Tendsto (fun n => mean (n+1) (fun s => f s*g s)) atTop (𝓝 0)

variable {f g : Test}

theorem Negligible.transfer (hf : Negligible f)
    (he : ∀ n w, w ∈ routes (n+1) → f (freq w) = g (freq w)) : Negligible g := by
  intro h hh
  apply (hf h hh).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [mean,value]
  exact congrArg (· / (count (n+1):ℝ)) (sum_congr rfl fun w hw => by rw [he n w hw])

theorem Negligible.add (hf : Negligible f) (hg : Negligible g) :
    Negligible (fun s => f s+g s) := by
  intro h hh
  have ht := (hf h hh).add (hg h hh)
  simpa only [mean,value,← add_div,← sum_add_distrib,add_mul,add_zero] using ht

theorem Negligible.mul (hf : Negligible f) (hg : Continuous g) :
    Negligible (fun s => f s*g s) := by
  intro h hh
  simpa only [mul_assoc,Pi.mul_apply] using hf _ (hg.mul hh)

theorem prefix_rule {p q : Word}
    (he : ∀ n, suffixes (routes n) p = suffixes (routes n) q) :
    Negligible (fun s => weight p s - weight q s) := by
  exact fun h hh => (exchange p q he h hh).comp (tendsto_add_atTop_nat 1)

theorem typical_D {t : ℝ} (ht : 0 < t) (he : shape t = 1) :
    Negligible (fun s => atStep D s - t^3) :=
  (((prefix_rule short_exchange).mul (tests ht).1).add
    ((prefix_rule long_exchange).mul (tests ht).2)).transfer fun _ _ hw => balance ht he hw

theorem typical_X {t : ℝ} (ht : 0 < t) (he : shape t = 1) :
    Negligible (fun s => atStep X s - t) := by
  have hx := continuous_atStep X
  have hk : Continuous (fun s => K t (atStep X s)) := by unfold K; fun_prop
  have hp (s : State) : K t (atStep X s) ≠ 0 := by
    have := (in_range s X).1
    unfold K
    positivity
  have hu := (typical_D ht he).add
    ((prefix_rule short_exchange).mul (continuous_const (y := (-1:ℝ))))
  apply (hu.mul (hk.inv₀ hp)).transfer
  intro n w hw
  obtain ⟨hy,hz,_⟩ := route_state hw
  simp only [weight,← hy,← hz,mul_one,Pi.inv_apply]
  rw [← div_eq_mul_inv,div_eq_iff (hp _)]
  unfold K
  ring

def probability (t : ℝ) : Step → ℝ
  | X | Y | Z => t
  | D => t^3
  | T => t^6

theorem typical {t : ℝ} (ht : 0 < t) (he : shape t = 1) (a : Step) :
    Negligible (fun s => atStep a s - probability t a) := by
  have hx := typical_X ht he
  have hd := typical_D ht he
  match a with
  | X => exact hx
  | Y => exact hx.transfer (fun _ _ hw => by rw [(route_state hw).1,probability])
  | Z => exact hx.transfer (fun _ _ hw => by rw [(route_state hw).2.1,probability])
  | D => exact hd
  | T =>
    apply ((prefix_rule long_exchange).add
      (hd.mul ((continuous_atStep D).add (continuous_const (y := t^3))))).transfer
    intro n w _
    simp only [weight,probability,mul_one,Pi.add_apply]
    ring

def mass (t : ℝ) : Word → ℝ
  | [] => 1
  | a::p => probability t a * mass t p

theorem typical_word {t : ℝ} (ht : 0 < t) (he : shape t = 1) (p : Word) :
    Negligible (fun s => weight p s - mass t p) := by
  induction p with
  | nil =>
    intro g _
    simp [mass,weight,mean,value]
  | cons a p ih =>
    apply (((typical ht he a).mul (cont_weight p)).add
      (ih.mul (continuous_const (y := probability t a)))).transfer
    intro n w _
    rw [weight,mass]
    ring

theorem prefix_approx (p : Word) :
    Tendsto (fun n => mean n (weight p) - ((suffixes (routes n) p).card:ℝ) / count n)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N,hN⟩ := delete_prefix p (fun _ => 1) continuous_const (half_pos he)
  refine ⟨2*N,fun n hn => ?_⟩
  have hh := hN _ (symmetric_routes n) (fun w hw => by
    have := (bounds (mem_routes.mp hw)).1
    omega)
  have hc := count_real n
  simp only [mul_one,value,sum_const,nsmul_eq_mul] at hh
  rw [Real.dist_eq,sub_zero,mean,value,← sub_div,abs_div,abs_of_pos hc,div_lt_iff₀ hc]
  refine lt_of_le_of_lt hh ?_
  change (count n:ℝ) * (ε/2) < ε * count n
  nlinarith

/-- Asymptotic independence of the first letters of a uniform diagonal path.
The cardinality in the numerator counts paths beginning with p, by deleting p. -/
theorem prefix_limit {t : ℝ} (ht : 0 < t) (he : shape t = 1) (p : Word) :
    Tendsto (fun n => ((suffixes (routes (n+1)) p).card:ℝ) / count (n+1))
      atTop (𝓝 (mass t p)) := by
  have hu := typical_word ht he p (fun _ => 1) continuous_const
  have hv : Tendsto (fun n => mean (n+1) (weight p) - mass t p) atTop (𝓝 0) := by
    apply hu.congr'
    refine Eventually.of_forall fun n => ?_
    simp only [mean,value,mul_one,sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div]
    rw [show ((routes (n+1)).card:ℝ) = count (n+1) from rfl,
      mul_div_cancel_left₀ _ (count_real _).ne']
  have hw := (hv.add_const (mass t p)).sub ((prefix_approx p).comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def,sub_add_cancel,sub_sub_cancel,zero_add,sub_zero] using hw

#print axioms typical_word
#print axioms prefix_limit

theorem suffix_count (n : ℕ) (p : Word) :
    ((routes n).filter fun w => p.IsPrefix w).card = (suffixes (routes n) p).card := by
  have he : (routes n).filter (fun w => p.IsPrefix w) =
      (suffixes (routes n) p).image (fun v => p ++ v) := by
    ext w
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hw,v,rfl⟩
      exact ⟨v,mem_suffixes.mpr hw,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨mem_suffixes.mp hv,⟨v,rfl⟩⟩
  rw [he,card_image_of_injective _ (fun _ _ h => List.append_cancel_left h)]

theorem prefix_law {t : ℝ} (ht : 0 < t) (he : shape t = 1) (p : Word) :
    Tendsto (fun n => (((routes n).filter fun w => p.IsPrefix w).card:ℝ) / count n)
      atTop (𝓝 (mass t p)) := by
  simp only [suffix_count]
  exact (tendsto_add_atTop_iff_nat 1).mp (prefix_limit ht he p)

#print axioms prefix_law

end
end DiagonalPathRatio
end
