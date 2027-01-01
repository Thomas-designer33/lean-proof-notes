/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The maximum sum of a partition's multiplicity lengths. A325413.
  The cost beyond the first unit of each part pays for later generations.
-/
module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace OmegaMaximum
open Finset

abbrev Parts := Multiset ℕ
variable {p q : Parts} {n k a b : ℕ}

def Good (p : Parts) := ∀ i ∈ p, 1 ≤ i

/-- The multiset of positive multiplicities, without regard to order. -/
def freq (p : Parts) : Parts := p.toFinset.val.map (fun i => p.count i)

theorem mem_freq : a ∈ freq p ↔ ∃ i ∈ p, p.count i = a := by
  simp [freq]

theorem freq_good (p : Parts) : Good (freq p) := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_freq.mp ha
  exact Multiset.count_pos.mpr hi

theorem freq_card (p : Parts) : (freq p).card = p.toFinset.card := by
  rw [freq,Multiset.card_map]; rfl

theorem freq_sum (p : Parts) : (freq p).sum = p.card := by
  change ∑ i ∈ p.toFinset, p.count i = p.card
  exact Multiset.toFinset_sum_count_eq p

def cost (p : Parts) := ∑ i ∈ p.toFinset, (i-1) * p.count i

theorem split (h : Good p) : p.sum = p.card + cost p := by
  rw [Finset.sum_multiset_count,← Multiset.toFinset_sum_count_eq p,cost,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := h i (Multiset.mem_toFinset.mp hi)
  change p.count i * i = _
  calc
    _ = (i-1+1)*p.count i := by rw [Nat.sub_add_cancel this,mul_comm]
    _ = _ := by ring

theorem freq_le (p : Parts) : (freq p).card ≤ p.card :=
  (freq_card p).trans_le (Multiset.toFinset_card_le p)

theorem freq_pos (h : 0 < p.card) : 0 < (freq p).card := by
  obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp h
  exact Multiset.card_pos_iff_exists_mem.mpr ⟨_,mem_freq.mpr ⟨i,hi,rfl⟩⟩

theorem distinct_bound (s : Finset ℕ) (h : ∀ i ∈ s, 1 ≤ i) :
    s.card ^ 2 ≤ 2 * (∑ i ∈ s, (i-1)) + s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hna : a ∉ s := fun he => lt_irrefl a (ha a he)
    have hp : 1 ≤ a := h a (mem_insert_self ..)
    have hs : ∀ i ∈ s, 1 ≤ i := fun i hi => h i (mem_insert_of_mem hi)
    have hh : s ⊆ Icc 1 (a-1) := fun i hi => mem_Icc.mpr ⟨hs i hi,by have := ha i hi; omega⟩
    have hl := card_le_card hh
    rw [Nat.card_Icc] at hl
    rw [card_insert_of_notMem hna,sum_insert hna]
    nlinarith [ih hs,show s.card ≤ a-1 by omega]

theorem cost_le_each (p : Parts) (i : ℕ) (hi : i ∈ p.toFinset) :
    i-1 ≤ (i-1)*p.count i := by
  have : 0 < p.count i := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hi)
  exact Nat.le_mul_of_pos_right _ this

theorem cost_bound (h : Good p) :
    (freq p).card ^ 2 ≤ 2*cost p + (freq p).card := by
  rw [freq_card]
  have hf := distinct_bound p.toFinset (fun _ hi => h _ (Multiset.mem_toFinset.mp hi))
  have hh : (∑ i ∈ p.toFinset, (i-1)) ≤ cost p := sum_le_sum (cost_le_each p)
  omega

/-- At equality, every part other than 1 is unique. Consequently the next
multiplicity multiset has at most two distinct values. -/
theorem tight (h : Good p) (he : (freq p).card ^ 2 = 2*cost p + (freq p).card) :
    (freq (freq p)).card ≤ 2 := by
  have hd := distinct_bound p.toFinset (fun _ hi => h _ (Multiset.mem_toFinset.mp hi))
  have hh : (∑ i ∈ p.toFinset, (i-1)) ≤ cost p := sum_le_sum (cost_le_each p)
  rw [freq_card] at he
  have eq : (∑ i ∈ p.toFinset, (i-1)) = cost p := by omega
  have hall := (sum_eq_sum_iff_of_le (cost_le_each p)).mp eq
  have hs : (freq p).toFinset ⊆ ({1,p.count 1} : Finset ℕ) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_freq.mp (Multiset.mem_toFinset.mp ha)
    by_cases hi1 : i = 1
    · simp [hi1]
    have hh' := hall i (Multiset.mem_toFinset.mpr hi)
    have h1 : p.count i = 1 := by
      have hp := h i hi
      exact Nat.eq_of_mul_eq_mul_left (show 0 < i-1 by omega) (by rw [mul_one]; exact hh'.symm)
    simp [h1]
  rw [freq_card]
  exact (card_le_card hs).trans (by simpa using card_insert_le 1 ({p.count 1} : Finset ℕ))

theorem nodup_tail (h : (freq p).card = p.card) : (freq (freq p)).card ≤ 1 := by
  have hd := Multiset.toFinset_card_eq_card_iff_nodup.mp ((freq_card p).symm.trans h)
  have hs : (freq p).toFinset ⊆ ({1} : Finset ℕ) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_freq.mp (Multiset.mem_toFinset.mp ha)
    exact mem_singleton.mpr (Multiset.count_eq_one_of_mem hd hi)
  rw [freq_card]
  exact (card_le_card hs).trans (by simp)

theorem smaller (h : Good p) (hp : 2 ≤ p.card) : (freq p).card < p.sum := by
  have hb := cost_bound h
  have hl := freq_le p
  rw [split h]
  by_contra! hh
  have he : cost p = 0 := by omega
  rw [he] at hb
  nlinarith

noncomputable section
open scoped Classical

/-- Sum of lengths, including the final singleton. -/
def score (p : Parts) : ℕ :=
  if _h : Good p ∧ 2 ≤ p.card then p.card + score (freq p) else p.card
termination_by p.sum + p.card
decreasing_by
  rw [freq_sum]
  have := smaller _h.1 _h.2
  omega

theorem score_small (h : p.card ≤ 1) : score p = p.card := by
  rw [score,dite_eq_right (by omega : ¬(Good p ∧ 2 ≤ p.card))]

theorem score_step (h : Good p) (hp : 2 ≤ p.card) : score p = p.card + score (freq p) := by
  rw [score,dite_eq_left ⟨h,hp⟩]


theorem score_two (h : Good p) (hp : p.card ≤ 2) : score p ≤ 5 := by
  by_cases hs : p.card ≤ 1
  · rw [score_small hs]; omega
  rw [score_step h (by omega)]
  by_cases hk : (freq p).card ≤ 1
  · rw [score_small hk]; omega
  have := freq_le p
  have ht := nodup_tail (show (freq p).card = p.card by omega)
  rw [score_step (freq_good p) (by omega),score_small ht]
  omega

/-- The bound is stated additively to keep the exceptional weights visible. -/
def best (n : ℕ) : ℕ :=
  if n ≤ 1 then n else if n ≤ 2 then n+1 else if n ≤ 3 then n+2 else if n ≤ 6 then n+4 else n+5

theorem two_layers (h : Good p) (hp : 2 ≤ (freq p).card) :
    score p = p.card + (freq p).card + score (freq (freq p)) := by
  rw [score_step h (hp.trans (freq_le p)),score_step (freq_good p) hp,add_assoc]

/-- If k is small relative to the weight, the induction cost is already paid.
Only the cases of equality in the distinct-parts bound need more care. -/
theorem budget {l d k u : ℕ} (hk : 2 ≤ k) (hl : k ≤ l)
    (hd : k^2 ≤ 2*d+k) (hu : u ≤ best k)
    (ht : k^2 = 2*d+k → u ≤ 5) (he : k = l → u ≤ 1) :
    l+k+u ≤ best (l+d) := by
  have hd1 : 1 ≤ d := by nlinarith
  have hd3 : 3 ≤ k → 3 ≤ d := by
    intro h
    by_contra! hh
    nlinarith
  have hd4 : 4 ≤ k → 6 ≤ d := by
    intro h
    by_contra! hh
    nlinarith
  have hd5 : 5 ≤ k → 2*k ≤ d := by
    intro h
    nlinarith
  have ht4 : k = 4 → d = 6 → u ≤ 5 := fun h h' => ht (by rw [h,h']; rfl)
  unfold best at *
  split_ifs at hu ⊢ <;> omega

theorem upper (p : Parts) (h : Good p) : score p ≤ best p.sum := by
  induction p using WellFounded.induction (measure (fun q : Parts => q.sum)).wf with
  | h p ih =>
    by_cases hp : p.card ≤ 1
    · rw [score_small hp,split h]
      unfold best; split_ifs <;> omega
    by_cases hk : (freq p).card ≤ 1
    · rw [score_step h (by omega),score_small hk,split h]
      unfold best; split_ifs <;> omega
    have hu := ih (freq (freq p)) (show (freq (freq p)).sum < p.sum by
      rw [freq_sum]; exact smaller h (by omega)) (freq_good _)
    rw [freq_sum] at hu
    rw [two_layers h (by omega),split h]
    apply budget (by omega) (freq_le p) (cost_bound h) hu
    · exact fun he => score_two (freq_good _) (tight h he)
    · intro he
      have ht := nodup_tail he
      rw [score_small ht]
      exact ht



theorem freq_constant (ha : a ≠ 0) (b : ℕ) :
    freq (Multiset.replicate a b) = {a} := by
  simp [freq,Multiset.toFinset_replicate,ha]

theorem fresh (hb : b ∉ p) : freq (b ::ₘ p) = 1 ::ₘ freq p := by
  have hn : b ∉ p.toFinset := by simpa using hb
  rw [freq,Multiset.toFinset_cons,Finset.insert_val_of_notMem hn,Multiset.map_cons,freq]
  have he : (b ::ₘ p).count b = 1 := by simp [Multiset.count_eq_zero_of_notMem hb]
  rw [he]
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  have hne : b ≠ x := fun eq => hn (eq.symm ▸ hx)
  simp [Ne.symm hne]

theorem good_one (n : ℕ) : Good (Multiset.replicate n 1) := by
  intro i hi
  obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp hi
  exact le_rfl

theorem good_cons (h : Good p) (ha : 1 ≤ a) : Good (a ::ₘ p) := by
  intro i hi
  rcases Multiset.mem_cons.mp hi with rfl|hi
  · exact ha
  · exact h _ hi

theorem unit_weight (n : ℕ) : (Multiset.replicate n 1).sum = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ,Multiset.sum_cons,ih,add_comm]

theorem unit_score (n : ℕ) : score (Multiset.replicate n 1) = if n ≤ 1 then n else n+1 := by
  split
  next hn => rw [score_small (by simpa using hn),Multiset.card_replicate]
  next hn =>
    rw [score_step (good_one n) (by rw [Multiset.card_replicate]; omega),
      freq_constant (by omega),score_small (by simp)]
    simp

theorem unequal_score (ha : 2 ≤ a) : score (a ::ₘ ({1} : Parts)) = 5 := by
  have hg : Good (a ::ₘ ({1} : Parts)) := good_cons (by simp [Good]) (by omega)
  have hne : a ∉ ({1} : Parts) := by simp; omega
  rw [score_step hg (by simp),fresh hne]
  have he : 1 ::ₘ freq ({1} : Parts) = Multiset.replicate 2 1 := by
    rw [show freq ({1} : Parts) = {1} from by simpa using freq_constant (a := 1) (by omega) 1]
    simp [Multiset.replicate_succ]
  rw [he,unit_score]
  simp

theorem pair_score (ha : 2 ≤ a) : score (2 ::ₘ Multiset.replicate a 1) = a+6 := by
  have hg := good_cons (good_one a) (a := 2) (by omega)
  have hf : (2:ℕ) ∉ Multiset.replicate a 1 := by simp [Multiset.mem_replicate]
  rw [score_step hg (by simp; omega),fresh hf,freq_constant (by omega),
    show 1 ::ₘ ({a} : Parts) = a ::ₘ ({1} : Parts) from Multiset.cons_swap ..,unequal_score ha]
  simp

theorem triple_score (ha : 2 ≤ a) :
    score (3 ::ₘ 2 ::ₘ Multiset.replicate a 1) = a+10 := by
  have hg := good_cons (good_cons (good_one a) (a := 2) (by omega)) (a := 3) (by omega)
  have h2 : (2:ℕ) ∉ Multiset.replicate a 1 := by simp [Multiset.mem_replicate]
  have h3 : (3:ℕ) ∉ 2 ::ₘ Multiset.replicate a 1 := by simp [Multiset.mem_replicate]
  have he : 1 ::ₘ 1 ::ₘ ({a} : Parts) = a ::ₘ Multiset.replicate 2 1 := by
    change 1 ::ₘ 1 ::ₘ a ::ₘ (0 : Parts) = _
    rw [Multiset.cons_swap 1 a,Multiset.cons_swap 1 a]
    simp [Multiset.replicate_succ]
  have hi : a ∉ Multiset.replicate 2 1 := by simp; omega
  rw [score_step hg (by simp),fresh h3,fresh h2,freq_constant (by omega),he,
    score_step (good_cons (good_one 2) (by omega)) (by simp),fresh hi,
    freq_constant (by omega),show 1 ::ₘ ({2} : Parts) = 2 ::ₘ ({1} : Parts) from Multiset.cons_swap ..,
    unequal_score (by omega)]
  simp



def values (n : ℕ) : Set ℕ := {v | ∃ p : Parts, Good p ∧ p.sum = n ∧ score p = v}

theorem attained (n : ℕ) : best n ∈ values n := by
  by_cases h2 : n ≤ 2
  · refine ⟨_,good_one n,unit_weight n,?_⟩
    rw [unit_score]; unfold best; split_ifs <;> omega
  by_cases h3 : n ≤ 3
  · refine ⟨2 ::ₘ ({1} : Parts),good_cons (by simp [Good]) (by omega),?_,?_⟩
    · simp; omega
    · rw [unequal_score (by omega)]; unfold best; split_ifs <;> omega
  by_cases h6 : n ≤ 6
  · refine ⟨2 ::ₘ Multiset.replicate (n-2) 1,good_cons (good_one _) (by omega),?_,?_⟩
    · rw [Multiset.sum_cons,unit_weight]; omega
    · rw [pair_score (by omega)]; unfold best; split_ifs <;> omega
  refine ⟨3 ::ₘ 2 ::ₘ Multiset.replicate (n-5) 1,
    good_cons (good_cons (good_one _) (by omega)) (by omega),?_,?_⟩
  · rw [Multiset.sum_cons,Multiset.sum_cons,unit_weight]; omega
  · rw [triple_score (by omega)]; unfold best; split_ifs <;> omega

theorem maximum (n : ℕ) : IsGreatest (values n) (best n) := by
  refine ⟨attained n,?_⟩
  rintro _ ⟨p,h,rfl,rfl⟩
  exact upper p h

def maximumScore (n : ℕ) := sSup (values n)

theorem exact_score (n : ℕ) : maximumScore n = best n := (maximum n).csSup_eq

theorem A325413 (x : ℕ) :
    (∃ n, maximumScore n = x) ↔ x ∉ ({2,4,6,7,11} : Finset ℕ) := by
  simp only [mem_insert,mem_singleton,exact_score]
  constructor
  · rintro ⟨n,rfl⟩
    unfold best; split_ifs <;> omega
  · intro h
    refine ⟨if x ≤ 1 then x else if x ≤ 3 then x-1 else if x ≤ 5 then x-2
      else if x ≤ 10 then x-4 else x-5,?_⟩
    unfold best; split_ifs <;> omega

/-- The second possible length of an optimizer only starts at weight 14. -/
theorem optimal_cost (h : Good p) (hn : 7 ≤ p.sum) (hs : score p = p.sum+5) :
    cost p = 3 ∨ cost p = 7 ∧ 14 ≤ p.sum := by
  have hsplit := split h
  by_cases hp : p.card ≤ 1
  · rw [score_small hp] at hs; omega
  by_cases hk : (freq p).card ≤ 1
  · rw [score_step h (by omega),score_small hk] at hs; omega
  rw [two_layers h (by omega)] at hs
  have hu := upper (freq (freq p)) (freq_good _)
  rw [freq_sum] at hu
  have hd := cost_bound h
  have hl := freq_le p
  have ht : (freq p).card ^ 2 = 2*cost p + (freq p).card →
      score (freq (freq p)) ≤ 5 := fun he => score_two (freq_good _) (tight h he)
  have hd1 : 1 ≤ cost p := by
    have : 2 ≤ (freq p).card := by omega
    nlinarith
  have hd3 : 3 ≤ (freq p).card → 3 ≤ cost p := by intro; nlinarith
  have hd4 : 4 ≤ (freq p).card → 6 ≤ cost p := by intro; nlinarith
  have hd5 : 5 ≤ (freq p).card → 2*(freq p).card ≤ cost p := by intro; nlinarith
  have hd6 : 6 ≤ (freq p).card → 2*(freq p).card < cost p := by intro; nlinarith
  have ht4 : (freq p).card = 4 → cost p = 6 → score (freq (freq p)) ≤ 5 :=
    fun h h' => ht (by rw [h,h']; rfl)
  have more : 5 < score (freq (freq p)) → (freq p).card+3 ≤ p.card := by
    intro hbig
    have hh : 3 ≤ (freq (freq p)).card := by
      by_contra! hc
      have := score_two (freq_good _) (by omega : (freq (freq p)).card ≤ 2)
      omega
    have hb := cost_bound (freq_good p)
    have he := split (freq_good p)
    rw [freq_sum] at he
    nlinarith
  unfold best at hu
  split_ifs at hu <;> omega

theorem twice (hb : b ∉ p) : freq (b ::ₘ b ::ₘ p) = 2 ::ₘ freq p := by
  have hn : b ∉ p.toFinset := by simpa using hb
  rw [freq,Multiset.toFinset_cons,Multiset.toFinset_cons,Finset.insert_idem,
    Finset.insert_val_of_notMem hn,Multiset.map_cons,freq]
  have he : (b ::ₘ b ::ₘ p).count b = 2 := by simp [Multiset.count_eq_zero_of_notMem hb]
  rw [he]
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  have hne : b ≠ x := fun eq => hn (eq.symm ▸ hx)
  simp [Ne.symm hne]

theorem quad_score (ha : 3 ≤ a) :
    score (4 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ Multiset.replicate a 1) = a+16 := by
  have hg : Good (4 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ Multiset.replicate a 1) :=
    good_cons (good_cons (good_cons (good_cons (good_one _) (by omega)) (by omega))
      (by omega)) (by omega)
  have h2 : (2:ℕ) ∉ Multiset.replicate a 1 := by simp [Multiset.mem_replicate]
  have h3 : (3:ℕ) ∉ 2 ::ₘ 2 ::ₘ Multiset.replicate a 1 := by simp [Multiset.mem_replicate]
  have h4 : (4:ℕ) ∉ 3 ::ₘ 2 ::ₘ 2 ::ₘ Multiset.replicate a 1 := by simp [Multiset.mem_replicate]
  have h1 : (1:ℕ) ∉ 2 ::ₘ ({a} : Parts) := by simp; omega
  have hi : (2:ℕ) ∉ ({a} : Parts) := by simp; omega
  have he : freq ({a} : Parts) = {1} := by simpa using freq_constant (a := 1) (by omega) a
  have eq : 1 ::ₘ ({1} : Parts) = Multiset.replicate 2 1 := by simp [Multiset.replicate_succ]
  rw [two_layers hg (by rw [fresh h4,fresh h3,twice h2]; simp),
    fresh h4,fresh h3,twice h2,freq_constant (by omega),twice h1,fresh hi,he,eq,
    pair_score (by omega)]
  simp

theorem optimal_lengths (hn : 7 ≤ n) (l : ℕ) :
    (∃ p : Parts, Good p ∧ p.sum = n ∧ score p = maximumScore n ∧ p.card = l) ↔
      l+3 = n ∨ l+7 = n ∧ 14 ≤ n := by
  rw [exact_score,show best n = n+5 by unfold best; split_ifs <;> omega]
  constructor
  · rintro ⟨p,h,rfl,hs,rfl⟩
    have := optimal_cost h hn hs
    have := split h
    omega
  rintro (he | ⟨he,hh⟩)
  · refine ⟨3 ::ₘ 2 ::ₘ Multiset.replicate (n-5) 1,
      good_cons (good_cons (good_one _) (by omega)) (by omega),?_,?_,?_⟩
    · rw [Multiset.sum_cons,Multiset.sum_cons,unit_weight]; omega
    · rw [triple_score (by omega)]; omega
    · simp; omega
  · refine ⟨4 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ Multiset.replicate (n-11) 1,
      good_cons (good_cons (good_cons (good_cons (good_one _) (by omega)) (by omega))
        (by omega)) (by omega),?_,?_,?_⟩
    · simp only [Multiset.sum_cons,unit_weight]; omega
    · rw [quad_score (by omega)]; omega
    · simp; omega

#print axioms maximum
#print axioms exact_score
#print axioms A325413
#print axioms optimal_lengths

end
end OmegaMaximum
end
