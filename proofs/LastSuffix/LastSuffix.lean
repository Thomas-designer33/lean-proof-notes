/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Rémy Sigrist's five leftmost digit walks,
  A340250 and A340253 to A340256.
  Lower positions are indexed first. No tie-breaking assumption is needed.
  The proof uses the last visit to a suffix before the width increases.
-/
module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Basic


@[expose] public section
noncomputable section
open Finset Function
namespace LastSuffix

def weight (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => weight b i*b i

def dig (b : ℕ → ℕ) (x i : ℕ) := x / weight b i % b i
def agree (b : ℕ → ℕ) (x y k : ℕ) := ∀ i<k, dig b x i=dig b y i

variable {b a : ℕ → ℕ} {x y i k : ℕ}

lemma expand (b : ℕ → ℕ) (x i : ℕ) :
    x / weight b i = dig b x i + b i * (x / weight b (i+1)) := by
  rw [dig,weight,←Nat.div_div_eq_div_mul,Nat.mod_add_div]

lemma decode (e : x / weight b k=y / weight b k) (h : agree b x y k) : x=y := by
  induction k with
  | zero => simpa [weight] using e
  | succ k ih =>
    apply ih
    · rw [expand b x k,expand b y k,h k (by omega),e]
    · exact fun j hj => h j (by omega)

structure Walk (b a : ℕ → ℕ) : Prop where
  radix (j : ℕ) : 2 ≤ b j
  start : a 0=0
  unique : Injective a
  move (n : ℕ) : ∃ l i : ℕ, a n < weight b l ∧ (∀ j<l, weight b j ≤ a n) ∧
    i ≤ l ∧ (∀ j, j≠i → dig b (a (n+1)) j=dig b (a n) j) ∧
    ∀ j<l, (i=l ∨ i<j) → ∀ d < b j, ∃ t≤n,
      ∀ q, dig b (a t) q = if q=j then d else dig b (a n) q

variable (g : Walk b a)
include g

lemma grows (i : ℕ) : i < weight b i := by
  induction i with
  | zero => simp [weight]
  | succ i ih =>
    rw [weight]
    have h := Nat.mul_le_mul_left (weight b i) (g.radix i)
    omega

lemma mono : StrictMono (weight b) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have t := grows g j
  have u := Nat.mul_le_mul_left (weight b j) (g.radix j)
  rw [weight]
  omega

lemma upper (h : ∀ i, k ≤ i → dig b x i = 0) : x<weight b k := by
  have t (j : ℕ) (lo : k ≤ j) (hj : x<weight b j) : x<weight b k := by
    induction j,lo using Nat.le_induction with
    | base => exact hj
    | succ j lo ih =>
      apply ih
      have e := expand b x j
      rw [h j lo,Nat.div_eq_of_lt hj, Nat.mul_zero,Nat.add_zero] at e
      exact (Nat.div_eq_zero_iff.mp e).resolve_left (by have := grows g j;omega)
  exact t (k+x) (by omega) (by have := grows g (k+x);omega)

lemma short (h : x<weight b k) (hi : k ≤ i) : dig b x i=0 := by
  rw [dig,Nat.div_eq_of_lt (lt_of_lt_of_le h ((mono g).monotone hi)),Nat.zero_mod]

lemma noSkip {n : ℕ} (h : a n<weight b k) : a (n+1)<weight b (k+1) := by
  obtain ⟨l,j,_,lo,hj,w,_⟩ := g.move n
  have hl : l≤k := by
    by_contra! t
    exact (lo k t).not_gt h
  apply upper g
  intro q hq
  rw [w q (by omega)]
  exact short g h (by omega)

lemma escapes (k : ℕ) : ∃ t, weight b k ≤ a t := by
  by_contra! h
  let f : Fin (weight b k+1) → Fin (weight b k) := fun i => ⟨a i, h i⟩
  have u : Injective f := fun i j e => Fin.ext (g.unique (congrArg Fin.val e))
  have v := Fintype.card_le_of_injective f u
  simp at v
  omega

def cut (g : Walk b a) (k : ℕ) := Nat.find (escapes g k)

lemma outside (k : ℕ) : weight b k ≤ a (cut g k) := Nat.find_spec (escapes g k)
lemma inside {n : ℕ} (h : n<cut g k) : a n<weight b k :=
  Nat.lt_of_not_ge (Nat.find_min (escapes g k) h)

lemma entry (k : ℕ) : cut g k < cut g (k+1) := by
  have v := outside g (k+1)
  have u : 0<cut g (k+1) := by
    by_contra! t
    rw [show cut g (k+1)=0 by omega,g.start] at v
    have := grows g (k+1)
    omega
  by_contra! h
  have f := noSkip g (inside g (k:=k) (n:=cut g (k+1)-1) (by omega))
  rw [Nat.sub_add_cancel u] at f
  omega

/-- Extend agreement with the target by one digit at the last matching suffix. -/
lemma longer (old : ∀ y<weight b k, ∃ n<cut g k, a n=y)
    (top : weight b k ≤ x) (bound : x<weight b (k+1))
    (hi : i<k+1)
    (seed : ∃ n, cut g k ≤ n ∧ n<cut g (k+1) ∧ agree b (a n) x i) :
    ∃ n, cut g k ≤ n ∧ n<cut g (k+1) ∧ agree b (a n) x (i+1) := by
  classical
  let U := (range (cut g (k+1))).filter fun t => agree b (a t) x i
  obtain ⟨r,hr,hr',eqr⟩ := seed
  have hrU : r ∈ U := mem_filter.mpr ⟨mem_range.mpr hr',eqr⟩
  obtain ⟨t,ht,hm⟩ := exists_max_image U id ⟨r,hrU⟩
  obtain ⟨ht',same⟩ := mem_filter.mp ht
  have ht0 : cut g k ≤ t := le_trans hr (hm _ hrU)
  have ht1 := mem_range.mp ht'
  have ht2 : weight b k ≤ a t := by
    by_contra! z
    obtain ⟨n,hn,e⟩ := old _ z
    have := g.unique e
    omega
  obtain ⟨l,j,hl,lo,hj,fix,prio⟩ := g.move t
  have eq : l=k+1 := by
    apply le_antisymm
    · by_contra! h
      exact (lo (k+1) h).not_gt (inside g ht1)
    · by_contra! h
      have := (mono g).monotone (show l≤k by omega)
      omega
  subst l
  have leave : j=k+1 ∨ j < i := by
    by_contra! e
    have keep : a (t+1)<weight b (k+1) := by
      apply upper g
      intro q hq
      rw [fix q (by omega)]
      exact short g hl hq
    have small : t+1<cut g (k+1) := by
      by_contra! u
      rw [show t+1=cut g (k+1) by omega] at keep
      exact (outside g _).not_gt keep
    apply Nat.not_succ_le_self t
    apply hm (t+1)
    refine mem_filter.mpr ⟨mem_range.mpr small,?_⟩
    intro q hq
    rw [fix q (by omega),same q hq]
  obtain ⟨n,hn,d⟩ := prio i hi leave (dig b x i)
    (Nat.mod_lt _ (by have := g.radix i;omega))
  refine ⟨n,?_,by omega,?_⟩
  · by_contra! h
    have z := inside g h
    have z' := short g (i:=k) z le_rfl
    rw [d] at z'
    split at z' <;> rename_i e
    · apply top.not_gt
      apply upper g
      intro q hq
      by_cases w : q=k
      · rwa [w,e]
      · exact short g bound (by omega)
    · apply ht2.not_gt
      apply upper g
      intro q hq
      by_cases w : q=k
      · rwa [w]
      · exact short g hl (by omega)
  · intro q hq
    rw [d]
    split
    · congr 1;omega
    · exact same q (by omega)

theorem complete (k : ℕ) : ∀ x<weight b k, ∃ n<cut g k, a n=x := by
  induction k with
  | zero =>
    intro x hx
    rw [weight] at hx
    have t := outside g 0
    have u : 0<cut g 0 := by
      by_contra! z
      rw [show cut g 0=0 by omega,g.start,weight] at t
      omega
    exact ⟨0,u,g.start.trans (by omega)⟩
  | succ k ih =>
    intro x hx
    by_cases h : x<weight b k
    · obtain ⟨i,hi,e⟩ := ih x h
      exact ⟨i,hi.trans (entry g k),e⟩
    have u (j : ℕ) (hj : j≤k+1) :
        ∃ t, cut g k ≤ t ∧ t<cut g (k+1) ∧ agree b (a t) x j := by
      induction j with
      | zero => exact ⟨_,le_rfl,entry g k,fun i hi => by omega⟩
      | succ j h' => exact longer g ih (by omega) hx (by omega) (h' (by omega))
    obtain ⟨t,_,ht,d⟩ := u (k+1) le_rfl
    exact ⟨t,ht,decode ((Nat.div_eq_of_lt (inside g ht)).trans (Nat.div_eq_of_lt hx).symm) d⟩

theorem permutation : Bijective a := by
  refine ⟨g.unique,fun x => ?_⟩
  obtain ⟨t,_,e⟩ := complete g x x (grows g x)
  exact ⟨t,e⟩

#print axioms longer
#print axioms complete
#print axioms permutation
/-- The first time an extra digit is needed is exactly the product of the radices. -/
theorem exactTime (k : ℕ) : cut g k = weight b k := by
  let f : Fin (cut g k) → Fin (weight b k) := fun i => ⟨a i,inside g i.isLt⟩
  have u : Injective f := fun i j e => Fin.ext (g.unique (congrArg Fin.val e))
  have v : Surjective f := by
    intro x
    obtain ⟨i,h,e⟩ := complete g k x x.isLt
    exact ⟨⟨i,h⟩,Fin.ext e⟩
  simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.ofBijective f ⟨u,v⟩)

theorem interval (k n : ℕ) : a n < weight b k ↔ n < weight b k := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := complete g k _ h
    rwa [exactTime,g.unique e] at hi
  · intro h
    exact inside g (by rwa [exactTime])

#print axioms exactTime
#print axioms interval

end LastSuffix
end
