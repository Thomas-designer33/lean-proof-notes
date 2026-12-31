/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Peter Bala's conjectural double sum in OEIS A000275 (2011).
  A sign-reversing bijection works for any number of permutations.
  All counting arguments use cardinalities and order embeddings.
-/
module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section
noncomputable section
namespace RisingPairs
open Finset PowerSeries
open scoped Classical

abbrev Rows (d N n : ℕ) := Fin d → Fin n → Fin N
variable {d N n : ℕ}

def good (w : Rows d N n) : Prop :=
  (∀ r, Function.Injective (w r)) ∧
  ∀ i j : Fin n, i.val+1=j.val → ¬ ∀ r, w r i < w r j

def words (d N n : ℕ) : Finset (Rows d N n) := univ.filter good

@[simp] lemma mem_words {w : Rows d N n} : w ∈ words d N n ↔ good w := by simp [words]

def count (d n : ℕ) : ℕ := (words d n n).card

/- A row consists of its set of letters and a permutation of their ranks. -/
abbrev Choice (N n : ℕ) := ↥(powersetCard n (univ : Finset (Fin N)))

def up (s : Choice N n) : Fin n ↪o Fin N :=
  s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2

lemma used (s : Choice N n) : univ.image (up s) = s.val :=
  image_orderEmbOfFin_univ s.val _

def liftRows (s : Fin d → Choice N n) (w : Rows d n n) : Rows d N n :=
  fun r i => up (s r) (w r i)

lemma lifting (s : Fin d → Choice N n) (w : Rows d n n) :
    good (liftRows s w) ↔ good w := by
  constructor
  · intro h
    refine ⟨fun r i j e => h.1 r (congrArg (up (s r)) e),?_⟩
    exact fun i j h' hr => h.2 i j h' (fun r => (up (s r)).strictMono (hr r))
  · intro h
    refine ⟨fun r => (up (s r)).injective.comp (h.1 r),?_⟩
    exact fun i j h' hr => h.2 i j h' (fun r => (up (s r)).lt_iff_lt.mp (hr r))

lemma recover (s : Fin d → Choice N n) (w : Rows d n n) (h : good w) (r : Fin d) :
    univ.image (liftRows s w r) = (s r).val := by
  have e := image_univ_of_surjective (Finite.surjective_of_injective (h.1 r))
  change univ.image ((up (s r)) ∘ (w r)) = _
  rw [← image_image,e,used]

lemma represent (v : Rows d N n) (h : good v) :
    ∃ s : Fin d → Choice N n, ∃ w : Rows d n n, good w ∧ liftRows s w = v := by
  let s : Fin d → Choice N n := fun r =>
    ⟨univ.image (v r),mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_image_of_injective _ (h.1 r),card_univ,Fintype.card_fin]⟩⟩
  have hx (r : Fin d) (i : Fin n) : ∃ k, up (s r) k = v r i := by
    have e : v r i ∈ (s r).val := mem_image_of_mem _ (mem_univ i)
    rw [← used] at e
    obtain ⟨k,_,he⟩ := mem_image.mp e
    exact ⟨k,he⟩
  let w : Rows d n n := fun r i => Classical.choose (hx r i)
  have e : liftRows s w = v := funext fun r => funext fun i => Classical.choose_spec (hx r i)
  exact ⟨s,w,(lifting s w).mp (e.symm ▸ h),e⟩

theorem standardize (d N n : ℕ) :
    (words d N n).card = N.choose n ^ d * count d n := by
  have c : Fintype.card (Choice N n) = N.choose n := by
    rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  have e : (univ ×ˢ words d n n : Finset ((Fin d → Choice N n) × Rows d n n)).card =
      (words d N n).card := by
    apply card_bij (fun p _ => liftRows p.1 p.2)
    · intro p hp
      exact mem_words.mpr ((lifting _ _).mpr (mem_words.mp (mem_product.mp hp).2))
    · rintro ⟨s,w⟩ hw ⟨t,v⟩ hv he
      have h1 := mem_words.mp (mem_product.mp hw).2
      have h2 := mem_words.mp (mem_product.mp hv).2
      change liftRows s w = liftRows t v at he
      have eq : s = t := by
        ext1 r
        apply Subtype.ext
        rw [← recover s w h1,← recover t v h2,he]
      subst t
      exact Prod.ext rfl (funext fun r => funext fun i =>
        (up (s r)).injective (congrFun (congrFun he r) i))
    · intro v hv
      obtain ⟨s,w,hg,he⟩ := represent v (mem_words.mp hv)
      exact ⟨(s,w),mem_product.mpr ⟨mem_univ _,mem_words.mpr hg⟩,he⟩
  rw [← e,card_product,card_univ,Fintype.card_fun,c,Fintype.card_fin,count]

/-- A locked prefix starts above every unused letter in every row. -/
def unused (w : Rows d N n) (r : Fin d) (x : Fin N) :=
  ∀ i, w r i ≠ x

def locked (w : Rows d N n) :=
  ∃ i : Fin n, i.val = 0 ∧ ∀ r x, unused w r x → x < w r i

def top (w : Rows d N n) (g : Fin d → Fin N) :=
  ∀ r, unused w r (g r) ∧ ∀ x, unused w r x → x ≤ g r

lemma exists_top (w : Rows d N n) (hw : good w) (hn : n < N) :
    ∃ g, top w g := by
  let avail (r : Fin d) := univ.filter (unused w r)
  have he (r : Fin d) : (avail r).Nonempty := by
    have h : (univ.image (w r)).card < (univ : Finset (Fin N)).card := by
      rw [card_image_of_injective _ (hw.1 r),card_univ,card_univ,
        Fintype.card_fin,Fintype.card_fin]
      exact hn
    obtain ⟨x,hx,hf⟩ := exists_mem_notMem_of_card_lt_card h
    exact ⟨x,mem_filter.mpr ⟨hx,fun i e => hf (mem_image.mpr ⟨i,mem_univ _,e⟩)⟩⟩
  refine ⟨fun r => (avail r).max' (he r),fun r => ⟨?_,?_⟩⟩
  · exact (mem_filter.mp (max'_mem _ _)).2
  · exact fun x hx => le_max' _ _ (mem_filter.mpr ⟨mem_univ _,hx⟩)

lemma top_unique {w : Rows d N n} {g h : Fin d → Fin N} (hg : top w g) (hh : top w h) :
    g = h := funext fun r => le_antisymm ((hh r).2 _ (hg r).1) ((hg r).2 _ (hh r).1)

def add (g : Fin d → Fin N) (w : Rows d N n) : Rows d N (n+1) :=
  fun r => Fin.cons (α:=fun _ => Fin N) (g r) (w r)
def drop (v : Rows d N (n+1)) : Rows d N n := fun r i => v r i.succ
def first (v : Rows d N (n+1)) : Fin d → Fin N := fun r => v r 0

@[simp] lemma add_zero (g : Fin d → Fin N) (w : Rows d N n) (r : Fin d) :
    add g w r 0 = g r := Fin.cons_zero _ _
@[simp] lemma add_succ (g : Fin d → Fin N) (w : Rows d N n) (r : Fin d) (i : Fin n) :
    add g w r i.succ = w r i := Fin.cons_succ _ _ _
@[simp] lemma drop_add (g : Fin d → Fin N) (w : Rows d N n) : drop (add g w) = w :=
  funext fun r => funext fun i => add_succ g w r i

lemma restore (v : Rows d N (n+1)) : add (first v) (drop v) = v := by
  funext r i
  cases i using Fin.cases <;> simp [first,drop]

theorem remove_locked {v : Rows d N (n+1)} (hv : good v) (hl : locked v) :
    good (drop v) ∧ ¬locked (drop v) ∧ top (drop v) (first v) := by
  obtain ⟨i,hi,hm⟩ := hl
  have eq : i = 0 := Fin.ext hi
  subst i
  have hf (r : Fin d) : unused (drop v) r (first v r) := by
    intro j e
    exact Fin.succ_ne_zero j (hv.1 r e)
  refine ⟨⟨fun r _ _ e => Fin.succ_injective _ (hv.1 r e),?_⟩,?_,fun r => ⟨hf r,?_⟩⟩
  · intro i j he h
    exact hv.2 i.succ j.succ (by simp; omega) h
  · rintro ⟨j,hj,h⟩
    exact hv.2 0 j.succ (by simp [hj]) (fun r => h r _ (hf r))
  · intro x hx
    by_cases e : x = v r 0
    · exact e.le
    apply le_of_lt
    apply hm r
    intro k
    cases k using Fin.cases with
    | zero => exact Ne.symm e
    | succ k => exact hx k

theorem add_max {g : Fin d → Fin N} {w : Rows d N n}
    (hw : good w) (hl : ¬locked w) (ht : top w g) :
    good (add g w) ∧ locked (add g w) := by
  refine ⟨⟨?_,?_⟩,⟨0,rfl,?_⟩⟩
  · intro r i j he
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [add_zero,add_succ] at he
        exact ((ht r).1 j he.symm).elim
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [add_zero,add_succ] at he
        exact ((ht r).1 i he).elim
      | succ j =>
        rw [add_succ,add_succ] at he
        exact congrArg Fin.succ (hw.1 r he)
  · intro i j he h
    cases j using Fin.cases with
    | zero => simp at he
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        apply hl
        refine ⟨j,by simpa using he,fun r x hx => ?_⟩
        have e := h r
        rw [add_zero,add_succ] at e
        exact lt_of_le_of_lt ((ht r).2 x hx) e
      | succ i =>
        apply hw.2 i j (by simpa using he)
        intro r
        simpa using h r
  · intro r x hx
    rw [add_zero]
    have hu : unused w r x := fun i => by simpa using hx i.succ
    exact lt_of_le_of_ne ((ht r).2 x hu) (Ne.symm (by simpa using hx 0))

def closed (d N n : ℕ) := (words d N n).filter locked
def free (d N n : ℕ) := (words d N n).filter fun w => ¬locked w

/-- Dropping the first column pairs opposite signs. -/
theorem bijection (d N n : ℕ) (h : n < N) :
    (closed d N (n+1)).card = (free d N n).card := by
  apply card_bij (fun v _ => drop v)
  · intro v hv
    obtain ⟨hw,hl⟩ := mem_filter.mp hv
    obtain ⟨g,f,_⟩ := remove_locked (mem_words.mp hw) hl
    exact mem_filter.mpr ⟨mem_words.mpr g,f⟩
  · intro v hv w hw e
    obtain ⟨hv,hl⟩ := mem_filter.mp hv
    obtain ⟨hw,hm⟩ := mem_filter.mp hw
    have ha := (remove_locked (mem_words.mp hv) hl).2.2
    have hb := (remove_locked (mem_words.mp hw) hm).2.2
    change drop v = drop w at e
    rw [e] at ha
    have eq := top_unique ha hb
    calc
      v = add (first v) (drop v) := (restore v).symm
      _ = w := by rw [eq,e,restore]
  · intro w hw
    obtain ⟨hg,hl⟩ := mem_filter.mp hw
    obtain ⟨g,ht⟩ := exists_top w (mem_words.mp hg) h
    obtain ⟨hk,hm⟩ := add_max (mem_words.mp hg) hl ht
    exact ⟨add g w,mem_filter.mpr ⟨mem_words.mpr hk,hm⟩,drop_add _ _⟩

lemma locked_zero (d N : ℕ) : (closed d N 0).card = 0 := by
  simp [closed,locked]

lemma free_full (d N : ℕ) (hn : 0 < N) : (free d N N).card = 0 := by
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨hg,hf⟩ := mem_filter.mp hw
  apply hf
  refine ⟨⟨0,hn⟩,rfl,fun r x hx => ?_⟩
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective ((mem_words.mp hg).1 r) x
  exact (hx i hi).elim

lemma split_count (d N n : ℕ) : N.choose n ^ d * count d n =
    (closed d N n).card + (free d N n).card := by
  rw [← standardize,closed,free,card_filter_add_card_filter_not]

theorem alternating (d N n : ℕ) (hn : n ≤ N) :
    ∑ k ∈ range (n+1), (-1:ℤ)^(n-k) * (↑(N.choose k ^ d * count d k) : ℤ) =
      ((free d N n).card:ℤ) := by
  induction n with
  | zero => simp [split_count,locked_zero]
  | succ n ih =>
    specialize ih (by omega)
    rw [sum_range_succ]
    have e : ∑ k ∈ range (n+1), (-1:ℤ)^(n+1-k)*(↑(N.choose k ^ d * count d k):ℤ) =
        -∑ k ∈ range (n+1), (-1:ℤ)^(n-k)*(↑(N.choose k ^ d * count d k):ℤ) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro k hk
      rw [show n+1-k=n-k+1 by have := mem_range.mp hk;omega,pow_succ]
      ring
    rw [e,ih,Nat.sub_self,pow_zero,one_mul,split_count,bijection d N n hn,Nat.cast_add]
    ring

lemma empty_count (d : ℕ) : count d 0 = 1 := by
  have e : words d 0 0 = univ := by
    ext w
    simp only [mem_words,mem_univ,iff_true]
    exact ⟨fun _ i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  rw [count,e,card_univ,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,pow_zero,one_pow]

def inner (d n K : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ range K, C ((n+k).choose k ^ d : ℤ)*(-X)^k

def partialSum (d L K : ℕ) : PowerSeries ℤ :=
  ∑ n ∈ range L, C (count d n:ℤ)*X^n * inner d n K

lemma inner_coeff (d n k K : ℕ) (hk : k < K) :
    coeff k (inner d n K) = ((n+k).choose k:ℤ)^d * (-1:ℤ)^k := by
  have e (i : ℕ) : (-X:PowerSeries ℤ)^i = C ((-1:ℤ)^i)*X^i := by
    rw [show (-X:PowerSeries ℤ) = C (-1:ℤ)*X by simp,mul_pow,map_pow]
  simp only [inner,map_sum,coeff_C_mul,e,coeff_X_pow]
  rw [sum_eq_single_of_mem k (mem_range.mpr hk)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]

theorem diagonal (d N L K : ℕ) (hl : N < L) (hk : N < K) :
    coeff N (partialSum d L K) =
    ∑ n ∈ range (N+1), (-1:ℤ)^(N-n) * (↑(N.choose n ^ d * count d n) : ℤ) := by
  rw [partialSum,map_sum]
  have e (n : ℕ) : coeff N (C (count d n:ℤ)*X^n*inner d n K) =
      (count d n:ℤ)*(if n ≤ N then coeff (N-n) (inner d n K) else 0) := by
    rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  rw [← sum_subset (s₁:=range (N+1)) (range_mono hl) (by
    intro n _ hn
    rw [e,ite_eq_right (by simp at hn;omega),mul_zero])]
  apply sum_congr rfl
  intro n hn
  have he : n ≤ N := Nat.le_of_lt_succ (mem_range.mp hn)
  rw [e,ite_eq_left he,inner_coeff _ _ _ _ (by omega),Nat.add_sub_of_le he,
    Nat.choose_symm he,Nat.cast_mul,Nat.cast_pow]
  ring

theorem all_rows (d N L K : ℕ) (hl : N < L) (hk : N < K) :
    coeff N (partialSum d L K) = coeff N (1:PowerSeries ℤ) := by
  rw [diagonal _ _ _ _ hl hk,coeff_one]
  by_cases h : N = 0
  · subst N
    simp [empty_count]
  · rw [ite_eq_right h,alternating _ _ _ le_rfl,free_full _ _ (Nat.pos_of_ne_zero h),
      Nat.cast_zero]

theorem A000275 (N L K : ℕ) (hl : N < L) (hk : N < K) :
    coeff N (partialSum 2 L K) = coeff N (1:PowerSeries ℤ) := all_rows _ _ _ _ hl hk

#print axioms standardize
#print axioms bijection
#print axioms alternating
#print axioms diagonal
#print axioms all_rows
#print axioms A000275

end RisingPairs
end
