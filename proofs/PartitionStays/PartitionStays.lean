/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A308151 and A008483. Equal entries in a partition and its
  reversal lead to a stable diagonal, with one extra term at the boundary.
-/
module
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.List.Pairwise
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace PartitionStays
open List

abbrev Row := List ℕ

def tidy (m : ℕ) (l : Row) : Prop := l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, m ≤ x
def parts (m n : ℕ) := {l : Row | tidy m l ∧ l.sum = n}
def matchesAt (l : Row) := (Finset.range l.length).filter fun i => l[i]? = l.reverse[i]?
def stay (l : Row) := (matchesAt l).card
def diagonal (n d : ℕ) := {l ∈ parts 1 n | stay l = n-d}

theorem finite_parts {m : ℕ} (hm : 0 < m) (n : ℕ) : (parts m n).Finite := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hf : (⋃ x ∈ Set.Icc m n, (x::·) '' parts m (n-x)).Finite :=
      (Set.finite_Icc m n).biUnion fun x hx =>
        (ih (n-x) (by have ha := hx.1; have hb := hx.2; omega)).image _
    apply ((Set.finite_singleton ([] : Row)).union hf).subset
    intro l hl
    obtain ⟨⟨hs,hp⟩,he⟩ := hl
    cases l with
    | nil => exact .inl rfl
    | cons x t =>
      rw [sum_cons] at he
      rw [pairwise_cons] at hs
      refine .inr (Set.mem_iUnion₂.mpr ⟨x,⟨hp x (by simp),by omega⟩,t,?_,rfl⟩)
      exact ⟨⟨hs.2,fun y hy => hp y (mem_cons_of_mem _ hy)⟩,by omega⟩

theorem constant {x : ℕ} {l : Row} (h : ∀ y ∈ l, y = x) :
    l = replicate l.length x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [length_cons,replicate_succ]
    exact congrArg₂ List.cons (h _ (by simp)) (ih fun z hz => h _ (mem_cons_of_mem _ hz))

theorem split_ones {l : Row} (h : tidy 1 l) :
    ∃ p r, tidy 2 p ∧ l = p ++ replicate r 1 := by
  induction l with
  | nil => exact ⟨[],0,by simp [tidy]⟩
  | cons x l ih =>
    obtain ⟨hs,hp⟩ := h
    obtain ⟨ht,hu⟩ := pairwise_cons.mp hs
    have hx := hp x (by simp)
    by_cases hx' : x = 1
    · have hc : ∀ y ∈ x::l, y = 1 := by
        intro y hy
        have := hp y hy
        rcases mem_cons.mp hy with rfl|hy
        · omega
        · have := ht _ hy
          omega
      exact ⟨[],(x::l).length,by simp [tidy],constant hc⟩
    · obtain ⟨p,r,⟨ha,hb⟩,rfl⟩ := ih ⟨hu,fun y hy => hp _ (mem_cons_of_mem _ hy)⟩
      refine ⟨x::p,r,⟨pairwise_cons.mpr ⟨fun y hy => ht _ (mem_append_left _ hy),ha⟩,?_⟩,rfl⟩
      intro y hy
      rcases mem_cons.mp hy with rfl|hy
      · omega
      · exact hb y hy

theorem mass {p : Row} (hp : ∀ x ∈ p, 2 ≤ x) :
    2*p.length ≤ p.sum ∧ (2*p.length = p.sum → p = replicate p.length 2) := by
  induction p with
  | nil => simp
  | cons x p ih =>
    have hx := hp _ (mem_cons_self ..)
    obtain ⟨hl,he⟩ := ih fun y hy => hp _ (mem_cons_of_mem _ hy)
    rw [length_cons,sum_cons]
    refine ⟨by omega,fun h => ?_⟩
    rw [replicate_succ]
    exact congrArg₂ List.cons (by omega) (he (by omega))

/-- At a matching position, either both entries are ones or neither is.
The block of ones is at opposite ends of the two lists. -/
theorem region {p : Row} (hp : tidy 2 p) (r i : ℕ) (hi : i < p.length + r) :
    ((p ++ replicate r 1)[i]? = some 1 ↔ p.length ≤ i) ∧
    ((p ++ replicate r 1).reverse[i]? = some 1 ↔ i < r) := by
  rw [reverse_append,reverse_replicate]
  constructor
  · by_cases h : i < p.length
    · rw [getElem?_append_left h]
      simp only [not_le.mpr h,iff_false]
      intro he
      have := hp.2 1 (mem_of_getElem? he)
      omega
    · rw [getElem?_append_right (by omega)]
      simp [show i-p.length < r by omega,le_of_not_gt h]
  · by_cases h : i < r
    · rw [getElem?_append_left (by simp only [length_replicate]; omega)]
      simp [h]
    · rw [getElem?_append_right (by simp only [length_replicate]; omega)]
      simp only [h,iff_false]
      intro he
      have := hp.2 1 (mem_reverse.mp (mem_of_getElem? he))
      omega

theorem many_ones {p : Row} (hp : tidy 2 p) {r : ℕ} (hr : p.length ≤ r) :
    stay (p ++ replicate r 1) = r-p.length := by
  have he : matchesAt (p ++ replicate r 1) = Finset.Ico p.length r := by
    ext i
    simp only [matchesAt,Finset.mem_filter,Finset.mem_range,length_append,length_replicate,
      Finset.mem_Ico]
    constructor
    · rintro ⟨hi,h⟩
      have ⟨h1,h2⟩ := region hp r i hi
      rw [h] at h1
      have := h1.symm.trans h2
      omega
    · rintro ⟨h1,h2⟩
      have hi : i < p.length+r := by omega
      have ⟨hl,hu⟩ := region hp r i hi
      exact ⟨hi,(hl.mpr h1).trans (hu.mpr h2).symm⟩
  rw [stay,he,Nat.card_Ico]

theorem few_ones {p : Row} (hp : tidy 2 p) {r : ℕ} (hr : r < p.length) :
    stay (p ++ replicate r 1) ≤ p.length-r := by
  have he : matchesAt (p ++ replicate r 1) ⊆ Finset.Ico r p.length := by
    intro i hi
    simp only [matchesAt,Finset.mem_filter,Finset.mem_range,length_append,length_replicate] at hi
    have ⟨h1,h2⟩ := region hp r i hi.1
    rw [hi.2] at h1
    have := h1.symm.trans h2
    rw [Finset.mem_Ico]
    omega
  simpa only [stay,Nat.card_Ico] using Finset.card_le_card he

/-- Keep the parts larger than one. Each such part costs its value plus
one unit of distance from the right edge of the row. -/
def cores (d : ℕ) := {p : Row | tidy 2 p ∧ p.sum+p.length = d}
def raise (p : Row) := p.map (· + 1)
def pad (n d : ℕ) (p : Row) := p ++ replicate (n-d+p.length) 1

theorem raise_sum (p : Row) : (raise p).sum = p.sum + p.length := by
  induction p with
  | nil => rfl
  | cons x l ih =>
    change ((x+1)::raise l).sum = _
    rw [sum_cons,ih,length_cons,sum_cons]
    omega

theorem raise_inj : Function.Injective raise := by
  intro p q h
  have back (l : Row) : (raise l).map (· - 1) = l := by simp [raise,map_map,Function.comp_def]
  exact (back p).symm.trans ((congrArg (List.map (fun x : ℕ => x-1)) h).trans (back q))

theorem raise_image (d : ℕ) : raise '' cores d = parts 3 d := by
  ext l
  constructor
  · rintro ⟨p,⟨⟨hs,hp⟩,he⟩,rfl⟩
    refine ⟨⟨?_,?_⟩,(raise_sum p).trans he⟩
    · rw [raise,pairwise_map]
      exact hs.imp fun h => by omega
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      have := hp x hx
      omega
  · rintro ⟨⟨hs,hp⟩,he⟩
    let p := l.map (· - 1)
    have heq : raise p = l := by
      rw [raise,show p = l.map (· - 1) by rfl,map_map]
      exact map_congr_left (fun x hx => by
        have := hp x hx
        simp only [Function.comp_apply,id_eq]
        omega) |>.trans (List.map_id l)
    refine ⟨p,⟨⟨?_,?_⟩,by rw [← raise_sum,heq,he]⟩,heq⟩
    · rw [show p = l.map (· - 1) by rfl,pairwise_map]
      exact hs.imp fun h => by omega
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      have := hp x hx
      omega

theorem pad_inj (n d : ℕ) : Function.Injective (pad n d) := by
  intro p q h
  have hl := congrArg List.length h
  simp only [pad,length_append,length_replicate] at hl
  have hh : p.length = q.length := by omega
  unfold pad at h
  rw [hh] at h
  exact List.append_cancel_right h

theorem attach {p : Row} (hp : tidy 2 p) (r : ℕ) : tidy 1 (p ++ replicate r 1) := by
  constructor
  · refine pairwise_append.mpr ⟨hp.1,pairwise_replicate.mpr (.inr le_rfl),?_⟩
    intro x hx y hy
    have := hp.2 x hx
    rw [(mem_replicate.mp hy).2]
    omega
  · intro y hy
    rcases mem_append.mp hy with h|h
    · have := hp.2 y h
      omega
    · rw [(mem_replicate.mp h).2]

theorem pad_mem {n d : ℕ} (h : d ≤ n) {p : Row} (hp : p ∈ cores d) :
    pad n d p ∈ diagonal n d := by
  obtain ⟨ht,he⟩ := hp
  refine ⟨⟨attach ht _,?_⟩,?_⟩
  · simp [pad,sum_replicate]
    omega
  · rw [pad,many_ones ht (by omega)]
    omega

theorem extra (d : ℕ) : replicate d 2 ∈ diagonal (2*d) d := by
  refine ⟨⟨⟨pairwise_replicate.mpr (.inr le_rfl),?_⟩,?_⟩,?_⟩
  · intro x hx
    rw [(mem_replicate.mp hx).2]
    omega
  · simp [sum_replicate,mul_comm]
  · simp [stay,matchesAt]
    omega

theorem disjoint_extra {d : ℕ} (hd : 0 < d) :
    replicate d 2 ∉ pad (2*d) d '' cores d := by
  rintro ⟨p,_,he⟩
  have h : 1 ∈ pad (2*d) d p :=
    mem_append_right _ (mem_replicate.mpr ⟨by omega,rfl⟩)
  rw [he] at h
  have := (mem_replicate.mp h).2
  omega

theorem classify {n d : ℕ} (hn : 2*d ≤ n) {l : Row} (hl : l ∈ diagonal n d) :
    l ∈ pad n d '' cores d ∨ n = 2*d ∧ l = replicate d 2 := by
  obtain ⟨⟨ht,he⟩,hs⟩ := hl
  obtain ⟨p,r,hp,rfl⟩ := split_ones ht
  simp [sum_replicate] at he
  rcases le_or_gt p.length r with h|h
  · rw [many_ones hp h] at hs
    exact .inl ⟨p,⟨hp,by omega⟩,by rw [pad,show n-d+p.length = r by omega]⟩
  · have hb := few_ones hp h
    obtain ⟨hm,heq⟩ := mass hp.2
    have hlen : p.length = d := by omega
    have hp' := heq (by omega)
    rw [hlen] at hp'
    refine .inr ⟨by omega,?_⟩
    rw [show r = 0 by omega,replicate_zero,append_nil,hp']

theorem core_count (d : ℕ) : (cores d).ncard = (parts 3 d).ncard := by
  rw [← raise_image,Set.ncard_image_of_injective _ raise_inj]

theorem finite_cores (d : ℕ) : (cores d).Finite :=
  Set.Finite.of_finite_image (by rw [raise_image]; exact finite_parts (by omega) d) raise_inj.injOn

/-- A308151, with row n indexed by stay numbers 0 through n as in
the displayed rows. Offset d from the right means n-d matches. -/
theorem A308151 {n d : ℕ} (hn : 2*d < n) :
    (diagonal n d).ncard = (parts 3 d).ncard := by
  have he : diagonal n d = pad n d '' cores d := by
    ext l
    constructor
    · intro hl
      exact (classify hn.le hl).resolve_right fun h => hn.ne h.1.symm
    · rintro ⟨p,hp,rfl⟩
      exact pad_mem (by omega) hp
  rw [he,Set.ncard_image_of_injective _ (pad_inj _ _),core_count]

theorem boundary {d : ℕ} (hd : 0 < d) :
    (diagonal (2*d) d).ncard = (parts 3 d).ncard + 1 := by
  have he : diagonal (2*d) d = insert (replicate d 2) (pad (2*d) d '' cores d) := by
    ext l
    constructor
    · intro hl
      rcases classify le_rfl hl with h|⟨_,h⟩
      · exact Set.mem_insert_of_mem _ h
      · rw [h]; exact Set.mem_insert _ _
    · intro hl
      rcases Set.mem_insert_iff.mp hl with rfl|⟨p,hp,rfl⟩
      · exact extra d
      · exact pad_mem (by omega) hp
  rw [he,Set.ncard_insert_of_notMem (disjoint_extra hd) ((finite_cores d).image _),
    Set.ncard_image_of_injective _ (pad_inj _ _),core_count]

#print axioms finite_parts
#print axioms many_ones
#print axioms few_ones
#print axioms raise_image
#print axioms classify
#print axioms A308151
#print axioms boundary

end PartitionStays
end
