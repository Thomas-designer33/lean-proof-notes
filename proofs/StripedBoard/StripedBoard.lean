/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A348484, proposed by Yang Hong. We allow a rectangular board and
  distinct positive forbidden distances on its two axes. The same matching
  proves the upper bound and certifies the alternating stripe construction.
-/
module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace StripedBoard
open Finset
abbrev Cell := ℕ × ℕ

def board (n m : ℕ) := range n ×ˢ range m

/-- The first stripe has sign +1, the second -1, and so on. -/
def sign (k i : ℕ) : ℤ := if i%(2*k)<k then 1 else -1

/-- Excess of the first sign on an interval of length n. -/
def delta (k n : ℕ) := min (n%(2*k)) (2*k-n%(2*k))

lemma rem_step (k i : ℕ) (hk : 0 < k) :
    (i+1)%(2*k) = if i%(2*k)+1<2*k then i%(2*k)+1 else 0 := by
  have h := Nat.mod_lt i (by omega : 0 < 2*k)
  rw [← Nat.mod_add_mod]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i%(2*k)+1=2*k by omega,Nat.mod_self]

lemma block_sum (k n : ℕ) (hk : 0 < k) :
    ∑ i ∈ range n, sign k i = (delta k n:ℤ) := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
    rw [sum_range_succ,ih,sign,delta,delta,rem_step k n hk]
    have := Nat.mod_lt n (by omega : 0 < 2*k)
    split_ifs <;> omega

lemma rem_jump (k i : ℕ) (hk : 0 < k) :
    (i+k)%(2*k) = if i%(2*k)<k then i%(2*k)+k else i%(2*k)-k := by
  have h := Nat.mod_lt i (by omega : 0 < 2*k)
  rw [← Nat.mod_add_mod]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

lemma jumps (k i : ℕ) (hk : 0 < k) : sign k (i+k) = -sign k i := by
  rw [sign,sign,rem_jump k i hk]
  have := Nat.mod_lt i (by omega : 0 < 2*k)
  split_ifs <;> omega

lemma side (k i : ℕ) : sign k i = 1 ∨ sign k i = -1 := by
  unfold sign
  split <;> simp

def gap (k i j : ℕ) := i+k=j ∨ j+k=i

lemma toggle {k i j : ℕ} (hk : 0 < k) (h : gap k i j) :
    sign k j = -sign k i := by
  rcases h with rfl | rfl
  · exact jumps k i hk
  · rw [jumps k j hk,neg_neg]

/-- Pair the first stripe with the second, the third with the fourth, etc.
The unpaired positions all have positive sign. -/
def mate (k n i : ℕ) :=
  if sign k i = 1 then if i+k < n then i+k else i else i-k

theorem axis {k n i : ℕ} (hk : 0 < k) (hi : i < n) :
    mate k n i < n ∧ mate k n (mate k n i) = i ∧
    ((mate k n i = i ∧ sign k i = 1) ∨ (mate k n i ≠ i ∧ gap k i (mate k n i))) := by
  by_cases h : sign k i = 1
  · by_cases hn : i+k < n
    · have e : mate k n i = i+k := by simp [mate,h,hn]
      have q : sign k (i+k) = -1 := by rw [jumps _ _ hk,h]
      rw [e]
      refine ⟨hn,?_,Or.inr ⟨by omega,Or.inl rfl⟩⟩
      simp [mate,q]
    · have e : mate k n i = i := by simp [mate,h,hn]
      rw [e]
      exact ⟨hi,e,Or.inl ⟨rfl,h⟩⟩
  · have low : k ≤ i := by
      by_contra! hlt
      exact h (by rw [sign,Nat.mod_eq_of_lt (by omega),ite_eq_left hlt])
    have e : mate k n i = i-k := by simp [mate,h]
    have q : sign k (i-k) = 1 := by
      have hd := jumps k (i-k) hk
      rw [Nat.sub_add_cancel low] at hd
      rcases side k (i-k) with h | h <;> omega
    rw [e]
    refine ⟨by omega,?_,Or.inr ⟨by omega,Or.inr (by omega)⟩⟩
    rw [mate,ite_eq_left q,Nat.sub_add_cancel low,ite_eq_left hi]

def attack (k l : ℕ) (p q : Cell) :=
  (gap k p.1 q.1 ∧ p.2=q.2) ∨ (p.1=q.1 ∧ gap l p.2 q.2)

def legal (k l : ℕ) (S : Finset Cell) :=
  ∀ p ∈ S, ∀ q ∈ S, ¬ attack k l p q

def color (k l : ℕ) (p : Cell) := sign k p.1 * sign l p.2
def stripes (k l n m : ℕ) := (board n m).filter (fun p => color k l p = 1)

lemma palette (k l : ℕ) (p : Cell) : color k l p = 1 ∨ color k l p = -1 := by
  unfold color
  rcases side k p.1 with e | e <;> rcases side l p.2 with f | f <;> simp [e,f]

lemma opposite {k l : ℕ} (hk : 0 < k) (hl : 0 < l) {p q : Cell}
    (h : attack k l p q) : color k l q = -color k l p := by
  unfold color
  rcases h with ⟨e,f⟩|⟨e,f⟩
  · rw [toggle hk e,← f,neg_mul]
  · rw [toggle hl f,← e,mul_neg]

theorem construction (k l n m : ℕ) (hk : 0 < k) (hl : 0 < l) :
    legal k l (stripes k l n m) := by
  intro p hp q hq e
  have h := opposite hk hl e
  rw [(mem_filter.mp hp).2,(mem_filter.mp hq).2] at h
  omega

/-- Use the first axis unless it is unpaired there. -/
def partner (k l n m : ℕ) (p : Cell) :=
  if mate k n p.1 = p.1 then (p.1,mate l m p.2) else (mate k n p.1,p.2)

theorem pairing {k l n m : ℕ} (hk : 0 < k) (hl : 0 < l) {p : Cell}
    (hp : p ∈ board n m) :
    let q := partner k l n m p
    q ∈ board n m ∧ partner k l n m q=p ∧ (color k l p=1 ∨ attack k l p q) := by
  obtain ⟨i,j⟩ := p
  simp only [board,mem_product,mem_range] at hp
  obtain ⟨hi,ei,ci⟩ := axis hk hp.1
  obtain ⟨hj,ej,cj⟩ := axis hl hp.2
  dsimp only
  rcases ci with ⟨fixi,si⟩ | ⟨ne,gi⟩
  · have e : partner k l n m (i,j) = (i,mate l m j) := by simp [partner,fixi]
    rw [e]
    refine ⟨mem_product.mpr ⟨mem_range.mpr hp.1,mem_range.mpr hj⟩,by simp [partner,fixi,ej],?_⟩
    rcases cj with ⟨_,sj⟩|⟨_,gj⟩
    · exact Or.inl (by simp [color,si,sj])
    · exact Or.inr (Or.inr ⟨rfl,gj⟩)
  · have e : partner k l n m (i,j) = (mate k n i,j) := by simp [partner,ne]
    rw [e]
    exact ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hp.2⟩,
      by simp [partner,ei,Ne.symm ne],Or.inr (Or.inl ⟨gi,rfl⟩)⟩

/-- Send each chosen negative cell to its positive partner and
leave chosen positive cells alone. Legality rules out a collision. -/
theorem upper {k l n m : ℕ} (hk : 0 < k) (hl : 0 < l)
    {S : Finset Cell} (hs : S ⊆ board n m) (h : legal k l S) :
    S.card ≤ (stripes k l n m).card := by
  let move (p : Cell) := if color k l p=1 then p else partner k l n m p
  have hit (p : Cell) (hp : p ∈ S) (hn : color k l p ≠ 1) :
      attack k l p (partner k l n m p) :=
    (pairing hk hl (hs hp)).2.2.resolve_left hn
  apply card_le_card_of_injOn move
  · intro p hp
    change p ∈ S at hp
    dsimp only [move]
    split
    next e => exact mem_filter.mpr ⟨hs hp,e⟩
    next e =>
      refine mem_filter.mpr ⟨(pairing hk hl (hs hp)).1,?_⟩
      rw [opposite hk hl (hit p hp e),(palette _ _ _).resolve_left e]
      simp
  · intro p hp q hq he
    change p ∈ S at hp
    change q ∈ S at hq
    by_cases ep : color k l p = 1
    · rw [show move p = p by simp [move,ep]] at he
      by_cases eq : color k l q = 1
      · simpa [move,eq] using he
      · rw [show move q = partner k l n m q by simp [move,eq]] at he
        exact (h _ hq _ (he ▸ hp) (hit q hq eq)).elim
    · rw [show move p = partner k l n m p by simp [move,ep]] at he
      by_cases eq : color k l q = 1
      · rw [show move q = q by simp [move,eq]] at he
        exact (h _ hp _ (he.symm ▸ hq) (hit p hp ep)).elim
      · rw [show move q = partner k l n m q by simp [move,eq]] at he
        exact (pairing hk hl (hs hp)).2.1.symm.trans
          ((congrArg (partner k l n m) he).trans (pairing hk hl (hs hq)).2.1)

theorem area (k l n m : ℕ) (hk : 0 < k) (hl : 0 < l) :
    2 * (stripes k l n m).card = n*m + delta k n * delta l m := by
  have count : ∑ p ∈ board n m, color k l p =
      (delta k n:ℤ) * delta l m := by
    rw [board,sum_product,← block_sum k n hk,← block_sum l m hl,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    rfl
  have s : 2 * ((stripes k l n m).card:ℤ) =
      (n:ℤ)*m + (delta k n:ℤ)*delta l m := by
    have e : (n:ℤ)*m = ∑ _ ∈ board n m, (1:ℤ) := by
      simp [board,card_product]
    rw [e,← count,← sum_add_distrib,stripes,← sum_boole,mul_sum]
    apply sum_congr rfl
    intro p _
    rcases palette k l p with h | h <;> simp [h]
  exact_mod_cast s

def optimal (k l n m a : ℕ) :=
  (∃ S ⊆ board n m, legal k l S ∧ S.card = a) ∧
  ∀ S ⊆ board n m, legal k l S → S.card ≤ a

theorem rectangle (k l n m : ℕ) (hk : 0 < k) (hl : 0 < l) :
    optimal k l n m ((n*m + delta k n * delta l m)/2) := by
  rw [← area k l n m hk hl,Nat.mul_div_cancel_left _ (by omega)]
  exact ⟨⟨_,filter_subset _ _,construction k l n m hk hl,rfl⟩,fun _ h hh => upper hk hl h hh⟩

/-- Simultaneously prove all three residue-class formulas. -/
theorem A348484 (n : ℕ) :
    (n%4=0 → optimal 2 2 n n (n^2/2)) ∧
    (n%4=1 ∨ n%4=3 → optimal 2 2 n n ((n^2+1)/2)) ∧
    (n%4=2 → optimal 2 2 n n (n^2/2+2)) := by
  have h := rectangle 2 2 n n (by omega) (by omega)
  rw [← pow_two] at h
  refine ⟨fun he => ?_,fun he => ?_,fun he => ?_⟩
  · have hd : delta 2 n = 0 := by unfold delta; omega
    simpa [hd] using h
  · have hd : delta 2 n = 1 := by unfold delta; omega
    simpa [hd] using h
  · have hd : delta 2 n = 2 := by unfold delta; omega
    rw [hd,show (n^2+2*2)/2=n^2/2+2 by omega] at h
    exact h

#print axioms axis
#print axioms pairing
#print axioms construction
#print axioms upper
#print axioms area
#print axioms rectangle
#print axioms A348484

end StripedBoard
