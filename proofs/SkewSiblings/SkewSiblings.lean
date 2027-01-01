/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Siblings in a postorder tree, A361198. The finite words are nested,
  with b identical branches at every fork. Grouping a level into families
  changes precisely one digit of the canonical skew expansion.
-/
module
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace SkewSiblings

variable {b k q n : ℕ}

/-- Length of a postorder word of height k, leaves at height one. -/
def w (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => b * w b k + 1

/-- The word of height k occupies positions s+1 through s+w(b,k).
The root comes after the b copies of the preceding word. -/
def Tree (b : ℕ) (L : ℕ → ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | k+1, s => L (s + w b (k+1)) = k+1 ∧
      ∀ r < b, Tree b L k (s + r * w b k)

def Word (b : ℕ) (L : ℕ → ℕ) := ∀ k, Tree b L k 0

/-- The carries in the base-b expansion of q. -/
def carries (b q : ℕ) : ℕ :=
  if _h : 1 < b ∧ 0 < q then
    q/b + carries b (q/b)
  else 0
termination_by q
decreasing_by exact Nat.div_lt_self _h.2 _h.1

private theorem carries_eq (hb : 1 < b) (q : ℕ) :
    carries b q = q/b + carries b (q/b) := by
  by_cases hq : 0 < q
  · rw [carries, dite_eq_left ⟨hb, hq⟩]
  · rw [show q = 0 by omega, Nat.zero_div, zero_add]

private theorem carries_mono (hb : 1 < b) : Monotone (carries b) := by
  intro i j hij
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    by_cases hj : 0 < j
    · rw [carries_eq hb i, carries_eq hb j]
      have h := Nat.div_le_div_right hij (c := b)
      exact Nat.add_le_add h (ih _ (Nat.div_lt_self hj hb) h)
    · rw [show i = j by omega]

def start (b k q : ℕ) := q * w b k + carries b q
def label (b k q : ℕ) := start b k q + w b k

private theorem start_zero (b k : ℕ) : start b k 0 = 0 := by
  simp [start, carries]

/-- Descent by one level amounts to appending one ordinary digit. -/
theorem branch (hb : 1 < b) (k q : ℕ) {r : ℕ} (hr : r < b) :
    start b k (b*q+r) = start b (k+1) q + r * w b k := by
  have hdiv : (b*q+r)/b = q := by
    rw [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hr, add_zero]
  unfold start
  rw [carries_eq hb (b*q+r), hdiv, w]
  ring

private theorem size_pos (b : ℕ) (hk : 0 < k) : 0 < w b k := by
  cases k with
  | zero => omega
  | succ t => rw [w]; omega

private theorem size_le (hb : 1 < b) (k : ℕ) : k ≤ w b k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [w]
    have := Nat.mul_le_mul_right (w b k) (show 1 ≤ b by omega)
    omega

theorem spaced (hb : 1 < b) (k : ℕ) {i j : ℕ} (h : i < j) :
    label b k i ≤ start b k j := by
  have hm := carries_mono hb h.le
  have hp := Nat.mul_le_mul_right (w b k) (show i+1 ≤ j by omega)
  rw [Nat.add_mul, one_mul] at hp
  unfold label start
  omega

theorem ordered (hb : 1 < b) (hk : 0 < k) : StrictMono (label b k) := by
  intro i j hij
  exact (spaced hb k hij).trans_lt (Nat.lt_add_of_pos_right (size_pos b hk))


private theorem contains (hb : 1 < b) (k q : ℕ) :
    start b (k+1) (q/b) ≤ start b k q ∧
    label b k q < label b (k+1) (q/b) := by
  have hr := Nat.mod_lt q (show 0 < b by omega)
  have h := branch hb k (q/b) hr
  rw [Nat.div_add_mod] at h
  have hm := Nat.mul_le_mul_right (w b k) (show q%b+1 ≤ b by omega)
  rw [Nat.add_mul, one_mul] at hm
  unfold label
  rw [h, w]
  omega

private theorem ancestor (hb : 1 < b) (k q : ℕ) {t : ℕ} (ht : k < t) :
    ∃ i, start b t i ≤ start b k q ∧ label b k q < label b t i := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : k = t
    · subst t
      exact ⟨q/b, contains hb k q⟩
    obtain ⟨i,h₁,h₂⟩ := ih (by omega)
    obtain ⟨h₃,h₄⟩ := contains hb t i
    exact ⟨i/b,h₃.trans h₁,h₂.trans h₄⟩

private theorem separate (hb : 1 < b) {k t : ℕ} (hk : 0 < k) (ht : k < t)
    (q j : ℕ) : label b k q ≠ label b t j := by
  obtain ⟨i,hl,hr⟩ := ancestor hb k q ht
  rcases le_or_gt i j with hi|hi
  · exact (hr.trans_le ((ordered hb (by omega : 0 < t)).monotone hi)).ne
  · have h := spaced hb t hi
    exact ((h.trans hl).trans_lt (Nat.lt_add_of_pos_right (size_pos b hk))).ne'

/-- The subtree intervals of two rows cannot end at the same position. -/
theorem unique (hb : 1 < b) {k t q j : ℕ} (hk : 0 < k) (ht : 0 < t)
    (h : label b k q = label b t j) : k = t ∧ q = j := by
  have he : k = t := by
    rcases lt_trichotomy k t with hl|he|hr
    · exact (separate hb hk hl q j h).elim
    · exact he
    · exact (separate hb ht hr j q h.symm).elim
  subst t
  exact ⟨rfl, (ordered hb hk).injective h⟩

private theorem locate (hb : 1 < b) (k q n : ℕ)
    (hl : start b k q < n) (hr : n ≤ label b k q) :
    ∃ t j, 0 < t ∧ n = label b t j := by
  induction k generalizing q with
  | zero =>
    simp [label,w] at hr
    omega
  | succ k ih =>
    rcases hr.eq_or_lt with he|h
    · exact ⟨k+1,q,by omega,he⟩
    let s := start b (k+1) q
    let x := n - s - 1
    have hx : x < b * w b k := by
      unfold label at h
      rw [w] at h
      unfold x s
      omega
    have hp : 0 < w b k := by
      by_contra! hz
      rw [show w b k = 0 by omega, mul_zero] at hx
      omega
    let r := x / w b k
    have hbr : r < b := (Nat.div_lt_iff_lt_mul hp).mpr hx
    have hlo : r*w b k ≤ x := Nat.div_mul_le_self _ _
    have hhi : x < (r+1)*w b k := (Nat.div_lt_iff_lt_mul hp).mp (by unfold r; omega)
    rw [Nat.add_mul, one_mul] at hhi
    apply ih (b*q+r)
    · rw [branch hb k q hbr]
      unfold x s at hlo
      omega
    · unfold label
      rw [branch hb k q hbr]
      unfold x s at hhi
      omega

theorem covers (hb : 1 < b) (hn : 0 < n) :
    ∃ t j, 0 < t ∧ n = label b t j :=
  locate hb n 0 n (by rwa [start_zero]) (by simpa [label,start_zero] using size_le hb n)

theorem realization (hb : 1 < b) : ∃ L, Word b L := by
  let L (n : ℕ) := if h : 0 < n then (covers hb h).choose else 0
  have he (k q : ℕ) (hk : 0 < k) : L (label b k q) = k := by
    have hp : 0 < label b k q := Nat.add_pos_right _ (size_pos b hk)
    unfold L
    rw [dite_eq_left hp]
    obtain ⟨j,hj,he⟩ := (covers hb hp).choose_spec
    exact (unique hb hk hj he).1.symm
  have tree (k q : ℕ) : Tree b L k (start b k q) := by
    induction k generalizing q with
    | zero => exact True.intro
    | succ k ih =>
      rw [Tree]
      refine ⟨he _ _ (by omega), ?_⟩
      intro r hr
      rw [← branch hb k q hr]
      exact ih _
  exact ⟨L,fun k => by simpa only [start_zero] using tree k 0⟩

theorem row (hb : 1 < b) {L : ℕ → ℕ} (hw : Word b L) (hk : 0 < k) (q : ℕ) :
    L (label b k q) = k := by
  have tree (t j : ℕ) : Tree b L t (start b t j) := by
    induction j using Nat.strong_induction_on generalizing t with
    | ind j ih =>
      by_cases hj : 0 < j
      · have h := ih (j/b) (Nat.div_lt_self hj hb) (t+1)
        rw [Tree] at h
        have ht := h.2 _ (Nat.mod_lt j (by omega))
        rwa [← branch hb t (j/b) (Nat.mod_lt j (by omega)), Nat.div_add_mod] at ht
      · rw [show j = 0 by omega, start_zero]
        exact hw t
  cases k with
  | zero => omega
  | succ k => exact (tree (k+1) q).1

open Finset

/-- The column is the number of strictly earlier positive labels on the row. -/
def column (L : ℕ → ℕ) (k n : ℕ) :=
  ((Ico 1 n).filter fun m => L m = k).card

def AtNode (L : ℕ → ℕ) (k q n : ℕ) :=
  0 < k ∧ 0 < n ∧ L n = k ∧ column L k n = q

private theorem label_pos (b q : ℕ) (hk : 0 < k) : 0 < label b k q :=
  Nat.add_pos_right _ (size_pos b hk)

theorem count (hb : 1 < b) {L : ℕ → ℕ} (hw : Word b L)
    (hk : 0 < k) (q : ℕ) : column L k (label b k q) = q := by
  have h : ((Ico 1 (label b k q)).filter fun m => L m = k) =
      (range q).image (label b k) := by
    ext m
    simp only [mem_filter,mem_Ico,mem_image,mem_range]
    constructor
    · rintro ⟨⟨hm,hlt⟩,he⟩
      obtain ⟨t,j,ht,rfl⟩ := covers hb (show 0 < m from hm)
      rw [row hb hw ht j] at he
      subst t
      exact ⟨j,(ordered hb hk).lt_iff_lt.mp hlt,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨label_pos b j hk,ordered hb hk hj⟩,row hb hw hk j⟩
  unfold column
  rw [h,card_image_of_injective _ (ordered hb hk).injective,card_range]

theorem node_iff (hb : 1 < b) {L : ℕ → ℕ} (hw : Word b L) :
    AtNode L k q n ↔ 0 < k ∧ n = label b k q := by
  constructor
  · rintro ⟨hk,hn,he,hq⟩
    obtain ⟨t,j,ht,rfl⟩ := covers hb hn
    rw [row hb hw ht j] at he
    subst t
    rw [count hb hw hk j] at hq
    exact ⟨hk,by rw [hq]⟩
  · rintro ⟨hk,rfl⟩
    exact ⟨hk,label_pos b q hk,row hb hw hk q,count hb hw hk q⟩

/-- The same ordinary digits encode q in base b and an offset s with
weights w(k), w(k+1), ... . Leading zeros do not affect either value. -/
inductive Digits (b : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil (k : ℕ) : Digits b k 0 0
  | cons {k r q s : ℕ} : r < b → Digits b (k+1) q s →
      Digits b k (b*q+r) (s + r*w b k)

theorem digits_iff (hb : 1 < b) {s : ℕ} :
    Digits b k q s ↔ s = start b k q := by
  constructor
  · intro h
    induction h with
    | nil k => exact (start_zero b k).symm
    | cons hr _ ih => rw [branch hb _ _ hr, ih]
  · rintro rfl
    induction q using Nat.strong_induction_on generalizing k with
    | ind q ih =>
      by_cases hq : 0 < q
      · have hr := Nat.mod_lt q (show 0 < b by omega)
        have h := Digits.cons hr (ih (q/b) (Nat.div_lt_self hq hb) (k := k+1))
        rwa [← branch hb k (q/b) hr, Nat.div_add_mod] at h
      · rw [show q = 0 by omega, start_zero]
        exact Digits.nil _

/-- Lowest nonzero digit d at position k. All higher digits (packed in q)
are ordinary digits between zero and b-1. -/
def Skew (b n k d q : ℕ) :=
  0 < k ∧ 0 < d ∧ d ≤ b ∧ ∃ s, Digits b (k+1) q s ∧ n = s + d*w b k

theorem skew_iff (hb : 1 < b) {d : ℕ} :
    Skew b n k d q ↔ 0 < k ∧ 0 < d ∧ d ≤ b ∧ n = label b k (b*q+(d-1)) := by
  unfold Skew
  constructor
  · rintro ⟨hk,hd,hle,s,hs,rfl⟩
    refine ⟨hk,hd,hle,?_⟩
    rw [(digits_iff hb).mp hs]
    unfold label
    rw [branch hb k q (show d-1 < b by omega), add_assoc, ← Nat.succ_mul,
      show (d-1).succ = d by omega]
  · rintro ⟨hk,hd,hle,rfl⟩
    refine ⟨hk,hd,hle,_,(digits_iff hb).mpr rfl,?_⟩
    unfold label
    rw [branch hb k q (show d-1 < b by omega), add_assoc, ← Nat.succ_mul,
      show (d-1).succ = d by omega]

/-- Unranking a whole family of b siblings. -/
theorem family (hb : 1 < b) {L : ℕ → ℕ} (hw : Word b L) {r : ℕ} (hr : r < b) :
    AtNode L k (b*q+r) n ↔ Skew b n k (r+1) q := by
  rw [node_iff hb hw,skew_iff hb,Nat.add_sub_cancel]
  exact ⟨fun ⟨hk,he⟩ => ⟨hk,by omega,hr,he⟩,fun ⟨hk,_,_,he⟩ => ⟨hk,he⟩⟩

theorem canonical (hb : 1 < b) (hn : 0 < n) :
    ∃ k d q, Skew b n k d q ∧
      ∀ i e j, Skew b n i e j → i = k ∧ e = d ∧ j = q := by
  obtain ⟨k,u,hk,rfl⟩ := covers hb hn
  have hr := Nat.mod_lt u (show 0 < b by omega)
  refine ⟨k,u%b+1,u/b,(skew_iff hb).mpr ⟨hk,by omega,hr,?_⟩,?_⟩
  · rw [Nat.add_sub_cancel,Nat.div_add_mod]
  intro i e j he
  obtain ⟨hi,hpos,hle,heq⟩ := (skew_iff hb).mp he
  obtain ⟨h₁,h₂⟩ := unique hb hi hk heq.symm
  rw [← h₂,Nat.mul_add_mod,Nat.mod_eq_of_lt (show e-1 < b by omega),
    Nat.mul_add_div (show b > 0 by omega),Nat.div_eq_of_lt (show e-1 < b by omega)]
  omega

/-- Binary siblings occupy different columns of the same pair on a row. -/
def Sibling (L : ℕ → ℕ) (n m : ℕ) :=
  ∃ t i j, AtNode L t i n ∧ AtNode L t j m ∧ i/2 = j/2 ∧ i ≠ j

theorem binary_size (k : ℕ) : w 2 k = 2^k-1 := by
  suffices h : w 2 k + 1 = 2^k by omega
  induction k with
  | zero => simp [w]
  | succ k ih => rw [w,pow_succ,← ih]; omega

/-- Rémy Sigrist's digit rule, with both directions and no choice of expansion. -/
theorem sigrist {L : ℕ → ℕ} (hw : Word 2 L) {m d : ℕ}
    (hn : Skew 2 n k d q) : Sibling L n m ↔ Skew 2 m k (3-d) q := by
  obtain ⟨hk,hd,hle,he⟩ := (skew_iff Nat.one_lt_two).mp hn
  rw [skew_iff Nat.one_lt_two]
  constructor
  · rintro ⟨t,i,j,hi,hj,hij,hne⟩
    obtain ⟨ht,ei⟩ := (node_iff Nat.one_lt_two hw).mp hi
    obtain ⟨rfl,rfl⟩ := unique Nat.one_lt_two ht hk (ei.symm.trans he)
    obtain ⟨_,ej⟩ := (node_iff Nat.one_lt_two hw).mp hj
    exact ⟨by omega,by omega,by omega,by rw [← show j = 2*q+(3-d-1) by omega]; exact ej⟩
  · rintro ⟨_,_,_,hm⟩
    exact ⟨k,_,_,(node_iff Nat.one_lt_two hw).mpr ⟨hk,he⟩,
      (node_iff Nat.one_lt_two hw).mpr ⟨hk,hm⟩,by omega,by omega⟩

theorem total {L : ℕ → ℕ} (hw : Word 2 L) (hn : 0 < n) :
    ∃! m, Sibling L n m := by
  obtain ⟨k,d,q,h,_⟩ := canonical Nat.one_lt_two hn
  obtain ⟨hk,hd,hle,_⟩ := (skew_iff Nat.one_lt_two).mp h
  simp only [sigrist hw h,skew_iff Nat.one_lt_two]
  exact ⟨_,⟨hk,by omega,by omega,rfl⟩,fun _ hm => hm.2.2.2⟩

theorem gap {L : ℕ → ℕ} (hw : Word 2 L) {m d : ℕ}
    (hn : Skew 2 n k d q) (hs : Sibling L n m) :
    (m < n ↔ d = 2) ∧ (m-n)+(n-m) = 2^k-1 := by
  obtain ⟨hk,hd,hle,s,hs₀,he⟩ := hn
  obtain ⟨_,_,_,t,ht,hm⟩ := (sigrist hw ⟨hk,hd,hle,s,hs₀,he⟩).mp hs
  rw [(digits_iff Nat.one_lt_two).mp hs₀] at he
  rw [(digits_iff Nat.one_lt_two).mp ht] at hm
  have hp := size_pos 2 hk
  rw [← binary_size]
  rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl <;> norm_num at he hm ⊢ <;> omega

/-- A binary parent is visited immediately after its right child. -/
theorem parent (k q : ℕ) : label 2 (k+1) q = label 2 k (2*q+1)+1 := by
  unfold label
  rw [branch Nat.one_lt_two k q Nat.one_lt_two,w]
  ring

theorem after {L : ℕ → ℕ} (hw : Word 2 L) {d : ℕ} (hn : Skew 2 n k d q) :
    1 < L (n+1) ↔ d = 2 := by
  obtain ⟨hk,hd,hle,he⟩ := (skew_iff Nat.one_lt_two).mp hn
  constructor
  · intro h
    obtain ⟨t,j,ht,hj⟩ := covers Nat.one_lt_two (show 0 < n+1 by omega)
    rw [hj,row Nat.one_lt_two hw ht] at h
    cases t with
    | zero => omega
    | succ i =>
      rw [parent] at hj
      have huy := unique Nat.one_lt_two hk (by omega : 0 < i)
        (he.symm.trans (Nat.succ.inj hj))
      omega
  · intro h
    rw [he,h,show 2-1=1 by omega,← parent,row Nat.one_lt_two hw (by omega)]
    omega

/-- A308187, with its entry's offset of one. -/
def expansion : ℕ → List ℕ
  | 0 => [0]
  | r+1 => (expansion r).flatMap fun z => if z = 0 then [0,0,1] else [1]

def Reads (A : ℕ → ℕ) (s : ℕ) (v : List ℕ) :=
  ∀ (i : ℕ) (hi : i < v.length), A (s+i+1) = v[i]

def FixedWord (A : ℕ → ℕ) := ∀ r, Reads A 0 (expansion r)

private theorem expand (r : ℕ) :
    expansion (r+1) = expansion r ++ expansion r ++ [1] := by
  induction r with
  | zero => rfl
  | succ r ih =>
    conv_lhs => rw [expansion,ih,List.flatMap_append,List.flatMap_append]
    rfl

private theorem length_expand (r : ℕ) : (expansion r).length = w 2 (r+1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [expand,List.length_append,List.length_append,ih,show w 2 (r+1+1) = 2*w 2 (r+1)+1 by rfl]
    simp only [List.length_cons,List.length_nil]
    omega

private theorem merge {A : ℕ → ℕ} {s : ℕ} {u v : List ℕ}
    (hu : Reads A s u) (hv : Reads A (s+u.length) v) : Reads A s (u++v) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i < u.length
  · rw [List.getElem_append_left h]
    exact hu i h
  · rw [List.getElem_append_right (by omega : u.length ≤ i)]
    have ha := hv (i-u.length) (by omega)
    rwa [show s+u.length+(i-u.length)+1 = s+i+1 by omega] at ha

def marker (L : ℕ → ℕ) (n : ℕ) := if 1 < L n then 1 else 0

private theorem coloring {L : ℕ → ℕ} {s r : ℕ} (h : Tree 2 L (r+1) s) :
    Reads (marker L) s (expansion r) := by
  induction r generalizing s with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    have hl := h.1
    simp [w] at hl
    simp [marker,hl,expansion]
  | succ r ih =>
    rw [expand]
    apply merge
    · apply merge
      · have h₀ := h.2 0 (by omega)
        rw [zero_mul,add_zero] at h₀
        exact ih h₀
      · have h₁ := h.2 1 (by omega)
        rw [one_mul] at h₁
        rw [length_expand]
        exact ih h₁
    · intro i hi
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      have hl := h.1
      simp only [List.length_append,length_expand,add_zero,marker]
      rw [show s + (w 2 (r+1)+w 2 (r+1))+1 = s+w 2 (r+1+1) by
        rw [show w 2 (r+1+1) = 2*w 2 (r+1)+1 by rfl]; omega,hl]
      simp

theorem fixed {L : ℕ → ℕ} (hw : Word 2 L) : FixedWord (marker L) :=
  fun r => coloring (hw (r+1))

theorem direction {L A : ℕ → ℕ} (hw : Word 2 L) (ha : FixedWord A)
    {m : ℕ} (hs : Sibling L n m) : m < n ↔ A (n+1) = 1 := by
  have hp : 0 < n := by
    obtain ⟨_,_,_,hn,_,_,_⟩ := hs
    exact hn.2.1
  obtain ⟨k,d,q,h,_⟩ := canonical Nat.one_lt_two hp
  have hl : n < (expansion n).length := by
    rw [length_expand]
    exact size_le Nat.one_lt_two (n+1)
  have he := (ha n n hl).trans (fixed hw n n hl).symm
  rw [zero_add] at he
  rw [he, (gap hw h hs).1, ← after hw h]
  simp [marker]

#print axioms realization
#print axioms family
#print axioms canonical
#print axioms binary_size
#print axioms sigrist
#print axioms total
#print axioms gap
#print axioms fixed
#print axioms direction

end SkewSiblings
end
