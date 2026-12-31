/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Entangled words for an arbitrary positive multiplicity.
  OEIS A211309, A211310, A211311. Peter Bala, September 5, 2012.
  See Jenca and Sarkoci, https://arxiv.org/abs/1112.5782v1, Example 8.
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace EntangledWords
open Finset
abbrev Word := List ℕ
abbrev Alphabet := Finset ℕ
variable {s : ℕ} {A B : Alphabet} {u v w : Word}

section Union
variable {α β : Type} [DecidableEq α]

def pieces (I : Finset α) (U : α → Set β) : Set β := {p | ∃ i ∈ I, p ∈ U i}

theorem sum_pieces (I : Finset α) (U : α → Set β)
    (fin : ∀ i ∈ I, (U i).Finite)
    (unique : ∀ i ∈ I, ∀ j ∈ I, ∀ p ∈ U i, p ∈ U j → i=j) :
    (pieces I U).Finite ∧ (pieces I U).ncard = ∑ i ∈ I, (U i).ncard := by
  induction I using Finset.induction_on with
  | empty =>
    have e : pieces ∅ U = ∅ := by ext; simp [pieces]
    simp [e]
  | @insert a I ha ih =>
    have e : pieces (insert a I) U = U a ∪ pieces I U := by
      ext p
      simp [pieces]
    obtain ⟨f,c⟩ := ih (fun i hi => fin i (mem_insert_of_mem hi))
      (fun i hi j hj => unique i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have d : Disjoint (U a) (pieces I U) := by
      apply Set.disjoint_left.mpr
      rintro p hp ⟨i,hi,h⟩
      have eq := unique a (mem_insert_self _ _) i (mem_insert_of_mem hi) p hp h
      exact ha (eq.symm ▸ hi)
    have g := fin a (mem_insert_self _ _)
    rw [e,Set.ncard_union_eq d g f,c,sum_insert ha]
    exact ⟨g.union f,rfl⟩
end Union

/-- An arbitrary multiplicity vector, on a finite alphabet. -/
def bag (A : Alphabet) (b : ℕ → ℕ) : Set Word :=
  {w | (∀ i ∈ w, i ∈ A) ∧ ∀ i ∈ A, w.count i = b i}

def dec (b : ℕ → ℕ) (i j : ℕ) := if j=i then b j-1 else b j

theorem shorter {i : ℕ} (hi : i∈A) {b : ℕ → ℕ} (hp : 0<b i) :
    (∑ j ∈ A, dec b i j)+1=∑ j ∈ A, b j := by
  have t : (∑ j ∈ A.erase i, dec b i j) = ∑ j ∈ A.erase i, b j := by
    refine sum_congr rfl fun j hj => ?_
    simp [dec,(mem_erase.mp hj).1]
  rw [← sum_erase_add _ (dec b i) hi,← sum_erase_add _ b hi,t]
  simp only [dec,↓reduceIte]
  omega

theorem factorial_change {i : ℕ} (hi : i∈A) {b : ℕ → ℕ} (hp : 0<b i) :
    (∏ j ∈ A, (b j).factorial) = b i*(∏ j ∈ A, (dec b i j).factorial) := by
  have t : (∏ j ∈ A.erase i, (dec b i j).factorial) =
      ∏ j ∈ A.erase i, (b j).factorial := by
    refine prod_congr rfl fun j hj => ?_
    simp [dec,(mem_erase.mp hj).1]
  rw [← mul_prod_erase _ (fun j => (b j).factorial) hi,
    ← mul_prod_erase _ (fun j => (dec b i j).factorial) hi,t,← mul_assoc]
  simp only [dec,↓reduceIte]
  have h := Nat.factorial_succ (b i-1)
  rw [Nat.sub_add_cancel hp] at h
  rw [← h]

theorem split_bag (A : Alphabet) (b : ℕ → ℕ) (e : 0 < ∑ i ∈ A, b i) :
    bag A b = pieces (A.filter (fun i => 0<b i))
      (fun i => List.cons i '' bag A (dec b i)) := by
  ext w
  constructor
  · rintro ⟨hw,t⟩
    cases w with
    | nil =>
      have h : ∑ i ∈ A, b i = 0 := sum_eq_zero (fun i hi => by rw [← t i hi]; simp)
      omega
    | cons i w =>
      have hi := hw i List.mem_cons_self
      have v : w.count i+1=b i := by simpa using t i hi
      refine ⟨i,mem_filter.mpr ⟨hi,by omega⟩,w,⟨fun j hj => hw _ (List.mem_cons_of_mem _ hj),?_⟩,rfl⟩
      intro j hj
      by_cases h : j=i
      · subst j; simp [dec,← v]
      · simpa [List.count_cons,dec,h,Ne.symm h] using t j hj
  · rintro ⟨i,hi,p,⟨hw,t⟩,rfl⟩
    obtain ⟨a,h⟩ := mem_filter.mp hi
    constructor
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|v
      · exact a
      · exact hw j v
    · intro j hj
      rw [List.count_cons,t j hj]
      by_cases r : j=i
      · subst j; simp [dec,Nat.sub_add_cancel h]
      · simp [dec,r,Ne.symm r]

theorem multinomial (A : Alphabet) (b : ℕ → ℕ) :
    (bag A b).Finite ∧ (bag A b).ncard * ∏ j ∈ A, (b j).factorial =
      (∑ j ∈ A, b j).factorial := by
  generalize e : (∑ j ∈ A, b j) = n
  induction n generalizing b with
  | zero =>
    have z := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ A) => Nat.zero_le (b i))).mp e
    have eq : bag A b = {[]} := by
      ext w
      constructor
      · rintro ⟨hw,t⟩
        cases w with
        | nil => rfl
        | cons i w =>
          have hi := hw i List.mem_cons_self
          have u := t i hi
          simp [z i hi] at u
      · rintro rfl
        exact ⟨by simp,fun i hi => by simp [z i hi]⟩
    have one : ∏ j ∈ A, (b j).factorial = 1 :=
      prod_eq_one fun j hj => by simp [z j hj]
    simp [eq,one]
  | succ n ih =>
    let I := A.filter (fun i => 0<b i)
    have prev (i : ℕ) (hi : i ∈ I) :
        (bag A (dec b i)).Finite ∧
        (bag A (dec b i)).ncard * ∏ j ∈ A, (dec b i j).factorial = n.factorial := by
      have u := shorter (mem_filter.mp hi).1 (mem_filter.mp hi).2
      exact ih _ (by omega)
    rw [split_bag _ _ (by omega)]
    obtain ⟨fin,c⟩ := sum_pieces I (fun i => List.cons i '' bag A (dec b i))
      (fun i hi => (prev i hi).1.image _) (by
        rintro i _ j _ p ⟨u,_,rfl⟩ ⟨v,_,t⟩
        exact (List.cons.inj t).1.symm)
    refine ⟨fin,?_⟩
    rw [c,sum_mul,Nat.factorial_succ,← e]
    conv_rhs => lhs; rw [← sum_filter_of_ne (p:=fun i => 0<b i)
      (fun i _ hi => Nat.pos_of_ne_zero hi)]
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [Set.ncard_image_of_injective _ List.cons_injective,
      factorial_change (mem_filter.mp hi).1 (mem_filter.mp hi).2,
      mul_left_comm,(prev i hi).2]

def words (s : ℕ) (A : Alphabet) := bag A (fun _ => s)

theorem wf (s : ℕ) (A : Alphabet) : (words s A).Finite :=
  (multinomial A (fun _ => s)).1

theorem count_all (s : ℕ) (A : Alphabet) :
    (words s A).ncard * s.factorial^A.card = (s*A.card).factorial := by
  simpa [words,mul_comm] using (multinomial A (fun _ => s)).2

theorem support (hs : 0<s) (hw : w ∈ words s A) (i : ℕ) : i ∈ w ↔ i ∈ A := by
  refine ⟨hw.1 i, fun hi => List.count_pos_iff.mp ?_⟩
  rw [hw.2 i hi]
  exact hs

theorem alphabet (hs : 0<s) (hw : w ∈ words s A) : w.toFinset = A := by
  ext i
  rw [List.mem_toFinset,support hs hw]

/-- No cut splits the word into two nonempty, letter-disjoint words. -/
def entangled (w : Word) := ∀ u v : Word, w=u++v → u.Disjoint v → u=[] ∨ v=[]
def core (s : ℕ) (A : Alphabet) := {w ∈ words s A | entangled w}

theorem cut (w : Word) (hw : w≠[]) : ∃ u v : Word,
    w=u++v ∧ u.Disjoint v ∧ u≠[] ∧ entangled u := by
  suffices ∀ n (p : Word), p.length=n → p≠[] → ∃ u v : Word,
      p=u++v ∧ u.Disjoint v ∧ u≠[] ∧ entangled u from this _ w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp ne
    by_cases h : entangled p
    · exact ⟨p,[],by simp,by simp,ne,h⟩
    unfold entangled at h
    push Not at h
    obtain ⟨u,v,rfl,dis,lu,lv⟩ := h
    have hv := List.length_pos_iff.mpr lv
    rw [List.length_append] at hp
    obtain ⟨a,b,rfl,d,t,e⟩ := ih u.length (by omega) u rfl lu
    exact ⟨a,b++v,List.append_assoc _ _ _,List.disjoint_append_right.mpr
      ⟨d,(List.disjoint_append_left.mp dis).1⟩,t,e⟩

theorem cut_unique {p q : Word} (u0 : u≠[]) (p0 : p≠[])
    (du : u.Disjoint v) (dp : p.Disjoint q) (eu : entangled u) (ep : entangled p)
    (eq : u++v=p++q) : u=p ∧ v=q := by
  rcases List.append_eq_append_iff.mp eq with ⟨a,rfl,rfl⟩ | ⟨a,rfl,rfl⟩
  · have z := (ep u a rfl (List.disjoint_append_right.mp du).1).resolve_left u0
    simp [z]
  · have z := (eu p a rfl (List.disjoint_append_right.mp dp).1).resolve_left p0
    simp [z]

/-- Split by the letters used in the *suffix*. -/
def join (p : Word × Word) := p.1 ++ p.2
def piece (s : ℕ) (A B : Alphabet) :=
  join '' ((core s (A \ B)) ×ˢ (words s B))

theorem split_mem (hs : 0<s) (h : u++v ∈ words s A) (d : u.Disjoint v) (ne : u≠[]) :
    v.toFinset ⊂ A ∧ u ∈ words s (A \ v.toFinset) ∧ v ∈ words s v.toFinset := by
  have sub : v.toFinset ⊆ A := fun i hi => h.1 i
    (List.mem_append.mpr (.inr (List.mem_toFinset.mp hi)))
  have diff (i : ℕ) : i ∈ u ↔ i ∈ A \ v.toFinset := by
    rw [mem_sdiff,List.mem_toFinset,← support hs h,List.mem_append]
    exact ⟨fun t => ⟨.inl t,d t⟩,fun t => t.1.resolve_right t.2⟩
  refine ⟨⟨sub,?_⟩,⟨fun i => (diff i).mp,?_⟩,⟨by simp,?_⟩⟩
  · intro eq
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil u ne
    obtain ⟨t,b⟩ := mem_sdiff.mp ((diff _).mp hi)
    exact b (eq t)
  · intro i hi
    obtain ⟨t,b⟩ := mem_sdiff.mp hi
    have z := h.2 i t
    rw [List.count_append,List.count_eq_zero.mpr (show i ∉ v by simpa using b),add_zero] at z
    exact z
  · intro i hi
    have z := h.2 i (sub hi)
    have b : i∉u := fun t => d t (List.mem_toFinset.mp hi)
    rw [List.count_append,List.count_eq_zero.mpr b,zero_add] at z
    exact z

theorem combine (sub : B ⊆ A) (hu : u ∈ words s (A \ B)) (hv : v ∈ words s B) :
    u++v ∈ words s A := by
  constructor
  · intro i hi
    rcases List.mem_append.mp hi with x|y
    · exact (mem_sdiff.mp (hu.1 i x)).1
    · exact sub (hv.1 i y)
  · intro i hi
    rw [List.count_append]
    by_cases b : i∈B
    · have t : i∉u := fun h => (mem_sdiff.mp (hu.1 i h)).2 b
      rw [List.count_eq_zero.mpr t,hv.2 i b,zero_add]
    · have t : i∉v := fun h => b (hv.1 i h)
      rw [List.count_eq_zero.mpr t,hu.2 i (mem_sdiff.mpr ⟨hi,b⟩),add_zero]

theorem cut_rule (hs : 0<s) (sub : B ⊂ A)
    (hu : u ∈ core s (A \ B)) (hv : v ∈ words s B) : u≠[] ∧ u.Disjoint v := by
  constructor
  · intro e
    apply sub.2
    intro i hi
    by_contra b
    have t := (support hs hu.1 i).mpr (mem_sdiff.mpr ⟨hi,b⟩)
    simp [e] at t
  · exact fun i x y => (mem_sdiff.mp (hu.1.1 i x)).2 (hv.1 i y)


def smaller (A : Alphabet) := A.powerset.erase A

theorem small_iff : B ∈ smaller A ↔ B ⊂ A := by
  rw [smaller,mem_erase,mem_powerset,ssubset_iff_subset_ne,and_comm]

theorem first_cut (hs : 0<s) (ha : A.Nonempty) :
    words s A = pieces (smaller A) (piece s A) := by
  ext w
  constructor
  · intro hw
    have ne : w≠[] := by
      obtain ⟨i,hi⟩ := ha
      have e := (support hs hw i).mpr hi
      intro t
      simp [t] at e
    obtain ⟨u,v,rfl,d,p,q⟩ := cut w ne
    obtain ⟨sub,h1,h2⟩ := split_mem hs hw d p
    exact ⟨v.toFinset,small_iff.mpr sub,(u,v),⟨⟨h1,q⟩,h2⟩,rfl⟩
  · rintro ⟨B,hB,⟨u,v⟩,⟨⟨hu,_⟩,hv⟩,rfl⟩
    exact combine (small_iff.mp hB).1 hu hv

theorem piece_count (hs : 0<s) (h : B ⊂ A) :
    (piece s A B).ncard = (core s (A \ B)).ncard * (words s B).ncard := by
  have inj : Set.InjOn join ((core s (A \ B)) ×ˢ (words s B)) := by
    rintro ⟨u,v⟩ ⟨a,b⟩ ⟨p,q⟩ ⟨c,d⟩ e
    obtain ⟨u0,du⟩ := cut_rule hs h a b
    obtain ⟨p0,dp⟩ := cut_rule hs h c d
    obtain ⟨rfl,rfl⟩ := cut_unique u0 p0 du dp a.2 c.2 e
    rfl
  rw [piece,inj.ncard_image,Set.ncard_prod]

theorem decompose (hs : 0<s) (ha : A.Nonempty) :
    (words s A).ncard = ∑ B ∈ smaller A,
      (core s (A \ B)).ncard * (words s B).ncard := by
  have cf (X : Alphabet) : (core s X).Finite := (wf s X).subset (fun _ h => h.1)
  have d := sum_pieces (smaller A) (piece s A)
    (fun B _ => ((cf (A \ B)).prod (wf s B)).image join) (by
      rintro B hb C hc _ ⟨⟨u,v⟩,⟨a,b⟩,rfl⟩ ⟨⟨p,q⟩,⟨c,d⟩,e⟩
      obtain ⟨u0,du⟩ := cut_rule hs (small_iff.mp hb) a b
      obtain ⟨p0,dp⟩ := cut_rule hs (small_iff.mp hc) c d
      obtain ⟨rfl,rfl⟩ := cut_unique u0 p0 du dp a.2 c.2 e.symm
      exact (alphabet hs b).symm.trans (alphabet hs d))
  rw [first_cut hs ha,d.2]
  exact sum_congr rfl fun _ h => piece_count hs (small_iff.mp h)

def total (s n : ℕ) : ℚ := (s*n).factorial / (s.factorial:ℚ)^n

theorem size (s : ℕ) (A : Alphabet) : ((words s A).ncard:ℚ) = total s A.card := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (count_all s A)
  simp only [Nat.cast_mul,Nat.cast_pow] at h
  exact (eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'))).mpr h

theorem empty_words (s : ℕ) : words s ∅ = {[]} := by
  ext w
  cases w with
  | nil => simp [words,bag]
  | cons i w => simp [words,bag]; exact ⟨i,by simp⟩

def E (s : ℕ) : ℕ → ℚ
  | 0 => 1
  | n+1 => total s (n+1) - ∑ k ∈ range n, if _h : k<n then
    ((n+1).choose (k+1):ℚ)*total s (k+1)*E s (n-k) else 0
termination_by n => n
decreasing_by omega

theorem recurrence (s n : ℕ) : E s (n+1) =
    total s (n+1) - ∑ k ∈ range n, ((n+1).choose (k+1):ℚ)*total s (k+1)*E s (n-k) := by
  rw [E]
  congr 1
  exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]

theorem convolution (s n : ℕ) (hn : 0<n) :
    total s n = ∑ k ∈ range n, (n.choose k:ℚ) * (total s k * E s (n-k)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sum_range_succ',Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,
    show total s 0 = 1 by simp [total],one_mul,recurrence]
  simp only [Nat.succ_sub_succ_eq_sub,mul_assoc,add_sub_cancel]

theorem targets (s : ℕ) (ha : A.Nonempty) : total s A.card =
    ∑ B ∈ smaller A, total s B.card * E s (A.card-B.card) := by
  let g := fun k => total s k * E s (A.card-k)
  have h := sum_powerset_apply_card g (x:=A)
  rw [← sum_erase_add _ _ (mem_powerset_self A),sum_range_succ,Nat.choose_self,one_smul] at h
  simp only [nsmul_eq_mul] at h
  rw [convolution s A.card (card_pos.mpr ha)]
  exact (add_right_cancel h).symm


theorem count_core (hs : 0<s) (A : Alphabet) :
    ((core s A).ncard:ℚ) = E s A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · let g (B : Alphabet) := total s B.card * E s (A.card-B.card)
      let f (B : Alphabet) := ((core s (A \ B)).ncard:ℚ)*total s B.card
      have e : ∑ B ∈ smaller A, f B = ∑ B ∈ smaller A, g B := by
        have t := congrArg (Nat.cast : ℕ → ℚ) (decompose hs ha)
        simp only [Nat.cast_sum,Nat.cast_mul,size] at t
        exact t.symm.trans (targets s ha)
      have h0 : ∅ ∈ smaller A := small_iff.mpr (empty_ssubset.mpr ha)
      have e' : ∑ B ∈ (smaller A).erase ∅, f B = ∑ B ∈ (smaller A).erase ∅, g B := by
        refine sum_congr rfl fun B hB => ?_
        obtain ⟨ne,hb⟩ := mem_erase.mp hB
        have h := (small_iff.mp hb).1
        have v : A \ B ⊂ A := by
          refine ⟨sdiff_subset,fun t => ?_⟩
          obtain ⟨b,p⟩ := ne_empty_iff_nonempty.mp ne
          exact (mem_sdiff.mp (t (h p))).2 p
        dsimp only [f,g]
        rw [ih _ v,card_sdiff_of_subset h,mul_comm]
      rw [← sum_erase_add _ f h0,← sum_erase_add _ g h0,e'] at e
      have b := add_left_cancel e
      simpa [f,g,total] using b
    · rw [not_nonempty_iff_eq_empty.mp ha]
      have z : core s ∅ = {[]} := by
        ext p
        simp only [core,Set.mem_ofPred_eq,empty_words,Set.mem_singleton_iff]
        exact ⟨fun h => h.1, fun h => ⟨h,by subst p; intro a b e _; exact .inl (List.append_eq_nil_iff.mp e.symm).1⟩⟩
      simp [z,E]

open PowerSeries
abbrev S := PowerSeries ℚ

/-- Exponential generating functions, including the unique empty word. -/
def Aseries (s : ℕ) : S := PowerSeries.mk fun n => total s n / n.factorial
def Fseries (s : ℕ) : S := PowerSeries.mk fun n => ((core s (range n)).ncard:ℚ) / n.factorial

theorem normalized (hs : 0<s) (n : ℕ) :
    coeff n (Fseries s) = E s n / n.factorial := by
  rw [Fseries,coeff_mk,count_core hs,card_range]

theorem normalize_product {n k : ℕ} (h : k≤n) (u v : ℚ) :
    (u/k.factorial)*(v/(n-k).factorial) =
      (n.choose k:ℚ)*(u*v)/n.factorial := by
  have z (i : ℕ) : (i.factorial:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_factorial_mul_factorial h)
  simp only [Nat.cast_mul] at e
  field_simp
  linear_combination -u*v*e

theorem product (hs : 0<s) :
    Aseries s * (Fseries s-1) = Aseries s-1 := by
  ext n
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    Nat.sub_self,map_sub,normalized hs,coeff_zero_one,E]
  simp only [Nat.factorial_zero,Nat.cast_one,div_one,sub_self,mul_zero,add_zero]
  rw [map_sub,coeff_one]
  by_cases h : n=0
  · subst n
    simp [Aseries,total]
  rw [ite_eq_right h,sub_zero,Aseries,coeff_mk,convolution s n (by omega),div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have p := mem_range.mp hi
  rw [coeff_mk,map_sub,normalized hs,coeff_one,ite_eq_right (by omega),sub_zero,
    normalize_product p.le,div_eq_mul_inv]

theorem Bala (hs : 0<s) : Fseries s = 2-(Aseries s)⁻¹ := by
  have c : constantCoeff (Aseries s) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,Aseries,coeff_mk]
    simp [total]
  have e := product hs
  have m : Aseries s * (2-Fseries s) = 1 := by
    linear_combination -e
  calc
    _ = 2-((Aseries s)⁻¹*Aseries s)*(2-Fseries s) := by
      rw [PowerSeries.inv_mul_cancel (Aseries s) (show constantCoeff (Aseries s) ≠ 0 by rw [c]; exact one_ne_zero)]
      ring
    _ = _ := by rw [mul_assoc,m,mul_one]

theorem labelled (hs : 0<s) (n : ℕ) (hn : 0<n) :
    (words s (range n)).ncard =
    ∑ k ∈ range n, n.choose k *
      ((words s (range k)).ncard * (core s (range (n-k))).ncard) := by
  apply Nat.cast_injective (R:=ℚ)
  simp only [Nat.cast_sum,Nat.cast_mul,size,count_core hs,card_range]
  exact convolution _ _ hn

/-- Ordinary generating coefficients of all pairings, with the usual
    recurrence for the odd double factorial (2n−1)!!. -/
def pairs (n : ℕ) := total 2 n / n.factorial

theorem pair_step (n : ℕ) : pairs (n+1) = (2*(n:ℚ)+1)*pairs n := by
  unfold pairs total
  rw [show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n),
    Nat.factorial_succ n,pow_succ]
  have z (i : ℕ) : (i.factorial:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have h : (↑(Nat.factorial 2):ℚ) = 2 := by norm_num [Nat.factorial]
  rw [h]
  push_cast
  field_simp
  ring

def indecomposable : ℕ → ℚ
  | 0 => 1
  | n+1 => pairs (n+1) - ∑ k ∈ range n, if _h : k<n then
    pairs (k+1)*indecomposable (n-k) else 0
termination_by n => n
decreasing_by omega

theorem A000698 (n : ℕ) :
    ((core 2 (range n)).ncard:ℚ) = n.factorial * indecomposable n := by
  rw [count_core (by omega),card_range,mul_comm]
  have z (i : ℕ) : (i.factorial:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [← div_eq_iff (z n)]
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [E,indecomposable]
    | succ n =>
      rw [recurrence,sub_div,indecomposable]
      congr 1
      rw [div_eq_mul_inv,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have p := mem_range.mp hi
      rw [dite_eq_left p,← ih (n-i) (by omega),pairs,← div_eq_mul_inv]
      have h := normalize_product (n:=n+1) (k:=i+1) (by omega) (total 2 (i+1)) (E 2 (n-i))
      rw [Nat.succ_sub_succ_eq_sub,← mul_assoc] at h
      exact h.symm

#print axioms labelled
#print axioms pair_step
#print axioms A000698
#print axioms multinomial
#print axioms cut
#print axioms cut_unique
#print axioms decompose
#print axioms count_core
#print axioms recurrence
#print axioms product
#print axioms Bala
end EntangledWords
end

