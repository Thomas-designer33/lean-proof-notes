/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Stabilization and range of the condensation triangle A326371.
  In reverse lexicographic order a large first part isolates the tail.
-/
module
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace CondensationLimit
open List

abbrev Rows := List ℕ
abbrev Weak (l : Rows) := l.Pairwise (· ≥ ·)
abbrev Pos (l : Rows) := ∀ x ∈ l, 0 < x
def Part (l : Rows) (n : ℕ) := Weak l ∧ Pos l ∧ l.sum = n

variable {l u v : Rows} {m n r i : ℕ}

/-- Replace the copies of each x by one entry of size multiplicity times x.
Order is immaterial after the initial row has been selected. -/
def C (l : Rows) := l.dedup.map fun x => l.count x * x

theorem total (l : Rows) : (C l).sum = l.sum := by
  rw [Finset.sum_list_count l]
  simp only [smul_eq_mul]
  rfl

theorem shorter (h : ¬ l.Nodup) : (C l).length < l.length := by
  rw [C,length_map]
  exact lt_of_not_ge (mt nodup_iff_le_length_dedup.mpr h)

theorem fixed (h : l.Nodup) : C l = l := by
  rw [C,dedup_eq_self.mpr h]
  refine (map_congr_left ?_).trans (map_id _)
  intro i hi
  have := nodup_iff_count_le_one.mp h i
  have := count_pos_iff.mpr hi
  simp [show l.count i = 1 by omega]

theorem fixed_iff (l : Rows) : C l = l ↔ l.Nodup := by
  refine ⟨fun he => ?_,fixed⟩
  by_contra hn
  have ht := shorter hn
  rw [he] at ht
  omega

/-- Count the final application confirming stability as in the OEIS row. -/
def rounds (l : Rows) : ℕ :=
  if h : l.Nodup then 1 else rounds (C l) + 1
termination_by l.length
decreasing_by exact shorter h

theorem already (h : l.Nodup) : rounds l = 1 := by
  rw [rounds,dite_eq_left h]

theorem again (h : ¬ l.Nodup) : rounds l = rounds (C l)+1 := by
  rw [rounds,dite_eq_right h]

theorem separate (h : m ∉ l) : C (m::l) = m::C l := by
  rw [C,C,dedup_cons_of_notMem h,map_cons,count_cons_self,count_eq_zero_of_not_mem h]
  simp only [zero_add,one_mul]
  congr 1
  apply map_congr_left
  intro i hi
  rw [count_cons_of_ne (show m ≠ i by rintro rfl; exact h (mem_dedup.mp hi))]

theorem large (h : l.sum < m) : rounds (m::l) = rounds l := by
  induction l using WellFounded.induction (measure (fun x : Rows => x.length)).wf with
  | h l ih =>
    have hm : m ∉ l := fun hh => h.not_ge (single_le_sum (fun x _ => Nat.zero_le x) _ hh)
    by_cases hn : l.Nodup
    · rw [already hn,already (nodup_cons.mpr ⟨hm,hn⟩)]
    rw [again (show ¬ (m::l).Nodup from fun ht => hn (nodup_cons.mp ht).2),
      again hn,separate hm,ih (C l) (shorter hn) (by rwa [total])]


theorem perm_C (h : l ~ u) : C l ~ C u := by
  unfold C
  simpa only [h.count_eq] using h.dedup.map (fun x => l.count x * x)

theorem perm_rounds (h : l ~ u) : rounds l = rounds u := by
  induction l using WellFounded.induction (measure (fun x : Rows => x.length)).wf generalizing u with
  | h l ih =>
    by_cases hn : l.Nodup
    · rw [already hn,already (h.nodup_iff.mp hn)]
    rw [again hn,again (mt h.nodup_iff.mpr hn),ih (C l) (shorter hn) (perm_C h)]

/- List the partitions of n in decreasing lexicographic order. -/
def asRows (x : Nat.Partition n) : Rows := x.parts.sort (· ≥ ·)

theorem asRows_part (x : Nat.Partition n) : Part (asRows x) n := by
  refine ⟨Multiset.pairwise_sort ..,fun i hi => x.parts_pos ?_,?_⟩
  · simpa [asRows] using hi
  · have he : (↑(asRows x) : Multiset ℕ) = x.parts := Multiset.sort_eq ..
    simpa using (congrArg Multiset.sum he).trans x.parts_sum

theorem part_rows_onto (h : Part l n) : ∃ x : Nat.Partition n, asRows x = l := by
  let x : Nat.Partition n := ⟨l,fun {i} hi => h.2.1 i (by simpa using hi),by simpa using h.2.2⟩
  refine ⟨x,Perm.eq_of_pairwise' (asRows_part x).1 h.1 ?_⟩
  exact Multiset.coe_eq_coe.mp (show (↑(asRows x) : Multiset ℕ) = x.parts from Multiset.sort_eq ..)

noncomputable def parts (n : ℕ) : List Rows :=
  (Finset.univ.image (asRows (n := n))).sort (· ≥ ·)

theorem parts_mem : l ∈ parts n ↔ Part l n := by
  rw [parts,Finset.mem_sort,Finset.mem_image]
  exact ⟨fun ⟨x,_,he⟩ => he ▸ asRows_part x,fun h => by
    obtain ⟨x,he⟩ := part_rows_onto h
    exact ⟨x,Finset.mem_univ x,he⟩⟩

theorem parts_sorted (n : ℕ) : (parts n).Pairwise (· > ·) :=
  (Finset.sortedGT_sort _).pairwise

theorem single_part (h : 0 < n) : [n] ∈ parts n := by
  simp [parts_mem,Part,Weak,Pos,h]

theorem parts_nonempty (n : ℕ) : 0 < (parts n).length := by
  cases n with
  | zero => exact length_pos_of_mem (show [] ∈ parts 0 by simp [parts_mem,Part,Weak,Pos])
  | succ n => exact length_pos_of_mem (single_part (Nat.succ_pos _))

noncomputable def tails (r : ℕ) := (range r).flatMap parts

theorem tails_succ (r : ℕ) : tails (r+1) = tails r ++ parts r := by
  simp [tails,range_succ]

theorem tails_mem : l ∈ tails r ↔ l.sum < r ∧ Weak l ∧ Pos l := by
  simp [tails,parts_mem,Part,and_left_comm,and_comm]

theorem tails_nested {s : ℕ} (h : r ≤ s) : tails r <+: tails s := by
  induction s,h using Nat.le_induction with
  | base => exact prefix_refl _
  | succ s _ ih => rw [tails_succ]; exact ih.trans ⟨parts s,rfl⟩

theorem tails_len (r : ℕ) : r ≤ (tails r).length := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [tails_succ,length_append]
    exact Nat.add_le_add ih (parts_nonempty r)

theorem prefix_of_ordered {p q : List Rows} (hp : p.Pairwise (· > ·))
    (hq : q.Pairwise (· > ·)) (hs : ∀ a ∈ p, a ∈ q)
    (sep : ∀ a ∈ p, ∀ b ∈ q, b ∉ p → a > b) : p <+: q := by
  let f : Rows → Bool := fun y => decide (y ∉ p)
  have ho : (p ++ q.filter f).Pairwise (· > ·) := by
    refine pairwise_append.mpr ⟨hp,hq.filter _,?_⟩
    intro a ha b hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact sep a ha b hb (by simpa [f] using hb')
  refine ⟨q.filter f,ho.eq_of_mem_iff hq ?_⟩
  intro a
  by_cases h : a ∈ p
  · simp [h,hs a h]
  · simp [f,h]


def pad (n : ℕ) (t : Rows) := (n - t.sum)::t

theorem padded_sorted (h : r ≤ n+1) : ((tails r).map (pad n)).Pairwise (· > ·) := by
  induction r with
  | zero => simp [tails]
  | succ r ih =>
    rw [tails_succ,map_append,pairwise_append]
    refine ⟨ih (by omega),?_,?_⟩
    · rw [pairwise_map]
      have hh := parts_sorted r
      apply hh.imp_of_mem
      intro a b ha hb hab
      exact cons_lt_cons_iff.mpr (.inr ⟨by rw [(parts_mem.mp ha).2.2,(parts_mem.mp hb).2.2],hab⟩)
    · intro a ha b hb
      obtain ⟨t,ht,rfl⟩ := mem_map.mp ha
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hb
      have := (tails_mem.mp ht).1
      have := (parts_mem.mp hu).2.2
      exact cons_lt_cons_iff.mpr (.inl (by omega))

/-- Include the boundary where the new head can equal the largest tail entry. -/
theorem padded_prefix (hn : 0 < n) (h : 2*r ≤ n+2) :
    (tails r).map (pad n) <+: parts n := by
  apply prefix_of_ordered (padded_sorted (by omega)) (parts_sorted n)
  · intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_map.mp ha
    obtain ⟨hs,hw,hp⟩ := tails_mem.mp ht
    refine parts_mem.mpr ⟨pairwise_cons.mpr ⟨?_,hw⟩,?_,?_⟩
    · intro x hx
      have := single_le_sum (fun y _ => Nat.zero_le y) x hx
      omega
    · intro x hx
      rcases mem_cons.mp hx with rfl | hx
      · omega
      · exact hp x hx
    · rw [pad,sum_cons]; omega
  · intro a ha b hb hb'
    obtain ⟨t,ht,rfl⟩ := mem_map.mp ha
    have := (tails_mem.mp ht).1
    obtain ⟨hw,hp,hs⟩ := parts_mem.mp hb
    cases b with
    | nil => simp at hs; omega
    | cons b v =>
      rw [sum_cons] at hs
      have hv : r ≤ v.sum := by
        by_contra! hs'
        refine hb' (mem_map.mpr ⟨v,tails_mem.mpr ⟨hs',(pairwise_cons.mp hw).2,?_⟩,?_⟩)
        · exact fun x hx => hp x (mem_cons_of_mem b hx)
        · unfold pad; rw [show n - v.sum = b by omega]
      exact cons_lt_cons_iff.mpr (.inl (by omega))

noncomputable def row (n : ℕ) := (parts n).map rounds
noncomputable def chunk (r : ℕ) := (tails r).map rounds

theorem chunk_succ (r : ℕ) : chunk (r+1) = chunk r ++ row r := by
  rw [chunk,tails_succ,map_append]; rfl

theorem chunk_len (r : ℕ) : r ≤ (chunk r).length := by
  rw [chunk,length_map]; exact tails_len _

theorem chunk_nested {s : ℕ} (h : r ≤ s) : chunk r <+: chunk s :=
  (tails_nested h).map rounds

/-- An entire initial segment stabilizes at once. -/
theorem block_stability (hn : 0 < n) (h : 2*r ≤ n+1) : chunk r <+: row n := by
  have he : ((tails r).map (pad n)).map rounds = chunk r := by
    rw [map_map,chunk]
    apply map_congr_left
    intro t ht
    have := (tails_mem.mp ht).1
    exact large (by omega)
  rw [← he]
  exact (padded_prefix hn (by omega : 2*r ≤ n+2)).map rounds

noncomputable def limit (i : ℕ) := (chunk (i+1))[i]?.getD 0

theorem prefix_read {p q : Rows} (hp : p <+: q) (hi : i < p.length) :
    q[i]? = p[i]? := by
  obtain ⟨s,rfl⟩ := hp
  exact getElem?_append_left hi

theorem limit_reads (h : i < (chunk r).length) : (chunk r)[i]? = some (limit i) := by
  have ht : i < (chunk (i+1)).length := chunk_len _
  have he : (chunk r)[i]? = (chunk (i+1))[i]? := by
    rcases le_total (i+1) r with hs | hs
    · exact prefix_read (chunk_nested hs) ht
    · exact (prefix_read (chunk_nested hs) h).symm
  rw [he,limit,getElem?_eq_getElem ht]; rfl

theorem column_stability (h : 2*i+1 ≤ n) : (row n)[i]? = some (limit i) := by
  have ht : i < (chunk (i+1)).length := chunk_len _
  exact (prefix_read (block_stability (by omega) (by omega : 2*(i+1) ≤ n+1)) ht).trans
    (limit_reads ht)

/-- The economical way to keep a collision alive for k steps. -/
def tower (a : ℕ) : ℕ → Rows
  | 0 => [a]
  | k+1 => 2^k*a :: tower a k

theorem tower_part (ha : 0 < m) (k : ℕ) : Part (tower m k) (2^k*m) := by
  induction k with
  | zero => simp [tower,Part,Weak,Pos,ha]
  | succ k ih =>
    obtain ⟨hw,hp,hs⟩ := ih
    rw [tower]
    refine ⟨pairwise_cons.mpr ⟨fun x hx => ?_,hw⟩,?_,?_⟩
    · rw [← hs]
      exact single_le_sum (fun y _ => Nat.zero_le y) x hx
    · intro x hx
      rcases mem_cons.mp hx with rfl | hx
      · exact Nat.mul_pos (Nat.pow_pos (by omega)) ha
      · exact hp x hx
    · rw [sum_cons,hs,pow_succ]; ring

theorem tower_repeat (m k : ℕ) : ¬ (tower m (k+1)).Nodup := by
  induction k with
  | zero => simp [tower]
  | succ k ih => rw [tower]; exact fun h => ih (nodup_cons.mp h).2

theorem pair (m : ℕ) : C [m,m] = [2*m] := by
  rw [C,dedup_cons_of_mem (by simp)]
  simp

theorem collapse (ha : 0 < m) (k : ℕ) : C (tower m (k+1)) = tower (2*m) k := by
  induction k with
  | zero => simpa only [tower,pow_zero,one_mul] using pair m
  | succ k ih =>
    have hm : 2^(k+1)*m ∉ tower m (k+1) := by
      rw [tower]
      intro h
      have hl : 2^k*m < 2^(k+1)*m := by
        have := Nat.mul_pos (Nat.pow_pos (by omega : 0 < 2) (n := k)) ha
        rw [show 2^(k+1)*m = 2*(2^k*m) by ring]; omega
      rcases mem_cons.mp h with h | h
      · exact hl.ne' h
      · exact hl.not_ge ((single_le_sum (fun y _ => Nat.zero_le y) _ h).trans_eq
          (tower_part ha k).2.2)
    rw [tower,separate hm,ih,tower,pow_succ,mul_assoc]

theorem tower_rounds (ha : 0 < m) (k : ℕ) : rounds (tower m k) = k+1 := by
  induction k generalizing m with
  | zero => exact already (by simp [tower])
  | succ k ih =>
    rw [again (tower_repeat m k),collapse ha,ih (by omega)]

theorem first_part (hr : 0 < r) : [[r]] <+: parts r := by
  apply prefix_of_ordered (by simp) (parts_sorted r)
  · simpa using single_part hr
  · intro a ha b hb hn
    simp only [mem_singleton] at ha hn
    subst a
    obtain ⟨_,hp,hs⟩ := parts_mem.mp hb
    cases b with
    | nil => simp at hs; omega
    | cons b v =>
      rw [sum_cons] at hs
      have hv : 0 < v.sum := by
        cases v with
        | nil => simp at hs; exact (hn (by rw [hs])).elim
        | cons c v =>
          have := hp c (by simp)
          rw [sum_cons]; omega
      exact cons_lt_cons_iff.mpr (.inl (by omega))

theorem after_prefix {p q : List Rows} {f : Rows → ℕ} {b : Rows}
    (h : p ++ [b] <+: q) : (q.map f)[p.length]? = some (f b) := by
  obtain ⟨v,rfl⟩ := h
  simp only [map_append,map_singleton,append_assoc]
  rw [getElem?_append_right (by simp),length_map,Nat.sub_self]
  rfl

/-- The first column of the next block has its last exception at n = 2r. -/
theorem last_exception (hr : 0 < r) :
    limit (chunk r).length = 1 ∧ (row (2*r))[(chunk r).length]? = some 2 := by
  have hp : tails r ++ [[r]] <+: tails (r+1) := by
    obtain ⟨v,hv⟩ := first_part hr
    rw [tails_succ,← hv]; exact ⟨v,append_assoc ..⟩
  have ht : (chunk r).length = (tails r).length := length_map _
  have hi : (chunk r).length < (chunk (r+1)).length := by
    rw [chunk_succ,length_append,row,length_map]
    exact Nat.lt_add_of_pos_right (parts_nonempty r)
  constructor
  · have he := limit_reads hi
    rw [ht] at he ⊢
    rw [chunk,after_prefix hp,already (by simp)] at he
    exact (Option.some.inj he).symm
  · have hx := (hp.map (pad (2*r))).trans (padded_prefix (by omega) (by omega))
    rw [map_append,map_singleton,show pad (2*r) [r] = [r,r] by
      simp only [pad,sum_singleton]; rw [show 2*r-r=r by omega]] at hx
    rw [row,ht,← length_map (f := pad (2*r)),after_prefix hx,again (by simp),pair,already (by simp)]


/-- Below the new threshold only a singleton could contribute to a given output. -/
theorem double_floor (h : ∀ x, 2 ≤ l.count x → m ≤ x) :
    ∀ y, 2 ≤ (C l).count y → 2*m ≤ y := by
  intro y hy
  by_contra! hl
  have hc : (C l).count y ≤ l.dedup.count y := by
    rw [C,count_eq_countP,countP_map,count_eq_countP]
    apply countP_mono_left
    intro x hx he
    have hp := count_pos_iff.mpr (mem_dedup.mp hx)
    simp only [Function.comp_apply,beq_iff_eq] at he ⊢
    by_cases hh : 2 ≤ l.count x
    · exact (hl.not_ge ((Nat.mul_le_mul hh (h x hh)).trans_eq he)).elim
    · rwa [show l.count x = 1 by omega,one_mul] at he
  have := nodup_iff_count_le_one.mp (nodup_dedup l) y
  omega

theorem weight_bound {k : ℕ} (h : ∀ x, 2 ≤ l.count x → m ≤ x)
    (hr : k+2 ≤ rounds l) : 2^(k+1)*m ≤ l.sum := by
  have hn : ¬ l.Nodup := by
    intro he
    rw [already he] at hr
    omega
  induction k generalizing m l with
  | zero =>
    rw [nodup_iff_count_le_one] at hn
    push Not at hn
    obtain ⟨x,hx⟩ := hn
    rw [pow_one,← total]
    exact (Nat.mul_le_mul hx (h x hx)).trans (single_le_sum (fun y _ => Nat.zero_le y) _
      (mem_map.mpr ⟨x,mem_dedup.mpr (count_pos_iff.mp (by omega)),rfl⟩))
  | succ k ih =>
    rw [again hn] at hr
    rw [pow_succ,mul_assoc,← total]
    apply ih (double_floor h) (by omega)
    intro hd
    rw [already hd] at hr
    omega

theorem least_weight (k : ℕ) :
    IsLeast {n | ∃ l, Part l n ∧ rounds l = k+2} (2^(k+1)) := by
  constructor
  · exact ⟨tower 1 (k+1),by simpa using tower_part (m := 1) (by omega) (k+1),
      tower_rounds (by omega) _⟩
  · intro n hn
    obtain ⟨l,hl,he⟩ := hn
    have hb := weight_bound (k := k) (m := 1) (l := l) (fun x hx =>
      hl.2.1 x (count_pos_iff.mp (by omega))) he.ge
    simpa [hl.2.2] using hb

theorem limit_pos (i : ℕ) : 0 < limit i := by
  have hi := limit_reads (show i < (chunk (i+1)).length from chunk_len _)
  obtain ⟨x,_,hx⟩ := mem_map.mp (mem_iff_getElem?.mpr ⟨i,hi⟩ : limit i ∈ (tails (i+1)).map rounds)
  rw [← hx,rounds]
  split <;> omega

/-- Every positive integer is attained arbitrarily far out in the limiting row. -/
theorem frequent (k b : ℕ) : ∃ i ≥ b, limit i = k+1 := by
  let n := 2^k*(b+1)
  have h : k+1 ∈ row n := mem_map.mpr ⟨tower (b+1) k,parts_mem.mpr
    (tower_part (by omega) k),tower_rounds (by omega) k⟩
  obtain ⟨j,hj⟩ := mem_iff_getElem?.mp h
  have hh : (chunk (n+1))[(chunk n).length+j]? = some (k+1) := by
    rw [chunk_succ,getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact hj
  refine ⟨(chunk n).length+j,?_,?_⟩
  · have hl : b+1 ≤ n := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    have := chunk_len n
    omega
  · exact Option.some.inj ((limit_reads (List.getElem?_eq_some_iff.mp hh).choose).symm.trans hh)

theorem condensation_limit :
    (∀ i n, 2*i+1 ≤ n → (row n)[i]? = some (limit i)) ∧
    (∀ m, (∃ i, limit i = m) ↔ 0 < m) := by
  refine ⟨fun _ _ h => column_stability h,fun m => ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩; exact limit_pos _
  · intro hm
    obtain ⟨i,_,hi⟩ := frequent (m-1) 0
    exact ⟨i,by omega⟩

#print axioms perm_rounds
#print axioms fixed_iff
#print axioms block_stability
#print axioms last_exception
#print axioms least_weight
#print axioms frequent
#print axioms condensation_limit

end CondensationLimit
end
