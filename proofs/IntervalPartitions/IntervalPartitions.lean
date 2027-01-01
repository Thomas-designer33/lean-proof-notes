/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A325763. A decreasing list covers all interval sums exactly when
  it has a long enough terminal string of ones. Transposing the part
  left after removing this forced border gives a partition without ones.
-/
module
public import Mathlib.NumberTheory.Divisors
public import StaircaseBalance
import all StaircaseBalance

@[expose] public section
namespace IntervalPartitions

open StaircaseBalance List
variable {l a c : Rows} {n m k t : ℕ}

/-- A consecutive word in the list, with specified sum. -/
def Segment (l : Rows) (t : ℕ) :=
  ∃ p v q : Rows, l = p ++ v ++ q ∧ v.sum = t

def Cover (l : Rows) := ∀ t, 0 < t → t ≤ l.sum → Segment l t

theorem reverse_iff (l : Rows) (t : ℕ) : Segment l.reverse t ↔ Segment l t := by
  constructor
  · rintro ⟨p,v,q,h,hv⟩
    have he := congrArg reverse h
    exact ⟨q.reverse,v.reverse,p.reverse,by simpa [append_assoc] using he,by simpa using hv⟩
  · rintro ⟨p,v,q,h,hv⟩
    exact ⟨q.reverse,v.reverse,p.reverse,by simp [h,append_assoc],by simpa using hv⟩

theorem ones_sum (k : ℕ) : (replicate k (1:ℕ)).sum = k := by
  simp

theorem suffix_ones (j k : ℕ) (h : j ≤ k) :
    replicate k (1:ℕ) = replicate (k-j) 1 ++ replicate j 1 := by
  rw [← replicate_add,Nat.sub_add_cancel h]

theorem trimOnes (a : Rows) (h : t ≤ (a ++ replicate k 1).sum)
    (h' : a.sum ≤ t) : Segment (a ++ replicate k 1) t := by
  rw [sum_append,ones_sum] at h
  refine ⟨[],a ++ replicate (t-a.sum) 1,replicate (k-(t-a.sum)) 1,?_,?_⟩
  · rw [nil_append,append_assoc,← replicate_add,show t-a.sum+(k-(t-a.sum))=k by omega]
  · rw [sum_append,ones_sum]
    omega

theorem intervals {a : Rows} (k : ℕ) (h : ∀ x ∈ a, x ≤ k+1) :
    Cover (a ++ replicate k 1) := by
  induction a with
  | nil => exact fun t _ ht => trimOnes [] ht (by simp)
  | cons x xs ih =>
    intro t ht hu
    by_cases h' : t ≤ (xs ++ replicate k 1).sum
    · obtain ⟨p,v,q,he,hv⟩ :=
        ih (fun y hy => h y (mem_cons_of_mem _ hy)) _ ht h'
      exact ⟨x::p,v,q,by simp [he],hv⟩
    · apply trimOnes _ hu
      rw [sum_append,ones_sum] at h'
      have hx := h x (by simp)
      rw [sum_cons]
      omega

private theorem sum_one (hp : Pos l) (hs : l.sum = 1) : l = [1] := by
  cases l with
  | nil => simp at hs
  | cons x xs =>
    have hx := hp x (by simp)
    rw [sum_cons] at hs
    cases xs with
    | nil => simp at hs; rw [hs]
    | cons y ys =>
      have hy := hp y (by simp)
      rw [sum_cons] at hs
      omega

/-- Targets closer to the total than the largest part must use that part. -/
theorem suffix_of_cover (h : Cover (m::l)) (j : ℕ) (hj : j < m) :
    ∃ p q : Rows, l = p ++ q ∧ q.sum = j := by
  obtain ⟨u,v,w,he,hv⟩ := h (m+l.sum-j) (by omega) (by rw [sum_cons]; omega)
  have hh := congrArg List.sum he
  simp only [sum_cons,sum_append] at hh
  cases u with
  | cons x xs =>
    have hx : x = m := by simpa using (congrArg (fun r => r.headD 0) he.symm)
    rw [sum_cons] at hh
    omega
  | nil =>
    rw [nil_append] at he
    cases v with
    | nil => simp at hv; omega
    | cons y ys =>
      rw [cons_append,cons.injEq] at he
      exact ⟨ys,w,he.2,by simp only [sum_nil,zero_add] at hh; omega⟩


/-- Adjacent suffix totals force individual terminal parts to be 1. -/
theorem forced (h : Cover (m::l)) (hp : Pos l) (k : ℕ) (hk : k < m) :
    ∃ a : Rows, l = a ++ replicate k 1 := by
  induction k with
  | zero => exact ⟨l,by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih (by omega)
    obtain ⟨p,q,he,hq⟩ := suffix_of_cover h (k+1) hk
    rcases append_eq_append_iff.mp (ha.symm.trans he) with ⟨u,_,hu⟩|⟨u,hau,hu⟩
    · have hs := congrArg List.sum hu
      rw [ones_sum,sum_append,hq] at hs
      omega
    · rw [hu,sum_append,ones_sum] at hq
      have hp' : Pos u := by
        intro x hx
        apply hp
        rw [ha,hau]
        exact mem_append_left _ (mem_append_right _ hx)
      have hs := sum_one hp' (by omega)
      exact ⟨p,by rw [ha,hau,hs,replicate_succ,append_assoc]; rfl⟩

theorem criterion (hw : Weak (m::l)) (hp : Pos (m::l)) :
    Cover (m::l) ↔ ∃ a : Rows, l = a ++ replicate (m-1) 1 := by
  have hm := hp m (by simp)
  constructor
  · intro h
    exact forced h (fun i hi => hp _ (mem_cons_of_mem _ hi)) _ (by omega)
  · rintro ⟨a,rfl⟩
    apply intervals (a:=m::a)
    intro x hx
    rcases mem_cons.mp hx with rfl|h
    · omega
    have := (pairwise_cons.mp hw).1 x (mem_append_left _ h)
    omega

abbrev Full (n : ℕ) :=
  {l : Rows // Weak l ∧ Pos l ∧ l.sum = n ∧ Cover l}

abbrev NoOnes (n : ℕ) :=
  {l : Rows // Weak l ∧ (∀ x ∈ l, 2 ≤ x) ∧ l.sum = n}

def peel (a : Rows) := a.map (·-2)
def liftByTwo (a : Rows) := a.map (·+2)

theorem lift_peel (ha : ∀ x ∈ a, 2 ≤ x) : liftByTwo (peel a) = a := by
  rw [liftByTwo,peel,map_map]
  exact (map_congr_left (fun x hx => Nat.sub_add_cancel (ha x hx))).trans (map_id a)

theorem peel_lift (a : Rows) : peel (liftByTwo a) = a := by
  simp [peel,liftByTwo,Function.comp_def]

theorem peel_weak (ha : Weak a) : Weak (peel a) := by
  rw [peel,Weak,pairwise_map]
  exact ha.imp (by intro i j h; omega)

theorem lift_weak (ha : Weak a) : Weak (liftByTwo a) := by
  rw [liftByTwo,Weak,pairwise_map]
  exact ha.imp (by intro i j h; omega)

theorem lift_sum (a : Rows) : (liftByTwo a).sum = a.sum + 2*a.length := by
  unfold liftByTwo
  induction a with
  | nil => rfl
  | cons x xs ih => rw [map_cons,sum_cons,ih,sum_cons,length_cons]; omega

def border (a : Rows) : Rows :=
  a.length :: (cols a ++ replicate (a.length-1) 1)

theorem border_sum (wa : Weak a) (h : 0 < a.length) :
    (border a).sum + 1 = (liftByTwo a).sum := by
  rw [border,sum_cons,sum_append,ones_sum,(cols_info wa).2.2.2.2,lift_sum]
  omega

theorem border_info (wa : Weak a) (h : 0 < a.length) :
    Weak (border a) ∧ Pos (border a) ∧ Cover (border a) := by
  obtain ⟨hw,hp,hu,_⟩ := cols_info wa
  have hwp : Weak (border a) ∧ Pos (border a) := by
    constructor
    · apply pairwise_cons.mpr
      constructor
      · intro y hy
        rcases mem_append.mp hy with h'|h'
        · exact hu _ h'
        rw [(mem_replicate.mp h').2]
        exact h
      · refine pairwise_append.mpr ⟨hw,pairwise_replicate.mpr (Or.inr le_rfl),?_⟩
        intro x hx y hy
        rw [(mem_replicate.mp hy).2]
        exact hp _ hx
    · intro y hy
      rcases mem_cons.mp hy with rfl|h'
      · exact h
      rcases mem_append.mp h' with hh|hh
      · exact hp _ hh
      rw [(mem_replicate.mp hh).2]
      exact Nat.zero_lt_one
  exact ⟨hwp.1,hwp.2,(criterion hwp.1 hwp.2).mpr ⟨cols a,rfl⟩⟩

/-- A partition of n+2 without ones yields a covering partition of n+1.
Subtract two from each part, transpose, and add the forced border. -/
def toFull (x : NoOnes (n+2)) : Full (n+1) := by
  obtain ⟨hw,hp,hs⟩ := x.property
  have h : 0 < (peel x.val).length := by
    rw [peel,length_map]
    by_contra! he
    rw [length_eq_zero_iff.mp (by omega : x.val.length = 0),sum_nil] at hs
    omega
  obtain ⟨hw',hp',hc⟩ := border_info (peel_weak hw) h
  refine ⟨border (peel x.val),hw',hp',?_,hc⟩
  have ht := border_sum (peel_weak hw) h
  rw [lift_peel hp,hs] at ht
  omega

theorem toFull_inj : Function.Injective (toFull (n:=n)) := by
  intro x y he
  have h : border (peel x.val) = border (peel y.val) := congrArg Subtype.val he
  rw [border,border,cons.injEq] at h
  obtain ⟨hl,hc⟩ := h
  rw [hl] at hc
  have ht := cols_inj (peel_weak x.property.1) (peel_weak y.property.1) hl
    (append_cancel_right hc)
  exact Subtype.ext ((lift_peel x.property.2.1).symm.trans
    ((congrArg liftByTwo ht).trans (lift_peel y.property.2.1)))

theorem toFull_onto : Function.Surjective (toFull (n:=n)) := by
  rintro ⟨_|⟨m,l⟩,hw,hp,hs,hc⟩
  · simp at hs
  obtain ⟨u,rfl⟩ := (criterion hw hp).mp hc
  have h := pairwise_cons.mp hw
  have hw' : Weak u := (pairwise_append.mp h.2).1
  have hp' : Pos u := fun i hi => hp i (mem_cons_of_mem _ (mem_append_left _ hi))
  have hu : ∀ i ∈ u, i ≤ m := fun i hi => h.1 _ (mem_append_left _ hi)
  obtain ⟨a,ha,hl,he⟩ := cols_onto m hw' hp' hu
  have hb : border a = m :: (u ++ replicate (m-1) 1) := by rw [border,hl,he]
  have hm := hp m (by simp)
  have ht := border_sum ha (by omega)
  rw [hb,hs] at ht
  have htwo : ∀ i ∈ liftByTwo a, 2 ≤ i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    omega
  refine ⟨⟨liftByTwo a,lift_weak ha,htwo,by omega⟩,Subtype.ext ?_⟩
  change border (peel (liftByTwo a)) = _
  rw [peel_lift,hb]

noncomputable def bijection (n : ℕ) : NoOnes (n+2) ≃ Full (n+1) :=
  Equiv.ofBijective toFull ⟨toFull_inj,toFull_onto⟩

instance : Finite (NoOnes n) :=
  finite_rows (n:=n) _ fun _ h => ⟨h.1,fun x hx => lt_of_lt_of_le (by norm_num) (h.2.1 x hx),h.2.2⟩

instance : Finite (Full n) :=
  finite_rows (n:=n) _ fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩

theorem preserve (x : NoOnes (n+2)) :
    (toFull x).val.headD 0 = x.val.length := by
  change (border (peel x.val)).headD 0 = _
  rw [border,headD_cons,peel,length_map]

theorem A325763 (n : ℕ) : Nat.card (Full (n+1)) = Nat.card (NoOnes (n+2)) :=
  Nat.card_congr (bijection n).symm

theorem by_largest (n m : ℕ) :
    Nat.card {x : Full (n+1) // x.val.headD 0 = m} =
    Nat.card {x : NoOnes (n+2) // x.val.length = m} := by
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (bijection n)
  intro x
  change x.val.length = m ↔ (toFull x).val.headD 0 = m
  rw [preserve]

theorem empty : Nat.card (Full 0) = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ?_
  have hz : Full 0 := ⟨[],by simp [Weak,Pos,Cover]⟩
  refine ⟨?_,⟨hz⟩⟩
  have eq (l : Full 0) : l.val = [] := by
    obtain ⟨_|⟨x,xs⟩,_,hp,hs,_⟩ := l
    · rfl
    · have := hp x (by simp)
      rw [sum_cons] at hs
      omega
  exact ⟨fun x y => Subtype.ext ((eq x).trans (eq y).symm)⟩


/-! A refinement for distinct words with the same interval sum.
Two copies of the same word count only once, as in A325765. -/

def Word (l v : Rows) := ∃ p q : Rows, l = p ++ v ++ q
def Separated (l : Rows) :=
  ∀ u v : Rows, Word l u → Word l v → u.sum = v.sum → u = v

private theorem singleton_word {i : ℕ} (h : i ∈ l) : Word l [i] := by
  obtain ⟨p,q,he⟩ := append_of_mem h
  exact ⟨p,q,by simp [he]⟩

private theorem tail_part {i : ℕ} (hi : i ≤ k) (a : Rows) :
    Word (a ++ replicate k 1) (replicate i 1) := by
  exact ⟨a ++ replicate (k-i) 1,[],by rw [append_nil,append_assoc,← suffix_ones i k hi]⟩

private theorem all_max (hm : 0 < m) (hw : Weak (m::(a++replicate (m-1) 1)))
    (hp : Pos (m::(a++replicate (m-1) 1)))
    (h : Separated (m::(a++replicate (m-1) 1))) :
    a = replicate a.length m := by
  have hx : ∀ x ∈ a, x = m := by
    intro x hh
    have hx := mem_append_left (replicate (m-1) 1) hh
    have hb := (pairwise_cons.mp hw).1 x hx
    have hz := hp _ (mem_cons_of_mem _ hx)
    by_contra hne
    have hx' : x ≤ m-1 := by omega
    have ha := singleton_word (mem_cons_of_mem m hx)
    have ht := tail_part hx' (m::a)
    have ho := h _ _ ha ht (by rw [ones_sum]; simp)
    have he := congrArg length ho
    rw [length_singleton,length_replicate] at he
    obtain ⟨p,q,hq⟩ := append_of_mem hh
    have hw' : Weak a := (pairwise_append.mp (pairwise_cons.mp hw).2).1
    rw [hq] at hw'
    have hq' : q = replicate q.length 1 := by
      apply eq_replicate_of_mem
      intro z hz'
      have hi := (pairwise_cons.mp (pairwise_append.mp hw').2.1).1 z hz'
      have hpos : 0 < z := hp z (mem_cons_of_mem _ (mem_append_left _
        (by rw [hq]; simp [hz'])))
      omega
    have ht' : Word (m::(a++replicate (m-1) 1)) (replicate m 1) := by
      have heq : m::(a++replicate (m-1) 1) = (m::p) ++ replicate (q.length+m) 1 := by
        have hz' : q ++ replicate (m-1) 1 = replicate (q.length+(m-1)) 1 := by
          rw [replicate_add]
          exact congrArg (· ++ replicate (m-1) 1) hq'
        rw [hq,← he,append_assoc,cons_append,hz',show q.length+m=q.length+(m-1)+1 by omega,
          replicate_succ,cons_append]
      rw [heq]
      exact tail_part (by omega) _
    have hh' := h _ _ (singleton_word (i:=m) mem_cons_self) ht' (by rw [ones_sum]; simp)
    have hl := congrArg length hh'
    rw [length_singleton,length_replicate] at hl
    omega
  exact eq_replicate_of_mem hx


def row (m k : ℕ) : Rows := replicate k m ++ replicate (m-1) 1

theorem word_row {u : Rows} (hm : 0 < m) (h : Word (row m k) u) :
    ∃ i j : ℕ, j < m ∧ u = replicate i m ++ replicate j 1 := by
  obtain ⟨p,q,he⟩ := h
  have hh : u = ((row m k).drop p.length).take u.length := by
    rw [he,append_assoc,drop_left,take_left]
  unfold row at hh
  rw [drop_append,drop_replicate,drop_replicate,take_append,
    take_replicate,take_replicate] at hh
  exact ⟨_,_,by omega,hh⟩

theorem unique_row (hm : 0 < m) (k : ℕ) : Separated (row m k) := by
  intro u v hu hv he
  obtain ⟨i,j,hj,rfl⟩ := word_row hm hu
  obtain ⟨r,s,hs,rfl⟩ := word_row hm hv
  simp only [sum_append,sum_replicate,smul_eq_mul,mul_one] at he
  have h : j=s := by
    have := congrArg (· % m) he
    simpa [Nat.add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hs] using this
  rw [h] at he ⊢
  rw [Nat.mul_right_cancel hm (Nat.add_right_cancel he)]

theorem row_shape (hw : Weak (m::l)) (hp : Pos (m::l)) (hc : Cover (m::l)) :
    Separated (m::l) ↔ ∃ k, m::l = row m (k+1) := by
  have hm : 0 < m := hp m (by simp)
  constructor
  · intro hh
    obtain ⟨a,rfl⟩ := (criterion hw hp).mp hc
    have he := all_max hm hw hp hh
    exact ⟨a.length,by rw [row,replicate_succ,cons_append,← he]⟩
  · rintro ⟨k,hk⟩
    rw [hk]
    exact unique_row hm _

theorem row_weight (k m : ℕ) (hm : 0 < m) :
    (row m (k+1)).sum + 1 = (k+2)*m := by
  rw [row,sum_append,sum_replicate,ones_sum,smul_eq_mul,add_mul (k+1) 1 m,one_mul]
  omega


abbrev UniqueFull (n : ℕ) := {x : Full n // Separated x.val}

def largest (x : UniqueFull n) := x.val.val.headD 0

theorem factor (x : UniqueFull (n+1)) :
    0 < largest x ∧ ∃ k, x.val.val = row (largest x) (k+1) ∧
      n+2 = (k+2)*largest x := by
  rcases x with ⟨⟨_|⟨m,l⟩,hw,hp,hs,hc⟩,hu⟩
  · simp at hs
  have hm := hp m (by simp)
  obtain ⟨k,hk⟩ := (row_shape hw hp hc).mp hu
  refine ⟨hm,k,hk,?_⟩
  change n+2=(k+2)*m
  rw [← row_weight k m hm,← hk,hs]

def toDivisor (x : UniqueFull (n+1)) : ↥(n+2).properDivisors := by
  refine ⟨largest x,?_⟩
  obtain ⟨hm,k,_,hw⟩ := factor x
  refine Nat.mem_properDivisors.mpr ⟨⟨k+2,hw.trans (mul_comm _ _)⟩,?_⟩
  rw [hw,add_mul]
  omega

theorem divisor_inj : Function.Injective (toDivisor (n:=n)) := by
  intro x y he
  have h : largest x = largest y := congrArg Subtype.val he
  obtain ⟨hm,k,hk,hx⟩ := factor x
  obtain ⟨_,r,hr,hy⟩ := factor y
  rw [← h] at hy hr
  have := Nat.mul_right_cancel hm (hx.symm.trans hy)
  apply Subtype.ext
  apply Subtype.ext
  rw [hk,hr,show k=r by omega]

theorem row_info (hm : 0 < m) (k : ℕ) :
    Weak (row m (k+1)) ∧ Pos (row m (k+1)) ∧ Cover (row m (k+1)) := by
  have hw : Weak (row m (k+1)) := by
    refine pairwise_append.mpr ⟨pairwise_replicate.mpr (.inr le_rfl),
      pairwise_replicate.mpr (.inr le_rfl),?_⟩
    intro x hx y hy
    rw [(mem_replicate.mp hx).2,(mem_replicate.mp hy).2]
    exact hm
  have hp : Pos (row m (k+1)) := by
    intro x hx
    rcases mem_append.mp hx with h|h
    · rwa [(mem_replicate.mp h).2]
    · rw [(mem_replicate.mp h).2]
      omega
  refine ⟨hw,hp,intervals _ ?_⟩
  intro x hx
  have := (mem_replicate.mp hx).2
  omega

theorem divisor_onto : Function.Surjective (toDivisor (n:=n)) := by
  rintro ⟨m,h⟩
  obtain ⟨⟨s,hs⟩,hl⟩ := Nat.mem_properDivisors.mp h
  have hm : 0 < m := by
    by_contra! he
    rw [show m=0 by omega,zero_mul] at hs
    omega
  have ht : 2 ≤ s := by
    have : m*1 < m*s := by rw [mul_one,← hs]; exact hl
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨k,hk⟩ : ∃ k, s=k+2 := ⟨s-2,by omega⟩
  have hw : (row m (k+1)).sum = n+1 := by
    have hw' := row_weight k m hm
    rw [hk,mul_comm] at hs
    omega
  obtain ⟨hw₁,hp,hc⟩ := row_info hm k
  refine ⟨⟨⟨row m (k+1),hw₁,hp,hw,hc⟩,unique_row hm _⟩,Subtype.ext ?_⟩
  change (row m (k+1)).headD 0 = m
  rw [row,replicate_succ,cons_append,headD_cons]

theorem A325765 (n : ℕ) :
    Nat.card (UniqueFull (n+1)) = (n+2).properDivisors.card := by
  let e := Equiv.ofBijective (toDivisor (n:=n)) ⟨divisor_inj,divisor_onto⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

#print axioms reverse_iff
#print axioms criterion
#print axioms bijection
#print axioms preserve
#print axioms A325763
#print axioms by_largest
#print axioms empty
#print axioms row_shape
#print axioms A325765

end IntervalPartitions
end
