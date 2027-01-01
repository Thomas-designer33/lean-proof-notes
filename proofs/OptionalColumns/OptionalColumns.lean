/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A318301 and A005321. The auxiliary parameter is the number of
  optional columns in a binary upper triangular matrix.
-/
module
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace OptionalColumns
open Finset

abbrev Row := Finset ℕ
abbrev Board := List Row

def options (s : Row) : Set Row := ↑(s.powerset.erase ∅)

theorem option_iff {s b : Row} : b ∈ options s ↔ b ≠ ∅ ∧ b ⊆ s := by
  simp [options,and_comm]

theorem opt_remove {s b : Row} {x : ℕ} (h : x ∉ s) :
    b ∈ options s ↔ b ∈ options (insert x s) ∧ x ∉ b := by
  simp only [option_iff]
  constructor
  · exact fun ⟨h0,hb⟩ => ⟨⟨h0,hb.trans (subset_insert x s)⟩,fun he => h (hb he)⟩
  · rintro ⟨⟨h0,hb⟩,hn⟩
    refine ⟨h0,fun i hi => ?_⟩
    exact (mem_insert.mp (hb hi)).resolve_left (fun he => hn (he ▸ hi))

def uses (x : ℕ) (l : Board) := ∃ b ∈ l, x ∈ b

theorem uses_cons (x : ℕ) (b : Row) (l : Board) :
    uses x (b::l) ↔ x ∈ b ∨ uses x l := by
  simp only [uses,List.mem_cons]
  constructor
  · rintro ⟨c,h,hc⟩
    rcases h with rfl|hl
    · exact Or.inl hc
    · exact Or.inr ⟨_,hl,hc⟩
  · rintro (h|⟨c,hl,hc⟩)
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr hl,hc⟩

/-- Rows in decreasing index order. Row i is a nonempty subset of the
columns i through n-1 together with any optional labels in s. -/
def shape : ℕ → Row → Board → Prop
  | 0, _, l => l = []
  | _+1, _, [] => False
  | n+1, s, b::l => b ∈ options (insert n s) ∧ shape n (insert n s) l

def boards (n : ℕ) (s : Row) : Set Board :=
  {l | shape n s l ∧ ∀ j < n, uses j l}

theorem erase_label {n x : ℕ} {s : Row} (hx : n ≤ x) (hs : x ∉ s) (l : Board) :
    shape n s l ↔ shape n (insert x s) l ∧ ¬ uses x l := by
  induction n generalizing s l with
  | zero =>
    simp only [shape]
    exact ⟨fun he => ⟨he,by rw [he]; simp [uses]⟩,And.left⟩
  | succ n ih =>
    cases l with
    | nil => simp [shape]
    | cons b l =>
      have hh : x ∉ insert n s := by simp [hs,show x ≠ n by omega]
      rw [shape,shape,insert_comm n x,uses_cons,opt_remove hh,ih (by omega) hh]
      tauto

theorem remove (n : ℕ) (s : Row) (h : n ∉ s) (l : Board) :
    l ∈ boards n s ↔ l ∈ boards n (insert n s) ∧ ¬ uses n l := by
  simp only [boards,Set.mem_ofPred_eq,erase_label le_rfl h]
  tauto

def join (p : Row × Board) : Board := p.1 :: p.2

def extend (n : ℕ) (s : Row) := join '' (options s ×ˢ boards n s)

theorem extend_cons (n : ℕ) (s b : Row) (l : Board) :
    b::l ∈ extend n s ↔ b ∈ options s ∧ l ∈ boards n s := by
  constructor
  · rintro ⟨⟨c,t⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact h
  · exact fun h => ⟨(b,l),h,rfl⟩

theorem avoid (n : ℕ) (s : Row) (h : n ∉ s) (l : Board) :
    l ∈ extend n s ↔ l ∈ extend n (insert n s) ∧ ¬ uses n l := by
  cases l with
  | nil => simp [extend,join]
  | cons b l =>
    rw [extend_cons,extend_cons,opt_remove h,remove n s h,uses_cons]
    tauto

theorem decomposition (n : ℕ) (s : Row) (hs : ∀ j ∈ s, n+1 ≤ j) :
    boards (n+1) s = extend n (insert n s) \ extend n s := by
  have hn : n ∉ s := fun h => by have := hs n h; omega
  ext l
  rw [Set.mem_sdiff,avoid n s hn]
  cases l with
  | nil => simp [boards,shape,extend,join]
  | cons b l =>
    rw [extend_cons]
    constructor
    · rintro ⟨⟨hb,hl⟩,hc⟩
      have hu : uses n (b::l) := hc n (by omega)
      refine ⟨⟨hb,hl,?_⟩,fun h => h.2 hu⟩
      intro j hj
      have hnb : j ∉ b := by
        intro h
        rcases mem_insert.mp ((option_iff.mp hb).2 h) with e|e
        · omega
        · have := hs j e; omega
      exact ((uses_cons _ _ _).mp (hc j (by omega))).resolve_left hnb
    · rintro ⟨h,hn'⟩
      refine ⟨⟨h.1,h.2.1⟩,?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|rfl
      · exact (uses_cons _ _ _).mpr (.inr (h.2.2 j hj'))
      · exact by_contra fun hne => hn' ⟨h,hne⟩


def ways (r : ℕ) : ℤ := 2^r - 1

def F : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n+1, r => ways (r+1)*F n (r+1) - ways r*F n r

theorem opt_count (s : Row) : ((options s).ncard : ℤ) = ways s.card := by
  rw [options,Set.ncard_coe_finset,card_erase_of_mem (by simp),card_powerset,
      Nat.cast_sub (by exact Nat.one_le_pow _ _ (by norm_num))]
  simp [ways]

theorem finite_extend {n : ℕ} {s : Row} (h : (boards n s).Finite) :
    (extend n s).Finite := by
  have ho : (options s).Finite := Finset.finite_toSet _
  exact (ho.prod h).image _

theorem count_extend (n : ℕ) (s : Row) :
    ((extend n s).ncard : ℤ) = ways s.card * (boards n s).ncard := by
  have hj : Function.Injective join := by
    rintro ⟨b,l⟩ ⟨c,t⟩ he
    exact Prod.ext (List.cons.inj he).1 (List.cons.inj he).2
  rw [extend,Set.ncard_image_of_injective _ hj,Set.ncard_prod,Nat.cast_mul,opt_count]

/-- Nonempty binary rows with all ordinary columns covered. The number
of boards depends on the optional labels only through their count. -/
theorem count (n : ℕ) (s : Row) (hs : ∀ j ∈ s, n ≤ j) :
    (boards n s).Finite ∧ ((boards n s).ncard : ℤ) = F n s.card := by
  induction n generalizing s with
  | zero =>
    have h : boards 0 s = {[]} := by ext l; simp [boards,shape]
    simp [h,F]
  | succ n ih =>
    have hn : n ∉ s := fun h => by have := hs n h; omega
    have hl : ∀ j ∈ insert n s, n ≤ j := by
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact le_rfl
      · exact (Nat.le_succ n).trans (hs j h)
    obtain ⟨hf,he⟩ := ih _ hl
    have hfull := finite_extend hf
    have hsub : extend n s ⊆ extend n (insert n s) :=
      fun l h => ((avoid n s hn l).mp h).1
    have ho := (ih s (fun j h => (Nat.le_succ n).trans (hs j h))).2
    rw [decomposition n s hs]
    refine ⟨hfull.subset Set.sdiff_subset,?_⟩
    have h := Set.ncard_sdiff_add_ncard_of_subset hsub hfull
    have hz := congrArg (fun x : ℕ => (x:ℤ)) h
    rw [Nat.cast_add,count_extend n s,count_extend n (insert n s),he,ho,card_insert_of_notMem hn]
      at hz
    rw [F]
    exact eq_sub_of_add_eq hz

/-- Column zero is the matrix count. Moving to the next column
applies the same first-order difference as in A318301. -/
def aux : ℕ → ℕ → ℕ → ℤ
  | n, 0, r => F n r
  | n, k+1, r => 2*aux n k r - aux (n-1) k r

theorem col_step (n k r : ℕ) (h : k ≤ n) :
    aux (n+1) k r = ways (r+1)*aux n k (r+1) - ways r*aux n k r := by
  induction k generalizing n with
  | zero => rw [aux,aux,aux,F]
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [aux,Nat.succ_sub_one]
    rw [ih (m+1) (by omega),ih m (by omega)]
    ring

theorem diag_step (n r : ℕ) : aux (n+1) (n+1) r =
    ways (r+1)*(2*aux n n (r+1) - aux n n r) := by
  rw [aux,Nat.add_sub_cancel,col_step n n r le_rfl]
  unfold ways
  rw [pow_succ]
  ring

/-- Shift the optional column count once. This identity avoids division
and holds on every positive diagonal. -/
theorem shift (n r : ℕ) :
    (2:ℤ)^(r+1) * aux (n+1) (n+1) r = ways (r+1) * F (n+1) (r+1) := by
  induction n generalizing r with
  | zero =>
    rw [diag_step,aux,aux,F,F,F,F,F]
    simp only [ways,pow_succ]
    ring
  | succ n ih =>
    rw [diag_step,F]
    calc
      _ = ways (r+1)*((2:ℤ)^(r+1+1)*aux (n+1) (n+1) (r+1) -
          (2:ℤ)^(r+1)*aux (n+1) (n+1) r) := by rw [pow_succ _ (r+1)]; ring
      _ = _ := by rw [ih (r+1),ih r]

def model (n k : ℕ) := aux n k 0

theorem edge (n : ℕ) : model (n+2) 0 = 2*model (n+1) (n+1) := by
  have h := shift n 0
  rw [model,aux,F,model]
  norm_num [ways] at h ⊢
  exact h.symm

/-- The original two sums, including the right endpoint with empty suffix. -/
def Triangle (T : ℕ → ℕ → ℤ) : Prop :=
  T 0 0 = 1 ∧ ∀ n k, k ≤ n+1 →
    T (n+1) k = (∑ i ∈ range k, T (n+1) i) + ∑ i ∈ Ico k (n+1), T n i

variable {T : ℕ → ℕ → ℤ}

theorem column_rule (h : Triangle T) (n k : ℕ) (hk : k ≤ n) :
    T (n+1) (k+1) = 2*T (n+1) k - T n k := by
  have ha := h.2 n k (by omega)
  have hb := h.2 n (k+1) (by omega)
  rw [sum_Ico_eq_sub _ (by omega)] at ha
  rw [sum_Ico_eq_sub _ (by omega),sum_range_succ _ k,sum_range_succ _ k] at hb
  linarith only [ha,hb]

theorem edge_rule (h : Triangle T) (n : ℕ) :
    T (n+2) 0 = 2*T (n+1) (n+1) := by
  have ha := h.2 n (n+1) le_rfl
  simp at ha
  have hb := h.2 (n+1) 0 (Nat.zero_le _)
  rw [sum_Ico_eq_sub _ (Nat.zero_le _),sum_range_zero,sum_range_zero,sub_zero,zero_add,
    sum_range_succ] at hb
  linarith only [ha,hb]

theorem model_step (n k : ℕ) :
    model (n+1) (k+1) = 2*model (n+1) k - model n k := by
  unfold model
  rw [aux,Nat.add_sub_cancel]

theorem agrees (h : Triangle T) (n k : ℕ) (hk : k ≤ n) : T n k = model n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact h.1
  | succ n ih =>
    induction k with
    | zero =>
      cases n with
      | zero =>
        have ht := h.2 0 0 (Nat.zero_le _)
        simpa [h.1,model,aux,F,ways] using ht
      | succ n =>
        rw [edge_rule h,edge,ih _ le_rfl]
    | succ k ik =>
      rw [column_rule h n k (by omega),model_step,ik (by omega),ih k (by omega)]

theorem sums_of_head (n : ℕ)
    (head : model (n+1) 0 = ∑ i ∈ range (n+1), model n i)
    (k : ℕ) (hk : k ≤ n+1) :
    model (n+1) k = (∑ i ∈ range k, model (n+1) i) + ∑ i ∈ Ico k (n+1), model n i := by
  induction k with
  | zero =>
    rw [sum_Ico_eq_sub _ (Nat.zero_le _),sum_range_zero,sum_range_zero,sub_zero,zero_add]
    exact head
  | succ k ik =>
    specialize ik (by omega)
    rw [sum_Ico_eq_sub _ (by omega)] at ik
    rw [model_step,sum_Ico_eq_sub _ (by omega),sum_range_succ _ k,sum_range_succ _ k]
    linarith only [ik]

theorem triangle_model : Triangle model := by
  refine ⟨rfl,?_⟩
  intro n
  induction n with
  | zero =>
    apply sums_of_head
    norm_num [model,aux,F,ways]
  | succ n ih =>
    apply sums_of_head
    have ha := ih (n+1) le_rfl
    simp at ha
    rw [edge,sum_range_succ,← ha,two_mul]

theorem A318301 (h : Triangle T) (n : ℕ) :
    T n 0 = ((boards n ∅).ncard : ℤ) := by
  rw [agrees h n 0 (Nat.zero_le _),(count n ∅ (by simp)).2]
  simp [model,aux]

#print axioms decomposition
#print axioms count
#print axioms col_step
#print axioms diag_step
#print axioms shift
#print axioms edge
#print axioms agrees
#print axioms triangle_model
#print axioms A318301

end OptionalColumns
end
