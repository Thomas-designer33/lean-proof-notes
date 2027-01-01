/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Neal Gersh Tolunsky's inclusive mex sequence A361172.
  The columns of the rows cycle through disjoint triangular intervals.
  The window between returns to a column contains every smaller value
  needed for the next column, but misses the new value itself.
-/
module
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace MexRows

open Finset

/-- Positions and row/column indices are zero-based. Values are positive. -/
def Mex (a : ℕ → ℕ) (s p x : ℕ) : Prop :=
  0 < x ∧ (∀ i, s ≤ i → i ≤ p → a i ≠ x) ∧
    ∀ y, 0 < y → y < x → ∃ i, s ≤ i ∧ i ≤ p ∧ a i = y

def Fresh (a : ℕ → ℕ) (p : ℕ) := ∀ i, i < p → a i ≠ a p

def Last (a : ℕ → ℕ) (s p : ℕ) :=
  s < p ∧ a s = a p ∧ ∀ i, s < i → i < p → a i ≠ a p

def Rule (a : ℕ → ℕ) :=
  a 0 = 1 ∧ ∀ p, (Fresh a p → a (p+1) = 1) ∧
    ∀ s, Last a s p → Mex a s p (a (p+1))

def tri : ℕ → ℕ
  | 0 => 0
  | k+1 => tri k + (k+1)

theorem tri_inc : StrictMono tri :=
  strictMono_nat_of_lt_succ fun k => by rw [tri]; omega

/-- Locate the unique interval bounded by consecutive cuts. -/
theorem interval {f : ℕ → ℕ} (hf : StrictMono f) (h₀ : f 0 = 0) (n : ℕ) :
    ∃ k, f k ≤ n ∧ n < f (k+1) := by
  have hid (t : ℕ) : t ≤ f t := by
    induction t with
    | zero => omega
    | succ t ih => exact ih.trans_lt (hf (Nat.lt_succ_self t))
  have hb : ∃ j, n < f (j+1) := ⟨n, hid (n+1)⟩
  refine ⟨Nat.find hb,?_,Nat.find_spec hb⟩
  by_cases hx : Nat.find hb = 0
  · rw [hx,h₀]; omega
  · have h := Nat.find_min hb (show Nat.find hb-1 < Nat.find hb by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hb)] at h
    exact le_of_not_gt h

noncomputable section

def col (n : ℕ) := (interval tri_inc rfl n).choose

theorem band (n : ℕ) : tri (col n) ≤ n ∧ n < tri (col n+1) :=
  (interval tri_inc rfl n).choose_spec

theorem active {k n : ℕ} : tri k ≤ n ↔ k ≤ col n := by
  have h := band n
  constructor
  · intro hk
    have := tri_inc.lt_iff_lt.mp (hk.trans_lt h.2)
    omega
  · exact fun hk => (tri_inc.monotone hk).trans h.1

/-- Row n ends at the one-based partial sum S(n+1). -/
def S (n : ℕ) := ∑ i ∈ range n, (col i+1)

theorem next (n : ℕ) : S (n+1) = S n + (col n+1) := by
  unfold S
  rw [sum_range_succ]

theorem origin : S 0 = 0 := by simp [S]

theorem rows : StrictMono S :=
  strictMono_nat_of_lt_succ fun n => by rw [next]; omega

def row (p : ℕ) := (interval rows origin p).choose

private theorem bounds (p : ℕ) : S (row p) ≤ p ∧ p < S (row p+1) :=
  (interval rows origin p).choose_spec

private theorem position (p : ℕ) : ∃ n k, tri k ≤ n ∧ S n+k = p := by
  have h := bounds p
  rw [next] at h
  exact ⟨row p,p-S (row p),active.mpr (by omega),by omega⟩

private theorem below {n k m : ℕ} (hk : tri k ≤ n) (hn : n < m) :
    S n+k < S m := by
  have h := rows.monotone (show n+1 ≤ m by omega)
  rw [next] at h
  have := active.mp hk
  omega

private theorem order {n k m l : ℕ} (hl : tri l ≤ m) (h : S n+k ≤ S m+l) :
    n ≤ m := by
  by_contra! ht
  have := below hl ht
  omega

/-- Column k cycles through the positive interval from T_k+1 to T_(k+1). -/
def cell (n k : ℕ) := tri k + (n-tri k)%(k+1)+1

def seq (p : ℕ) := cell (row p) (p-S (row p))

theorem entry {n k : ℕ} (hk : tri k ≤ n) : seq (S n+k) = cell n k := by
  obtain ⟨hl,hr⟩ := bounds (S n+k)
  have h₁ : row (S n+k) ≤ n := order hk (by simpa using hl : S (row (S n+k))+0 ≤ S n+k)
  have h₂ : S n < S (row (S n+k)+1) := by omega
  have h₃ := rows.lt_iff_lt.mp h₂
  unfold seq
  rw [show row (S n+k) = n by omega, Nat.add_sub_cancel_left]

private theorem value (n k : ℕ) : tri k < cell n k ∧ cell n k ≤ tri (k+1) := by
  unfold cell
  have := Nat.mod_lt (n-tri k) (by omega : 0 < k+1)
  rw [tri]
  omega

private theorem lower {k n : ℕ} (hk : tri k ≤ n) : cell n k ≤ n+1 := by
  have := Nat.mod_le (n-tri k) (k+1)
  unfold cell
  omega

theorem finalCell (n : ℕ) : cell n (col n) = n+1 := by
  obtain ⟨hl,hr⟩ := band n
  rw [tri] at hr
  unfold cell
  rw [Nat.mod_eq_of_lt (by omega)]
  omega


private theorem sameColumn {n k m l : ℕ} (h : cell n k = cell m l) : k = l := by
  obtain ⟨a,b⟩ := value n k
  obtain ⟨c,d⟩ := value m l
  have h₁ := tri_inc.lt_iff_lt.mp (a.trans_le (h.symm ▸ d : cell n k ≤ tri (l+1)))
  have h₂ := tri_inc.lt_iff_lt.mp (c.trans_le (h ▸ b : cell m l ≤ tri (k+1)))
  omega

/-- The row number is one less than the entry, plus whole column periods. -/
private theorem multiple {n k : ℕ} (hk : tri k ≤ n) :
    ∃ t, n+1 = cell n k + (k+1)*t := by
  refine ⟨(n-tri k)/(k+1),?_⟩
  have := Nat.mod_add_div (n-tri k) (k+1)
  unfold cell
  omega

private theorem spaced {m n k : ℕ} (hm : tri k ≤ m) (hn : tri k ≤ n) (hlt : m < n)
    (he : cell m k = cell n k) : m+(k+1) ≤ n := by
  obtain ⟨i,hi⟩ := multiple hm
  obtain ⟨j,hj⟩ := multiple hn
  have h : i < j := by
    by_contra! h
    have := Nat.mul_le_mul_left (k+1) h
    omega
  have := Nat.mul_le_mul_left (k+1) (show i+1 ≤ j from h)
  rw [Nat.mul_add,mul_one] at this
  omega

theorem period {k m : ℕ} (hm : tri k ≤ m) :
    cell (m+(k+1)) k = cell m k := by
  unfold cell
  rw [show m+(k+1)-tri k = (m-tri k)+(k+1) by omega,Nat.add_mod_right]

/-- The final cell of each row is new. -/
theorem first (n : ℕ) : seq (S n+col n) = n+1 ∧ Fresh seq (S n+col n) := by
  have he := (entry (band n).1).trans (finalCell n)
  refine ⟨he,?_⟩
  intro p hp h
  obtain ⟨m,j,hj,rfl⟩ := position p
  rw [entry hj,he] at h
  have hl := lower hj
  have hu := order (band n).1 hp.le
  have hm : m = n := by omega
  subst m
  have := sameColumn (h.trans (finalCell n).symm)
  omega

/-- Column k returns after exactly k+1 rows. -/
theorem returnTo {m k : ℕ} (hm : tri k ≤ m) :
    Last seq (S m+k) (S (m+(k+1))+k) := by
  have hn : tri k ≤ m+(k+1) := by omega
  have hs := rows (show m < m+(k+1) by omega)
  refine ⟨by omega,by rw [entry hm,entry hn,period hm],?_⟩
  intro p h₁ h₂ h
  obtain ⟨u,j,hj,rfl⟩ := position p
  rw [entry hj,entry hn] at h
  obtain rfl := sameColumn h
  have hl := order hj h₁.le
  have hu := order hn h₂.le
  have lt : u < m+(j+1) := by
    by_contra! he
    rw [show u = m+(j+1) by omega] at h₂
    omega
  have := spaced hj hn lt h
  have he : u = m := by omega
  rw [he] at h₁
  omega

/-- The last row below n carrying x+1 in its column. -/
private theorem recent {x n : ℕ} (hx : x < n) :
    ∃ m, tri (col x) ≤ m ∧ m < n ∧ n ≤ m+(col x+1) ∧ cell m (col x) = x+1 := by
  let d := col x+1
  let t := (n-1-x)/d
  have hp : 0 < d := by unfold d; omega
  have hq : d*t ≤ n-1-x := Nat.mul_div_le _ _
  have hr : n-1-x < (t+1)*d := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  rw [Nat.add_mul,one_mul,Nat.mul_comm t d] at hr
  obtain ⟨ha,hb⟩ := band x
  rw [tri] at hb
  refine ⟨x+d*t,by omega,by omega,show n ≤ x+d*t+d by omega,?_⟩
  unfold cell
  rw [show x+d*t-tri (col x) = x-tri (col x)+d*t by omega]
  change tri (col x)+(x-tri (col x)+d*t)%d+1 = x+1
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold d; omega)]
  omega

/-- Between two visits to column k the next column misses exactly the
desired candidate among the positive integers up to that candidate. -/
theorem window {s k : ℕ} (hs : tri k ≤ s) :
    Mex seq (S s+k) (S (s+(k+1))+k) (cell (s+(k+1)) (k+1)) := by
  let n := s+(k+1)
  have hn : tri (k+1) ≤ n := by rw [tri]; unfold n; omega
  have hd : tri k ≤ n := by unfold n; omega
  have hv := value n (k+1)
  change Mex seq (S s+k) (S n+k) (cell n (k+1))
  refine ⟨by omega,?_,?_⟩
  · intro p hlo hhi he
    obtain ⟨u,j,hj,rfl⟩ := position p
    have hu₁ := order hj hlo
    have hu₂ := order hd hhi
    rw [entry hj] at he
    have eq := sameColumn he
    subst j
    have hu : u < n := by
      by_contra! h
      rw [show u = n by omega] at hhi
      omega
    have := spaced hj hn hu he
    unfold n at *
    omega
  · rintro (_|x) hx hlt
    · omega
    have hu := lower hn
    have hx₀ : x < n := by omega
    have hc : col x ≤ k+1 := by
      have := tri_inc.lt_iff_lt.mp ((band x).1.trans_lt
        (show x < tri (k+1+1) by omega))
      omega
    obtain ⟨m,hm,hltm,hgap,he⟩ := recent hx₀
    refine ⟨S m+col x,?_,?_,(entry hm).trans he⟩
    · by_cases hl : s < m
      · have := below hs hl
        omega
      by_cases heq : s = m
      · have : k ≤ col x := by unfold n at hgap; omega
        rw [heq]
        omega
      have hj : col x = k+1 := by unfold n at hgap; omega
      have hn' : n = m+(col x+1) := by unfold n at *; omega
      rw [← hj,hn',period hm,he] at hlt
      omega
    · have := below hm hltm
      omega

private theorem step (p : ℕ) :
    (Fresh seq p ∧ seq (p+1) = 1) ∨
      ∃ s, Last seq s p ∧ Mex seq s p (seq (p+1)) := by
  obtain ⟨n,k,hk,rfl⟩ := position p
  rcases (active.mp hk).eq_or_lt with he|hlt
  · subst k
    refine Or.inl ⟨(first n).2,?_⟩
    rw [add_assoc,← next]
    have h₀ : tri 0 ≤ n+1 := by rw [tri]; omega
    simpa [cell,tri,Nat.mod_one] using entry h₀
  · have hn := active.mpr (show k+1 ≤ col n from hlt)
    rw [tri] at hn
    let s := n-(k+1)
    have hs : tri k ≤ s := by unfold s; omega
    have h : n = s+(k+1) := by unfold s; omega
    refine Or.inr ⟨S s+k,?_,?_⟩
    · rw [h]
      exact returnTo hs
    · rw [add_assoc,entry (active.mpr hlt),h]
      exact window hs

private theorem initial : seq 0 = 1 := by
  have h₀ : tri 0 ≤ 0 := by rw [tri]
  simpa [origin,cell,tri] using entry h₀

theorem satisfies : Rule seq := by
  refine ⟨initial,fun p => ?_⟩
  rcases step p with ⟨hf,he⟩|⟨s,hl,hm⟩
  · exact ⟨fun _ => he,fun i hi => (hf i hi.1 hi.2.1).elim⟩
  · refine ⟨fun hf => (hf s hl.1 hl.2.1).elim,?_⟩
    intro i hi
    rcases lt_trichotomy i s with h|h|h
    · exact (hi.2.2 s h hl.1 hl.2.1).elim
    · rwa [h]
    · exact (hl.2.2 i h hi.1 hi.2.1).elim

/-- At a given prefix the inclusive mex, or the fresh reset, is forced. -/
theorem unique {a : ℕ → ℕ} (ha : Rule a) : a = seq := by
  funext p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    cases p with
    | zero => exact ha.1.trans initial.symm
    | succ p =>
      have eq (i : ℕ) (hi : i ≤ p) : a i = seq i := ih i (by omega)
      rcases step p with ⟨hf,h₁⟩|⟨s,hl,hm⟩
      · rw [h₁]
        apply (ha.2 p).1
        intro i hi
        rw [eq i hi.le,eq p le_rfl]
        exact hf i hi
      have hl' : Last a s p := by
        refine ⟨hl.1,?_,?_⟩
        · rw [eq s hl.1.le,eq p le_rfl,hl.2.1]
        · intro i hlo hhi
          rw [eq i hhi.le,eq p le_rfl]
          exact hl.2.2 i hlo hhi
      have hx := (ha.2 p).2 s hl'
      rcases lt_trichotomy (a (p+1)) (seq (p+1)) with h|h|h
      · obtain ⟨i,hlo,hhi,he⟩ := hm.2.2 _ hx.1 h
        exact (hx.2.1 i hlo hhi ((eq i hhi).trans he)).elim
      · exact h
      · obtain ⟨i,hlo,hhi,he⟩ := hx.2.2 _ hm.1 h
        exact (hm.2.1 i hlo hhi ((eq i hhi).symm.trans he)).elim

/-- A002024 at index n+1 is col n + 1. -/
theorem repeats (n k : ℕ) : col n = k ↔ tri k ≤ n ∧ n < tri (k+1) := by
  constructor
  · rintro rfl
    exact band n
  · rintro ⟨hl,hr⟩
    have h := active.mp hl
    have := tri_inc.lt_iff_lt.mp ((band n).1.trans_lt hr)
    omega

theorem firstIndex {a : ℕ → ℕ} (ha : Rule a) (n : ℕ) :
    a (S (n+1)-1) = n+1 ∧ ∀ i, i+1 < S (n+1) → a i ≠ n+1 := by
  rw [unique ha,next,show S n + (col n+1)-1 = S n+col n by omega]
  have h := first n
  exact ⟨h.1,fun i hi he => h.2 i (by omega) (he.trans h.1.symm)⟩

/-- All positions, including every return. -/
theorem occurrences {a : ℕ → ℕ} (ha : Rule a) (x p : ℕ) :
    a p = x+1 ↔ ∃ t, p = S (x+(col x+1)*t)+col x := by
  rw [unique ha]
  constructor
  · intro h
    obtain ⟨n,k,hk,rfl⟩ := position p
    rw [entry hk] at h
    have he := sameColumn (h.trans (finalCell x).symm)
    subst k
    obtain ⟨t,ht⟩ := multiple hk
    exact ⟨t,by rw [show n = x+(col x+1)*t by omega]⟩
  · rintro ⟨t,rfl⟩
    have ht (i : ℕ) : tri (col x) ≤ x+(col x+1)*i := (band x).1.trans (by omega)
    rw [entry (ht t)]
    induction t with
    | zero => simpa using finalCell x
    | succ t ih =>
      rw [Nat.mul_succ,← add_assoc,period (ht t)]
      exact ih

private theorem inBlock (k r : ℕ) (hr : r ≤ k+1) :
    S (tri k + r) = S (tri k) + (k+1)*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hv : col (tri k+r) = k := (repeats _ _).mpr ⟨by omega,by rw [tri]; omega⟩
    rw [← add_assoc,next,hv,ih (by omega),Nat.mul_succ,add_assoc]

private theorem boundary (k : ℕ) : 6*S (tri k) = k*(k+1)*(2*k+1) := by
  induction k with
  | zero => simp [tri,origin]
  | succ k ih =>
    rw [tri,inBlock k (k+1) le_rfl,Nat.mul_add,ih]
    ring

theorem closed (k r : ℕ) (hr : r ≤ k+1) :
    6*S (tri k+r) = k*(k+1)*(2*k+1)+6*(k+1)*r := by
  rw [inBlock k r hr,Nat.mul_add,boundary]
  ring

#print axioms satisfies
#print axioms unique
#print axioms entry
#print axioms repeats
#print axioms firstIndex
#print axioms occurrences
#print axioms closed

theorem triangular (k : ℕ) : 2*tri k = k*(k+1) := by
  induction k with
  | zero => simp [tri]
  | succ k ih =>
    rw [tri,Nat.mul_add,ih]
    ring

theorem increasing {a : ℕ → ℕ} (ha : Rule a) (n : ℕ) {k j : ℕ}
    (h : k < j) (hj : tri j ≤ n) : a (S n+k) < a (S n+j) := by
  rw [unique ha,entry ((tri_inc h).le.trans hj),entry hj]
  exact (value n k).2.trans_lt ((tri_inc.monotone h).trans_lt (value n j).1)

#print axioms triangular
#print axioms increasing

end
end MexRows
end
