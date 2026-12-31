/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A common stopping-time theorem for reciprocal Fibonacci and middle-binomial sums.
  A248178 and A248182, Clark Kimberling. Index i of u stands for h = i+1.
-/
module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace TailStride
open Filter
noncomputable section

structure Scale (d : ℕ → ℕ) : Prop where
  first : d 0 = 1
  pos : ∀ i, 0 < d i
  slow : ∀ i, d (i+1) ≤ 2 * d i
  fast : ∀ i, 2 * d i ≤ d (i+2)

variable {d : ℕ → ℕ}
def u (d : ℕ → ℕ) (i : ℕ) : ℝ := 1 / d i
def rem (d : ℕ → ℕ) (k : ℕ) := ∑' i, u d (i+k)

theorem slow (h : Scale d) (i : ℕ) : u d i ≤ 2 * u d (i+1) := by
  have x : (0:ℝ) < d i := by exact_mod_cast h.pos i
  have y : (0:ℝ) < d (i+1) := by exact_mod_cast h.pos _
  unfold u
  field_simp
  rw [mul_comm]
  exact_mod_cast h.slow i

theorem fast (h : Scale d) (i : ℕ) : 2 * u d (i+2) ≤ u d i := by
  have x : (0:ℝ) < d i := by exact_mod_cast h.pos i
  have y : (0:ℝ) < d (i+2) := by exact_mod_cast h.pos _
  unfold u
  field_simp
  exact_mod_cast h.fast i

theorem conv (h : Scale d) : Summable (u d) := by
  have sub (j : ℕ) : Summable (fun i : ℕ => u d (2*i+j)) := by
    apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
    apply Eventually.of_forall
    intro i
    have un (m : ℕ) : 0 ≤ u d m := by unfold u; positivity
    rw [Real.norm_of_nonneg (un _), Real.norm_of_nonneg (un _),
      show 2*(i+1)+j = 2*i+j+2 by omega]
    linarith [fast h (2*i+j)]
  exact Summable.even_add_odd (sub 0) (sub 1)

theorem shifted (h : Scale d) (k : ℕ) : Summable (fun i => u d (i+k)) :=
  (summable_nat_add_iff k).mpr (conv h)

theorem remainder (h : Scale d) (k : ℕ) :
    (∑' i, u d i) - ∑ i ∈ Finset.range k, u d i = rem d k := by
  exact sub_eq_of_eq_add' ((conv h).sum_add_tsum_nat_add k).symm

theorem step (h : Scale d) (k : ℕ) : rem d k = u d k + rem d (k+1) := by
  unfold rem
  rw [(shifted h k).tsum_eq_zero_add, zero_add]
  simp only [Nat.add_right_comm _ 1 k, Nat.add_assoc]

theorem halving (h : Scale d) (k : ℕ) :
    rem d k ≤ 2 * rem d (k+1) ∧ 2 * rem d (k+2) ≤ rem d k := by
  unfold rem
  rw [← tsum_mul_left, ← tsum_mul_left]
  constructor
  · apply (shifted h k).tsum_le_tsum _ ((shifted h (k+1)).mul_left 2)
    intro i
    simpa only [Nat.add_assoc] using slow h (i+k)
  · apply ((shifted h (k+2)).mul_left 2).tsum_le_tsum _ (shifted h k)
    intro i
    simpa only [Nat.add_assoc] using fast h (i+k)

theorem bracket (h : Scale d) (k : ℕ) :
    2 * u d k ≤ rem d k ∧ rem d k ≤ 2 * (u d k + u d (k+1)) := by
  obtain ⟨a,b⟩ := halving h k
  constructor <;> linarith [step h k, step h (k+1)]

def eps (n : ℕ) : ℝ := (1/2 : ℝ)^n
theorem exists_hit (d : ℕ → ℕ) (n : ℕ) : ∃ k, rem d k < eps n :=
  ((tendsto_sum_nat_add (u d)).eventually (gt_mem_nhds (show 0 < eps n by
    unfold eps; positivity))).exists

def hit (d : ℕ → ℕ) (n : ℕ) : ℕ := Nat.find (exists_hit d n)

theorem stride (h : Scale d) (n : ℕ) :
    hit d (n+1) = hit d n + 1 ∨ hit d (n+1) = hit d n + 2 := by
  have he : eps n = 2 * eps (n+1) := by unfold eps; rw [pow_succ]; ring
  have a : rem d (hit d n) < eps n := Nat.find_spec (exists_hit d n)
  have b : rem d (hit d (n+1)) < eps (n+1) := Nat.find_spec (exists_hit d (n+1))
  have c : hit d (n+1) ≤ hit d n + 2 := by
    apply Nat.find_min' (exists_hit d (n+1))
    linarith [(halving h (hit d n)).2]
  have pos : hit d (n+1) ≠ 0 := by
    intro hz
    rw [hz] at b
    have low := (bracket h 0).1
    have up : eps (n+1) ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    norm_num [u,h.first] at low
    linarith
  let m := hit d (n+1) - 1
  have hm : m + 1 = hit d (n+1) := by unfold m; omega
  have aux := (halving h m).1
  rw [hm] at aux
  have past : hit d n ≤ m := by
    apply Nat.find_min' (exists_hit d n)
    linarith
  omega

def fibD (i : ℕ) := Nat.fib (i+1)
def mid (i : ℕ) := (i+1).choose ((i+1)/2)

theorem fibScale : Scale fibD where
  first := rfl
  pos i := Nat.fib_pos.mpr (by omega)
  slow i := by
    unfold fibD
    rw [Nat.fib_add_two (n := i)]
    have := Nat.fib_le_fib_succ (n := i)
    omega
  fast i := by
    unfold fibD
    rw [Nat.fib_add_two (n := i+1)]
    have := Nat.fib_le_fib_succ (n := i+1)
    omega

theorem midScale : Scale mid where
  first := rfl
  pos i := Nat.choose_pos (by omega)
  slow i := by
    unfold mid
    let n := i+1
    let r := (n+1)/2-1
    change (n+1).choose ((n+1)/2) ≤ 2 * n.choose (n/2)
    have hr : (n+1)/2 = r+1 := by unfold r n; omega
    rw [hr,Nat.choose_succ_succ',two_mul]
    exact Nat.add_le_add (Nat.choose_le_middle _ _) (Nat.choose_le_middle _ _)
  fast i := by
    let n := i+1
    change 2 * n.choose (n/2) ≤ (n+2).choose ((n+2)/2)
    rw [show (n+2)/2 = n/2+1 by omega, Nat.choose_succ_succ', Nat.choose_succ_succ' n, two_mul]
    have : n.choose (n/2) ≤ (n+1).choose (n/2) := Nat.choose_le_succ _ _
    omega

theorem fibonacci (n : ℕ) :
    hit fibD (n+2) = hit fibD (n+1) + 1 ∨ hit fibD (n+2) = hit fibD (n+1) + 2 :=
  stride fibScale (n+1)

theorem middle (n : ℕ) :
    hit mid (n+1) = hit mid n + 1 ∨ hit mid (n+1) = hit mid n + 2 :=
  stride midScale n

theorem start : hit mid 0 = 2 ∧ hit mid 1 = 3 := by
  have b₁ := (bracket midScale 1).1
  have b₄ := (bracket midScale 4).2
  have e₂ := step midScale 2
  have e₃ := step midScale 3
  norm_num [u, show mid 1 = 2 from rfl, show mid 2 = 3 from rfl,
    show mid 3 = 6 from rfl, show mid 4 = 10 from rfl, show mid 5 = 20 from rfl] at b₁ b₄ e₂ e₃
  have a : hit mid 0 ≤ 2 := by
    apply Nat.find_min' (exists_hit mid 0)
    norm_num [eps]
    linarith
  have ha : hit mid 0 = 2 := by
    have s : rem mid (hit mid 0) < eps 0 := Nat.find_spec (exists_hit mid 0)
    norm_num [eps] at s
    have m : Antitone (rem mid) := antitone_nat_of_succ_le fun k => by
      have r : 0 ≤ u mid k := by unfold u; positivity
      linarith [step midScale k]
    by_contra h
    linarith [m (show hit mid 0 ≤ 1 by omega)]
  have b : hit mid 1 ≤ 3 := by
    apply Nat.find_min' (exists_hit mid 1)
    norm_num [eps]
    linarith
  have c := middle 0
  rw [ha] at c
  norm_num at c
  exact ⟨ha,by omega⟩

#print axioms remainder
#print axioms stride
#print axioms fibonacci
#print axioms middle
#print axioms start

end
end TailStride
end
