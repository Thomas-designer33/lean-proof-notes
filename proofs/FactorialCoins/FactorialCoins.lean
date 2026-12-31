/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A276328, A276332. Greedy representations in the denominations j*j!.
  A carry across a new denomination saves at least two coins.
-/
module
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace FactorialCoins
open Nat

def C (j : ℕ) := j * j.factorial

theorem size (j : ℕ) : j ≤ C j := Nat.le_mul_of_pos_right _ (factorial_pos _)

theorem strict : StrictMono C := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  unfold C
  rw [factorial_succ, ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (factorial_pos _)

theorem exchange (j : ℕ) (h : 0 < j) :
    C (j+1) + j*C (j-1) = (j+3)*C j := by
  obtain ⟨r,rfl⟩ := exists_eq_succ_of_ne_zero h.ne'
  unfold C
  rw [succ_sub_one, factorial_succ (r+1), factorial_succ r]
  simp only [succ_eq_add_one]
  ring

/-- Take the largest permitted coin in bulk. The zero cutoff uses units. -/
def G : ℕ → ℕ → ℕ
  | 0, n => n
  | j+1, n => G j (n % C (j+1)) + n / C (j+1)

def cost (n : ℕ) := G n n

theorem bulk (j : ℕ) (hj : 0 < j) (x r : ℕ) :
    G j (x + r*C j) = G j x + r := by
  obtain ⟨k,rfl⟩ := exists_eq_succ_of_ne_zero hj.ne'
  have h := size (k+1)
  simp only [G, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (show 0 < C (k+1) by omega)]
  exact (Nat.add_assoc _ _ _).symm

theorem small {j x : ℕ} (h : x < C (j+1)) : G (j+1) x = G j x := by
  rw [G, mod_eq_of_lt h, div_eq_of_lt h, add_zero]

theorem many {f : ℕ → ℕ} {a : ℕ} (h : ∀ n, f (n+a) ≤ f n + 1) (n r : ℕ) :
    f (n+r*a) ≤ f n + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [succ_mul, ← add_assoc]
    exact (h _).trans (Nat.succ_le_succ ih)

theorem oneMore (j : ℕ) : ∀ i ≤ j, ∀ n, G j (n+C i) ≤ G j n + 1 := by
  induction j with
  | zero =>
    intro i hi n
    rw [show i=0 by omega]
    simp [G,C]
  | succ j ih =>
    intro i hi n
    by_cases hz : i = 0
    · simp [hz,C]
    rcases hi.eq_or_lt with rfl|hi
    · simpa only [one_mul] using (bulk (j+1) (by omega) n 1).le
    have hj : 0 < j := by omega
    let D := C (j+1)
    let r := n % D
    let q := n / D
    have hd : 0 < D := (Nat.succ_pos j).trans_le (size _)
    have hr : r < D := mod_lt n hd
    have he : r + q*D = n := by
      unfold q r
      rw [mul_comm]; exact Nat.mod_add_div _ _
    have s : G (j+1) (r+C i) ≤ G j r + 1 := by
      by_cases e : r+C i < D
      · rw [small e]
        exact ih i (by omega) r
      let u := r+C i-D
      have lt : C i < D := strict hi
      have hu : u < D := by unfold u; omega
      have eq : u + (j+3)*C j = r+C i+j*C (j-1) := by
        rw [← exchange j hj]
        change u + (D + _) = _
        unfold u
        omega
      have b := many (ih (j-1) (by omega)) (r+C i) j
      rw [← eq, bulk j hj] at b
      have a := ih i (by omega) r
      have v : G (j+1) (r+C i) = G j u + 1 := by
        rw [show r+C i=u+1*C (j+1) by rw [one_mul]; exact (Nat.sub_add_cancel (le_of_not_gt e)).symm,
          bulk _ (by omega), small hu]
      omega
    rw [show n+C i = r+C i+q*C (j+1) by change n+C i = r+C i+q*D; omega,
      bulk _ (by omega)]
    change _ ≤ G j r + q + 1
    omega

theorem truncate {j n : ℕ} (h : n < C (j+1)) (k : ℕ) (hk : j ≤ k) :
    G k n = G j n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k e ih =>
    rw [small (h.trans_le (strict.monotone (Nat.succ_le_succ e))), ih]

theorem greedy {n j : ℕ} (hj : 0 < j) (ha : C j ≤ n) (hb : n < C (j+1)) :
    cost n = cost (n-C j) + 1 := by
  have hm := size (n-C j+1)
  rw [cost,cost,← truncate (show n-C j < C (n-C j+1) by omega) n (by omega),
    truncate hb n ((size _).trans ha), truncate (lt_of_le_of_lt (Nat.sub_le _ _) hb)
      n ((size _).trans ha)]
  have t := bulk j hj (n-C j) 1
  rwa [one_mul, Nat.sub_add_cancel ha] at t

theorem addCoin (n i : ℕ) : cost (n+C i) ≤ cost n + 1 := by
  have e : i ≤ n+C i := (size i).trans (Nat.le_add_left _ _)
  have h := oneMore (n+C i) i e n
  rw [truncate (show n < C (n+1) from (Nat.lt_succ_self _).trans_le (size _))
    (n+C i) (by omega)] at h
  exact h

theorem least (l : List ℕ) : cost (l.map C).sum ≤ l.length := by
  induction l with
  | nil => simp [cost,G]
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,add_comm]
    exact (addCoin _ i).trans (Nat.succ_le_succ ih)

theorem achieved (j n : ℕ) :
    ∃ l : List ℕ, (l.map C).sum = n ∧ l.length = G j n ∧ ∀ i ∈ l, 0 < i := by
  induction j generalizing n with
  | zero =>
    refine ⟨List.replicate n 1, ?_, by simp [G], fun i hi => ?_⟩
    · simp [C, List.sum_replicate]
    · exact (List.mem_replicate.mp hi).2.symm ▸ Nat.zero_lt_one
  | succ j ih =>
    obtain ⟨l,hv,hl,hp⟩ := ih (n % C (j+1))
    refine ⟨l ++ List.replicate (n / C (j+1)) (j+1), ?_, by simp [G, hl], ?_⟩
    · rw [List.map_append,List.sum_append,hv,List.map_replicate,List.sum_replicate]
      change _ + n / C (j+1)*C (j+1) = n
      rw [mul_comm]; exact Nat.mod_add_div _ _
    · intro i hi
      rcases List.mem_append.mp hi with h|h
      · exact hp i h
      · rw [(List.mem_replicate.mp h).2]; omega

/-- In particular this applies to the rule taking the largest divisor coin. -/
theorem divisors (f : ℕ → ℕ) (step : ∀ n, 0 < n →
    ∃ i, 0 < i ∧ C i ∣ n ∧ f n = f (n-C i)+1) (n : ℕ) : cost n ≤ f n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=0
    · simp [h,cost,G]
    obtain ⟨i,hi,d,e⟩ := step n (by omega)
    have v := Nat.le_of_dvd (by omega) d
    have p := hi.trans_le (size _)
    have t := addCoin (n-C i) i
    rw [Nat.sub_add_cancel v] at t
    rw [e]
    exact t.trans (Nat.succ_le_succ (ih _ (by omega)))

#print axioms exchange
#print axioms oneMore
#print axioms greedy
#print axioms least
#print axioms achieved
#print axioms divisors
end FactorialCoins
