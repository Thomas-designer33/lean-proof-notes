/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A333780 and A333773. Read an ordinary ternary word as signed trits.
  Then change the sign of every second nonzero trit from the left.
-/
module
public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TernarySigns

/-- Quotient and final digit in balanced ternary. -/
def q (z : ℤ) := (z+1)/3
def d (z : ℤ) := z-3*q z
def code (z : ℤ) := (z%3).toNat

theorem split (z : ℤ) : z = 3*q z + d z := by unfold d; omega
theorem bounds (z : ℤ) : -1 ≤ d z ∧ d z ≤ 1 := by unfold d q; omega
theorem shrink {z : ℤ} (h : z ≠ 0) : (q z).natAbs < z.natAbs := by unfold q; omega
theorem q_neg (z : ℤ) : q (-z) = -q z := by unfold q; omega
theorem d_neg (z : ℤ) : d (-z) = -d z := by unfold d; rw [q_neg]; ring

/-- The trit 2 is read as -1, with no carry into the next trit. -/
theorem digits (z : ℤ) : d z = if z%3 = 2 then -1 else z%3 := by
  unfold d q
  split <;> omega

def read (n : ℕ) : ℤ :=
  if h : n=0 then 0 else 3*read (n/3) + d n
termination_by n
decreasing_by omega

def write (z : ℤ) : ℕ :=
  if h : z=0 then 0 else 3*write (q z) + code z
termination_by z.natAbs
decreasing_by exact shrink h

theorem read_zero : read 0 = 0 := by rw [read]; simp
theorem write_zero : write 0 = 0 := by rw [write]; simp

theorem read_step (n : ℕ) : read n = 3*read (n/3) + d n := by
  by_cases h : n=0
  · subst n
    simp [read_zero,d,q]
  rw [read,dite_eq_right h]

theorem write_step (z : ℤ) : write z = 3*write (q z) + code z := by
  by_cases h : z=0
  · subst z
    simp [write_zero,code,q]
  rw [write,dite_eq_right h]

theorem read_q (n : ℕ) : q (read n) = read (n/3) := by
  rw [read_step]
  have := bounds n
  unfold q
  omega

theorem read_d (n : ℕ) : d (read n) = d n := by
  have := split (read n)
  rw [read_q] at this
  have := read_step n
  omega

theorem write_read (n : ℕ) : write (read n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl|hn
    · rw [read_zero,write_zero]
    rw [write_step,read_q,ih (n/3) (by omega),code]
    have h := read_d n
    unfold d at h
    omega

theorem read_write (z : ℤ) : read (write z) = z := by
  induction z using WellFounded.induction (measure (fun i : ℤ => i.natAbs)).wf with
  | h z ih =>
    rcases eq_or_ne z 0 with rfl|hz
    · rw [write_zero,read_zero]
    have hw : write z / 3 = write (q z) := by rw [write_step]; unfold code; omega
    have hd : d (write z) = d z := by
      rw [digits,digits]
      have ht : (write z : ℤ)%3=z%3 := by rw [write_step]; unfold code; omega
      rw [ht]
    rw [read_step,hw,ih _ (shrink hz),hd]
    exact (split z).symm

/-- Difference of the codes of opposite balanced words. -/
theorem code_difference (z : ℤ) : (write (-z) : ℤ) - write z = z := by
  induction z using WellFounded.induction (measure (fun i : ℤ => i.natAbs)).wf with
  | h z ih =>
    rcases eq_or_ne z 0 with rfl|hz
    · simp
    have h := ih (q z) (shrink hz)
    rw [write_step (-z),write_step z,q_neg,code,code]
    have hq := split z
    have hd := digits z
    split at hd <;> omega

/-- The sign that will apply to the next nonzero digit. -/
def phase (z : ℤ) : ℤ :=
  if _h : z = 0 then 1
  else if d z = 0 then phase (q z) else -phase (q z)
termination_by z.natAbs
decreasing_by all_goals exact shrink _h

def twist (z : ℤ) : ℤ :=
  if h : z = 0 then 0 else 3*twist (q z) + phase (q z)*d z
termination_by z.natAbs
decreasing_by exact shrink h

theorem phase_zero : phase 0 = 1 := by rw [phase]; simp
theorem twist_zero : twist 0 = 0 := by rw [twist]; simp

theorem phase_step (z : ℤ) :
    phase z = if d z = 0 then phase (q z) else -phase (q z) := by
  rcases eq_or_ne z 0 with rfl|hz
  · simp [d,q]
  rw [phase,dite_eq_right hz]

theorem twist_step (z : ℤ) : twist z = 3*twist (q z) + phase (q z)*d z := by
  rcases eq_or_ne z 0 with rfl|hz
  · simp [d,q,twist_zero]
  rw [twist,dite_eq_right hz]

theorem phase_sign (z : ℤ) : phase z = 1 ∨ phase z = -1 := by
  induction z using WellFounded.induction (measure (fun i : ℤ => i.natAbs)).wf with
  | h z ih =>
    rcases eq_or_ne z 0 with rfl|hz
    · exact Or.inl phase_zero
    have := ih (q z) (shrink hz)
    rw [phase_step]
    split <;> omega

theorem negation (z : ℤ) : phase (-z) = phase z ∧ twist (-z) = -twist z := by
  induction z using WellFounded.induction (measure (fun i : ℤ => i.natAbs)).wf with
  | h z ih =>
    rcases eq_or_ne z 0 with rfl|hz
    · simp [twist_zero]
    obtain ⟨hp,ht⟩ := ih (q z) (shrink hz)
    constructor
    · rw [phase_step (-z),phase_step z,d_neg,q_neg,hp]
      simp
    · rw [twist_step (-z),twist_step z,q_neg,d_neg,hp,ht]
      ring

theorem twist_q (z : ℤ) : q (twist z) = twist (q z) := by
  rw [twist_step]
  have h := bounds z
  rcases phase_sign (q z) with hp|hp <;> rw [hp] <;> unfold q at * <;> omega

theorem twist_d (z : ℤ) : d (twist z) = phase (q z)*d z := by
  have h := split (twist z)
  rw [twist_q] at h
  have := twist_step z
  omega

theorem twice (z : ℤ) : phase (twist z) = phase z ∧ twist (twist z) = z := by
  induction z using WellFounded.induction (measure (fun i : ℤ => i.natAbs)).wf with
  | h z ih =>
    rcases eq_or_ne z 0 with rfl|hz
    · simp [twist_zero]
    obtain ⟨hp,ht⟩ := ih (q z) (shrink hz)
    constructor
    · rw [phase_step (twist z),phase_step z,twist_q,twist_d,hp]
      rcases phase_sign (q z) with h|h <;> simp [h]
    · rw [twist_step (twist z),twist_q,twist_d,hp,ht]
      rcases phase_sign (q z) with h|h <;> simp [h] <;> exact (split z).symm

theorem positive (z : ℤ) (hz : 0 < z) : 0 < twist z := by
  induction z using WellFounded.induction (measure (fun i : ℤ => i.natAbs)).wf with
  | h z ih =>
    rw [twist_step]
    have h := split z
    have hd := bounds z
    by_cases hq : q z=0
    · rw [hq,twist_zero,phase_zero]
      omega
    have ht := ih (q z) (shrink hz.ne') (by omega)
    rcases phase_sign (q z) with hh|hh <;> rw [hh] <;> omega

/-- A333773 changes the sign of alternate nonzero digits after reading 2 as -1. -/
def F (n : ℕ) := twist (read n)
def G (z : ℤ) := write (twist z)

theorem inverse : Function.LeftInverse G F ∧ Function.RightInverse G F := by
  constructor
  · intro n
    rw [G,F,(twice _).2,write_read]
  · intro z
    rw [G,F,read_write,(twice _).2]

theorem inverse_difference (z : ℤ) : (G (-z) : ℤ) - G z = twist z := by
  rw [G,G,(negation z).2,code_difference]

/-- Restrict the difference of inverse indices to nonnegative inputs. -/
def A (n : ℕ) := G (-(n:ℤ)) - G n

theorem digit_action (n : ℕ) : (A n : ℤ) = twist n := by
  have ht : 0 ≤ twist (n:ℤ) := by
    rcases Nat.eq_zero_or_pos n with rfl|h
    · simp [twist_zero]
    exact (positive n (by omega)).le
  have hd := inverse_difference n
  unfold A
  omega

theorem involutive : Function.Involutive A := by
  intro n
  have he := digit_action (A n)
  rw [digit_action n,(twice _).2] at he
  omega

theorem A333780 : Function.Bijective A ∧ ∀ n : ℕ, A (A n) = n :=
  ⟨involutive.bijective,involutive⟩

/-- The high-to-low alternating rule in A333773, including trailing zeros. -/
theorem append_digit (n i : ℕ) (hi : i < 3) :
    F (3*n+i) = 3*F n + phase (read n)*(if i=2 then -1 else (i:ℤ)) ∧
    phase (read (3*n+i)) = if i=0 then phase (read n) else -phase (read n) := by
  have hq : q (read (3*n+i)) = read n := by
    rw [read_q,show (3*n+i)/3=n by omega]
  have hd : d (read (3*n+i)) = if i=2 then -1 else (i:ℤ) := by
    rw [read_d,digits]
    split_ifs <;> omega
  constructor
  · rw [F,F,twist_step (read (3*n+i)),hq,hd]
  · have hz : d (read (3*n+i)) = 0 ↔ i = 0 := by rw [hd]; split <;> omega
    rw [phase_step (read (3*n+i)),hq]
    simp only [hz]

theorem fixed_positive (z : ℤ) (hz : 0 < z) (he : twist z = z) :
    (∃ k : ℕ, z = 3^k) ∧ phase z = -1 := by
  induction z using WellFounded.induction (measure (fun i : ℤ => i.natAbs)).wf with
  | h z ih =>
    have hq := twist_q z
    have hd := twist_d z
    rw [he] at hq hd
    have hs := split z
    have hb := bounds z
    rcases eq_or_ne (q z) 0 with h|h
    · have he' : z = 1 := by omega
      refine ⟨⟨0,by rw [pow_zero,he']⟩,?_⟩
      rw [phase_step,h,phase_zero,ite_eq_right (by omega)]
    obtain ⟨⟨k,hk⟩,hp⟩ := ih (q z) (shrink hz.ne') (by omega) hq.symm
    rw [hp] at hd
    have h0 : d z = 0 := by omega
    refine ⟨⟨k+1,?_⟩,?_⟩
    · rw [pow_succ',← hk]
      omega
    · rw [phase_step,ite_eq_left h0,hp]

theorem scale (z : ℤ) : twist (3*z) = 3*twist z := by
  have hq : q (3*z) = z := by unfold q; omega
  have hd : d (3*z) = 0 := by unfold d; rw [hq]; omega
  rw [twist_step,hq,hd,mul_zero,add_zero]

theorem fixed (n : ℕ) : A n = n ↔ n = 0 ∨ ∃ k : ℕ, n = 3^k := by
  have h := digit_action n
  constructor
  · intro hn
    rcases Nat.eq_zero_or_pos n with hn'|hn'
    · exact Or.inl hn'
    obtain ⟨k,hk⟩ := (fixed_positive n (by omega) (by omega)).1
    exact Or.inr ⟨k,by exact_mod_cast hk⟩
  · rintro (rfl|⟨k,rfl⟩)
    · rw [Int.natCast_zero,twist_zero] at h
      omega
    · have ht : twist ((3:ℤ)^k) = 3^k := by
        clear h
        induction k with
        | zero =>
          rw [pow_zero,twist_step]
          change 3*twist 0 + phase 0*1 = 1
          rw [twist_zero,phase_zero]
          rfl
        | succ k ih => rw [pow_succ',scale,ih]
      push_cast at h
      rw [ht] at h
      exact_mod_cast h

private theorem shorter (z : ℤ) (k : ℕ) (hk : k%2=1) :
    2*z.natAbs < 3*k ↔ 2*(q z).natAbs < k := by
  have := bounds z
  have := split z
  omega

/-- Every centered balanced-ternary block is invariant. -/
theorem width (z : ℤ) (k : ℕ) :
    2*(twist z).natAbs < 3^k ↔ 2*z.natAbs < 3^k := by
  induction k generalizing z with
  | zero =>
    have h : twist z = 0 ↔ z = 0 := by
      constructor
      · intro h
        have t := (twice z).2
        rw [h,twist_zero] at t
        exact t.symm
      · rintro rfl
        exact twist_zero
    rw [pow_zero]
    omega
  | succ k ih =>
    have hk : 3^k%2=1 := by
      clear ih
      induction k with
      | zero => rfl
      | succ k h => rw [pow_succ]; omega
    rw [pow_succ',shorter _ _ hk,shorter _ _ hk,twist_q,ih]

theorem blocks (n k : ℕ) : 2*A n < 3^k ↔ 2*n < 3^k := by
  have h := width n k
  rw [← digit_action,Int.natAbs_natCast,Int.natAbs_natCast] at h
  exact h

#print axioms write_read
#print axioms read_write
#print axioms append_digit
#print axioms inverse
#print axioms inverse_difference
#print axioms twice
#print axioms digit_action
#print axioms A333780
#print axioms fixed
#print axioms blocks

end TernarySigns
end
