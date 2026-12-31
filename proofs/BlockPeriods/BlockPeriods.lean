/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Periods of the distinct-block-size noncrossing partition sequence.
  The classical input is Kreweras's formula for an assigned type.
  We formalize the resulting integer sequence and prove a period for
  every prime modulus, including both periods proposed in OEIS A361529.
-/
module
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Function
namespace BlockPeriods

/-- The distinct-part recurrence. The indices stand for k+1 parts of n+1. -/
def row (k n : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | j+1 => if n < j+2 then 0 else row (j+1) (n-(j+2)) + row j (n-(j+2))
termination_by n
decreasing_by all_goals omega

lemma base (n : ℕ) : row 0 n = 1 := by rw [row]
lemma advance (j n : ℕ) : row (j+1) (n+(j+2))=row (j+1) n+row j n := by
  rw [row,ite_eq_right (by omega),Nat.add_sub_cancel]

/-- Kreweras weight for distinct parts. At zero the empty type contributes 1. -/
def count (n : ℕ) := ∑ k ∈ range (n+1), n.descFactorial k * row k (n-1)

variable {p L : ℕ} [Fact p.Prime]
def seq (p k n : ℕ) : ZMod p := row k n

lemma cross (a b : ℕ) : Function.Commute (fwdDiff a : (ℕ → ZMod p) → _) (fwdDiff b) := by
  intro f
  funext x
  simp only [fwdDiff,add_right_comm x a b]
  ring

lemma recursive (k : ℕ) : fwdDiff (k+2) (seq p (k+1)) = seq p k := by
  funext n
  simp [seq,fwdDiff,advance]

lemma vanish (k : ℕ) (h : ∀ d : ℕ, 1≤d → d≤k+1 → d ∣ L) :
    (fwdDiff L)^[k+1] (seq p k)=0 := by
  induction k with
  | zero => ext x; simp [fwdDiff,seq,base]
  | succ k ih =>
    have v := ih (fun d hd he => h d hd (by omega))
    have u : fwdDiff (k+2) ((fwdDiff L)^[k+1] (seq p (k+1)))=0 := by
      rw [(cross (p:=p) (k+2) L).iterate_right (k+1) _,recursive,v]
    have r : Periodic ((fwdDiff L)^[k+1] (seq p (k+1))) (k+2) := by
      intro x
      exact sub_eq_zero.mp (congrFun u x)
    obtain ⟨c,hc⟩ := h (k+2) (by omega) (by omega)
    have a : Periodic ((fwdDiff L)^[k+1] (seq p (k+1))) L := by
      simpa only [Nat.cast_id,mul_comm c,← hc] using r.nat_mul c
    rw [iterate_succ_apply']
    ext x
    exact sub_eq_zero.mpr (a x)

/-- In characteristic p the p-th difference is a single longer difference. -/
lemma jump (f : ℕ → ZMod p) (n : ℕ) :
    (fwdDiff L)^[p] f n = f (n+p*L)-f n := by
  have hp : p.Prime := Fact.out
  rw [fwdDiff_iter_eq_sum_shift,sum_range_succ]
  rw [sum_eq_single 0]
  · simp [zsmul_eq_mul]
    ring
  · intro k hk hn
    have e : (p.choose k : ZMod p)=0 :=
      (ZMod.natCast_eq_zero_iff ..).mpr (hp.dvd_choose_self hn (mem_range.mp hk))
    simp [zsmul_eq_mul,e]
  · simp [hp.pos]

theorem row_period (h : ∀ d : ℕ, 1≤d → d≤p → d ∣ L) (k : ℕ) (hk : k<p) (n : ℕ) :
    seq p k (n+p*L)=seq p k n := by
  have u : (fwdDiff L)^[p] (seq p k)=0 := by
    have z := vanish (p:=p) k (L:=L) (fun d hd he => h d hd (by omega))
    have f : fwdDiff L (0 : ℕ → ZMod p) = 0 := by ext; simp [fwdDiff]
    have a := iterate_add_apply (fwdDiff L) (p-(k+1)) (k+1) (seq p k)
    rwa [show p-(k+1)+(k+1)=p by omega,z,iterate_fixed f] at a
  exact sub_eq_zero.mp ((jump (L:=L) (seq p k) n).symm.trans (congrFun u n))

lemma weight (n k : ℕ) :
    ((n+p*L).descFactorial k : ZMod p) = n.descFactorial k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero =>
      rw [zero_add,Nat.zero_descFactorial_succ]
      generalize e : p*L = m
      cases m with
      | zero => simp
      | succ m =>
        rw [Nat.succ_descFactorial_succ,Nat.cast_mul,← e]
        simp
    | succ n =>
      rw [Nat.succ_add,Nat.succ_descFactorial_succ,Nat.succ_descFactorial_succ,
        Nat.cast_mul,Nat.cast_mul,ih]
      simp

theorem general (h : ∀ d : ℕ, 1≤d → d≤p → d ∣ L) (n : ℕ) :
    count (n+p*L) ≡ count n [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff,count,count,Nat.cast_sum,Nat.cast_sum]
  apply sum_congr_of_eq_on_inter
  · intro k _ ha
    rw [Nat.cast_mul,weight,Nat.descFactorial_eq_zero_iff_lt.mpr (by simp at ha;omega)]
    simp
  · intro k hk ht
    simp at hk ht
    omega
  intro k _ hk
  rw [Nat.cast_mul,Nat.cast_mul,weight]
  by_cases b : k<p
  · by_cases e : k=0
    · simp [e,base]
    have a : n≥1 := by have := mem_range.mp hk;omega
    rw [show n+p*L-1=(n-1)+p*L by omega]
    exact congrArg ((n.descFactorial k:ZMod p) * ·) (row_period h k b (n-1))
  · have hp : p.Prime := Fact.out
    have a : (n.descFactorial k : ZMod p)=0 := by
      rw [ZMod.natCast_eq_zero_iff,Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos (by omega)) _
    rw [a,zero_mul,zero_mul]

theorem four (n : ℕ) : count (n+4) ≡ count n [MOD 2] := by
  apply general (L:=2)
  intro d hd he
  exact Nat.dvd_factorial hd he

theorem eighteen (n : ℕ) : count (n+18) ≡ count n [MOD 3] := by
  apply general (L:=6)
  intro d hd he
  exact Nat.dvd_factorial hd he

#print axioms vanish
#print axioms jump
#print axioms row_period
#print axioms general
#print axioms four
#print axioms eighteen
end BlockPeriods
end
