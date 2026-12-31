/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A260218. Alternating least prime factors. A single parity
  invariant forces every odd place. Each even-place value recurs
  along an arithmetic progression, yet there are infinitely many.
-/
module
public import Mathlib.NumberTheory.Fermat
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace AlternatingFactors
open Finset Nat

def b (n : ℕ) := minFac (2^n+1)
def Rule (a : ℕ → ℕ) :=
  (∀ t, a (2*t+1) = minFac ((∏ i ∈ range t, a (2*(i+1)))+1)) ∧
  (∀ t, a (2*(t+1)) = minFac ((∏ i ∈ range (t+1), a (2*i+1))+1))

lemma primeB (n : ℕ) : (b n).Prime := minFac_prime (by have h : 1≤(2:ℕ)^n := Nat.one_le_two_pow;omega)

lemma oddB {n : ℕ} (p : 0<n) : ¬2∣b n := by
  intro h
  have e : 2∣(2:ℕ)^n+1 := dvd_trans h (minFac_dvd _)
  have u := dvd_pow_self (2:ℕ) p.ne'
  omega

lemma oddProduct (f : ℕ → ℕ) (t : ℕ) (h : ∀ i<t, ¬2∣f i) :
    minFac ((∏ i ∈ range t, f i)+1)=2 := by
  have g : ¬2∣∏ i ∈ range t, f i := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [prod_range_succ,prime_two.dvd_mul]
      exact not_or.mpr ⟨ih (fun i p => h i (by omega)),h t (by omega)⟩
  rw [minFac_eq,ite_eq_left (by omega)]

theorem solve (a : ℕ → ℕ) : Rule a ↔ ∀ t : ℕ, a (2*t+1)=2 ∧ a (2*(t+1))=b (t+1) := by
  constructor
  · rintro ⟨o,e⟩ t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have h : a (2*t+1)=2 := by
        rw [o]
        apply oddProduct
        intro i l
        rw [(ih i l).2]
        exact oddB (by omega)
      refine ⟨h,?_⟩
      have g (i : ℕ) (hi : i∈range (t+1)) : a (2*i+1)=2 := by
        rcases (Nat.le_of_lt_succ (mem_range.mp hi)).eq_or_lt with rfl|p
        · exact h
        · exact (ih i p).1
      rw [e,prod_congr rfl g,prod_const,card_range,b]
  · intro u
    constructor
    · intro t
      rw [(u t).1]
      symm
      apply oddProduct
      intro i _
      rw [(u i).2]
      exact oddB (by omega)
    · intro t
      rw [(u t).2,prod_congr rfl (fun i _ => (u i).1),prod_const,card_range,b]

theorem existsSolution : ∃ a, Rule a := by
  let a (n : ℕ) := if n%2=1 then 2 else b (n/2)
  refine ⟨a,(solve a).mpr fun t => ?_⟩
  unfold a
  rw [ite_eq_left (by omega),ite_eq_right (by omega),show 2*(t+1)/2=t+1 by omega]
  exact ⟨rfl,rfl⟩

lemma stable {p P : ℕ} (hp : p.Prime) (u : ¬2∣p) (l : p≤P) (n j : ℕ) :
    p∣2^(n+P.factorial*j)+1 ↔ p∣2^n+1 := by
  have c := prime_two.coprime_iff_not_dvd.mpr u
  have g := ModEq.pow_totient c
  have d : p.totient∣P.factorial := dvd_factorial (totient_pos.mpr hp.pos) ((totient_le _).trans l)
  obtain ⟨k,hk⟩ := dvd_mul_of_dvd_left d j
  rw [hk,pow_add,pow_mul]
  have v := (g.pow k).mul_left (2^n)
  rw [one_pow,mul_one] at v
  exact (v.add_right 1).dvd_iff dvd_rfl

theorem repeats (n : ℕ) (h : 0<n) (j : ℕ) : b (n+(b n).factorial*j)=b n := by
  let t := n+(b n).factorial*j
  have u : b t≤b n := minFac_le_of_dvd (primeB n).two_le
    ((stable (primeB n) (oddB h) le_rfl n j).mpr (minFac_dvd _))
  have v : b n≤b t := minFac_le_of_dvd (primeB t).two_le
    ((stable (primeB t) (oddB (by unfold t;omega)) u n j).mp (minFac_dvd _))
  exact le_antisymm u v

theorem distinct : Function.Injective (fun k : ℕ => b (2^k)) := by
  intro i j h
  by_contra e
  have c := coprime_fermatNumber_fermatNumber e
  have u : b (2^i)∣fermatNumber i := minFac_dvd _
  have v : b (2^i)∣fermatNumber j := by
    change b (2^i)=b (2^j) at h
    rw [h]
    exact minFac_dvd _
  have g : b (2^i)∣1 := c.gcd_eq_one ▸ Nat.dvd_gcd u v
  exact (primeB _).ne_one (Nat.eq_one_of_dvd_one g)

#print axioms solve
#print axioms existsSolution
#print axioms repeats
#print axioms distinct

end AlternatingFactors
end
