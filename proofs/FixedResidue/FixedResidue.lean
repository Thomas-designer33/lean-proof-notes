/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A261833. Optimal constant congruences for a two-parameter family
  of normalized factorial Stirling transforms.
-/
module
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace FixedResidue
open Nat Finset
variable (a b : ℕ)

def w : ℕ → ℕ
  | 0 => 1
  | i+1 => w i*(i+2+a)*(i+2+b)

def P (i : ℕ) := (i+2+a)*(i+2+b)+(i+1)
def D (i : ℕ) := w a b i*P a b i
def C := (1+a).factorial*(1+b).factorial

def A (n : ℕ) :=
  (∑ i ∈ range n, stirlingSecond n (i+1)*(i+1+a).factorial*(i+1+b).factorial)/C a b

lemma weight (i : ℕ) :
    C a b*w a b i = (i+1+a).factorial*(i+1+b).factorial := by
  induction i with
  | zero => simp [w,C]
  | succ i ih =>
    rw [w,← mul_assoc,← mul_assoc,ih]
    rw [show i+1+1+a=i+1+a+1 by omega,show i+1+1+b=i+1+b+1 by omega,
        factorial_succ (i+1+a),factorial_succ (i+1+b)]
    ring

lemma normalized (n : ℕ) :
    A a b n = ∑ i ∈ range n, stirlingSecond n (i+1)*w a b i := by
  have h : (∑ i ∈ range n, stirlingSecond n (i+1)*(i+1+a).factorial*(i+1+b).factorial)
      = C a b*(∑ i ∈ range n, stirlingSecond n (i+1)*w a b i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,← weight]
    ring
  rw [A,h,C,Nat.mul_div_cancel_left _ (Nat.mul_pos (factorial_pos _) (factorial_pos _))]

def remainder (n : ℕ) := ∑ i ∈ range n, stirlingSecond (n+1) (i+2)*D a b (i+1)

theorem shift (n : ℕ) : A a b (n+2)=P a b 0+remainder a b n := by
  have t : A a b (n+2)=∑ i ∈ range (n+1), stirlingSecond (n+1) (i+1)*D a b i := by
    rw [normalized]
    simp only [stirlingSecond_succ_succ (n+1),add_mul (_ * _) (stirlingSecond _ _),sum_add_distrib]
    rw [sum_range_succ _ (n+1),stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self (n+1)),
      mul_zero,zero_mul,add_zero,sum_range_succ' _ (n+1),stirlingSecond_succ_zero,
      zero_mul,add_zero,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [D,P,w]
    ring
  rw [t,sum_range_succ',stirlingSecond_one_right,one_mul,add_comm,D,w,one_mul]
  rfl

lemma triangular (M : ℕ) :
    (∀ n, M∣remainder a b n) ↔ ∀ i, M∣D a b (i+1) := by
  constructor
  · intro h i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have v := h (i+1)
      rw [remainder,sum_range_succ,stirlingSecond_self,one_mul] at v
      exact (Nat.dvd_add_right (dvd_sum fun j hj =>
        dvd_mul_of_dvd_right (ih j (mem_range.mp hj)) _)).mp v
  · intro h n
    exact dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _

lemma chain {i j : ℕ} (h : i≤j) : w a b i ∣ w a b j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih =>
    rw [w]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ih _) _

lemma advance {M i : ℕ} (x : M∣D a b i) (y : M∣D a b (i+1))
    (z : M∣D a b (i+2)) : M∣D a b (i+3) := by
  have lift {k : ℕ} (u : k≤i+3) (r : M∣D a b k) : M∣w a b (i+3)*P a b k :=
    dvd_trans r (Nat.mul_dvd_mul_right (chain a b u) _)
  have e : D a b (i+3)+3*(w a b (i+3)*P a b (i+1)) =
      3*(w a b (i+3)*P a b (i+2))+w a b (i+3)*P a b i := by
    unfold D P
    ring
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_right (lift (by omega) y) 3)).mp
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right (lift (by omega) z) 3) (lift (by omega) x)

theorem optimal (M : ℕ) :
    (∀ n, ∃ q, A a b (n+2)=P a b 0+M*q) ↔
      M ∣ Nat.gcd (D a b 1) (Nat.gcd (D a b 2) (D a b 3)) := by
  simp only [shift,Nat.add_left_cancel_iff,← dvd_def,triangular,Nat.dvd_gcd_iff]
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨x,y,z⟩ n
    suffices ∀ i, M∣D a b (i+1) ∧ M∣D a b (i+2) ∧ M∣D a b (i+3) from (this n).1
    intro i
    induction i with
    | zero => exact ⟨x,y,z⟩
    | succ i ih => exact ⟨ih.2.1,ih.2.2,advance a b ih.1 ih.2.1 ih.2.2⟩

theorem sharp (M : ℕ) : (∀ n, ∃ q, A 1 3 (n+2)=16+M*q) ↔ M∣30 := by
  exact optimal 1 3 M

theorem last (n : ℕ) : A 1 3 (n+2)%30=16 ∧ A 1 3 (n+2)%10=6 := by
  obtain ⟨q,h⟩ := (sharp 30).mpr dvd_rfl n
  omega

#print axioms normalized
#print axioms shift
#print axioms optimal
#print axioms sharp
#print axioms last

end FixedResidue
end
