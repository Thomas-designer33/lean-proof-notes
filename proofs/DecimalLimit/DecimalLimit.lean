/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A268864. A sharp bound from the cost of a missing decimal unit.
  Israel's digit count handles the range starting at one hundred.
-/
module
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace DecimalLimit

def s (x : ℕ) := (Nat.digits 10 x).sum

lemma low (x : ℕ) : s x=x%10+s (x/10) := by
  by_cases h : x=0
  · simp [h,s]
  unfold s
  rw [Nat.digits_of_two_le_of_pos (by omega : 2≤10) (by omega : 0<x),List.sum_cons]

lemma budget (x d : ℕ) : s x ≤ 9*d+x/10^d := by
  induction d generalizing x with
  | zero => simpa [s] using Nat.digit_sum_le 10 x
  | succ d ih =>
    have t := ih (x/10)
    rw [Nat.div_div_eq_div_mul,← pow_succ'] at t
    rw [low x]
    omega

lemma growth (d : ℕ) (h : 2≤d) : 27*(d+1)<10^d := by
  induction d, h using Nat.le_induction with
  | base => norm_num
  | succ d _ ih => rw [pow_succ]; omega

theorem threeDigits {n x : ℕ} (h : 100≤n) (u : x≤n^3) : s x<n := by
  let d := Nat.log 10 n
  have v : 2≤d := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
  have a : 10^d≤n := Nat.pow_log_le_self 10 (by omega)
  have b : n<10^(d+1) := Nat.lt_pow_succ_log_self (by omega : 1<10) n
  have c : x<10^((d+1)*3) := by
    rw [pow_mul]
    exact u.trans_lt (Nat.pow_lt_pow_left b (by omega))
  have t := budget x ((d+1)*3)
  rw [Nat.div_eq_of_lt c] at t
  have := growth d v
  omega

lemma slope {a b n : ℕ} (h : a≤n) (u : n≤b) :
    n^3+3*b^2*a ≤ a^3+3*b^2*n := by
  have v := h.trans u
  have e : n*n+n*a+a*a≤3*b^2 := by
    nlinarith only [Nat.mul_le_mul u u,Nat.mul_le_mul u v,Nat.mul_le_mul v v]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  nlinarith only [Nat.mul_le_mul_right d e]

lemma deficit (x : ℕ) :
    s x ≤ 36+x/10000 ∧
    1000*s x+9000*(x/10000) ≤ x+26001 ∧
    (10∣x → s x ≤ 27+x/10000) := by
  have t : s (x/10000) ≤ x/10000 := Nat.digit_sum_le 10 _
  have e₁ : x/10/10=x/100 := Nat.div_div_eq_div_mul _ _ _
  have e₂ : x/100/10=x/1000 := Nat.div_div_eq_div_mul _ _ _
  have e₃ : x/1000/10=x/10000 := Nat.div_div_eq_div_mul _ _ _
  rw [low x,low (x/10),low (x/10/10),low (x/10/10/10)]
  norm_num only [Nat.div_div_eq_div_mul,Nat.reduceMul]
  omega

theorem cutoff (n k : ℕ) (u : k≤n^2) (e : s (n*k)=n) : n≤39 := by
  generalize hx : n*k=x at e
  have c : x≤n^3 := by rw [← hx,pow_succ']; exact Nat.mul_le_mul_left _ u
  by_contra! l
  have p : n<100 := by
    by_contra! h
    exact (threeDigits h c).ne e
  have q : n≤45 := by
    by_contra! h
    have v := slope h p.le
    have b := budget x 5
    norm_num at b v
    omega
  obtain ⟨a,b,d⟩ := deficit x
  have t : 41≤n := by
    by_contra! h
    have r : n=40 := by omega
    have v := d (hx ▸ dvd_mul_of_dvd_left (show 10∣n by omega) k)
    rw [r] at c
    norm_num at c
    omega
  have j := slope t q
  norm_num at j
  have y : x+350001=10000*n := by omega
  have w : n∣350001 := by
    have z : n∣x+350001 := y ▸ dvd_mul_left n 10000
    exact (Nat.dvd_add_right (show n∣x from ⟨k,hx.symm⟩)).mp z
  have f : n<43 := by
    by_contra! h
    have g := slope h q
    norm_num at g
    omega
  have odd : ¬2∣n := fun r => (by omega : ¬2∣350001) (dvd_trans r w)
  have r : n=41 := by omega
  rw [r] at w
  omega

theorem sharp : 1282≤39^2 ∧ s (39*1282)=39 := by
  norm_num [s,Nat.digits_def']

#print axioms threeDigits
#print axioms deficit
#print axioms cutoff
#print axioms sharp

end DecimalLimit
end
