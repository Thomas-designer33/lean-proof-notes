/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The eventual period and the exact onset of periodicity for A362300.
  The proof uses weighted triples, a three-block identity, and a normalized
  nine-step recurrence. No table of residues or search for cycles is needed.
-/
module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace BalaPeriod
open Finset Nat

/-- Number of ways to cover 3j objects by cycles of length three. -/
def cycles : ℕ → ℕ
  | 0 => 1
  | j+1 => (3*j+2)*(3*j+1)*cycles j

def term (z n j : ℕ) := n.choose (3*j) * cycles j * z^j
def F (z n : ℕ) := ∑ j ∈ range (n/3+1), term z n j
def a (n : ℕ) := F n n

theorem factorial_cycles (j : ℕ) : 3^j * j.factorial * cycles j = (3*j).factorial := by
  induction j with
  | zero => simp [cycles]
  | succ j ih =>
    rw [show 3*(j+1) = 3*j+2+1 by omega, factorial_succ (3*j+2),
      factorial_succ (3*j+1), factorial_succ (3*j),← ih, cycles, factorial_succ, pow_succ]
    ring

theorem term_factorial (z n j : ℕ) (hj : 3*j ≤ n) :
    (term z n j : ℚ) = n.factorial * ((z:ℚ)/3)^j *
      (n-2*j).choose j / (n-2*j).factorial := by
  have h : j ≤ n - 2*j := by omega
  have r := Nat.choose_mul_factorial_mul_factorial h
  rw [show n-2*j-j = n-3*j by omega] at r
  have p := Nat.choose_mul_factorial_mul_factorial hj
  rw [← factorial_cycles] at p
  have t : (term z n j : ℕ) * (3^j * (n-2*j).factorial) =
      n.factorial * z^j * (n-2*j).choose j := by
    unfold term
    rw [← r,← p]
    ring
  have e : (0:ℚ) < (n-2*j).factorial := by exact_mod_cast factorial_pos _
  rw [div_pow]
  field_simp
  norm_cast
  convert t using 1
  ring

/-- Literal factorial sum in the OEIS definition. -/
theorem oeis (n : ℕ) :
    (a n : ℚ) = n.factorial * ∑ j ∈ range (n/3+1),
      ((n:ℚ)/3)^j * (n-2*j).choose j / (n-2*j).factorial := by
  rw [a,F,Nat.cast_sum,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [term_factorial n n j (by have := mem_range.mp hj; omega)]
  ring

theorem longer (z n t : ℕ) (h : n/3 ≤ t) :
    F z n = ∑ j ∈ range (t+1), term z n j := by
  refine sum_subset (range_mono (Nat.add_le_add_right h 1)) fun j _ hj => ?_
  simp only [mem_range] at hj
  simp [term,Nat.choose_eq_zero_of_lt (show n < 3*j by omega)]

@[simp] theorem F0 (z : ℕ) : F z 0 = 1 := by simp [F,term,cycles]
@[simp] theorem F1 (z : ℕ) : F z 1 = 1 := by simp [F,term,cycles]
@[simp] theorem F2 (z : ℕ) : F z 2 = 1 := by simp [F,term,cycles]

private theorem term_step (z n j : ℕ) :
    term z (n+3) (j+1) = term z (n+2) (j+1) + (n+2)*(n+1)*z * term z n j := by
  have h : (n+2).choose (3*j+2) * ((3*j+2)*(3*j+1)) = (n+2)*(n+1)*n.choose (3*j) := by
    rw [← mul_assoc, ← Nat.add_one_mul_choose_eq (n+1) (3*j+1),
      mul_assoc, ← Nat.add_one_mul_choose_eq n (3*j)]
    ring
  unfold term
  rw [show 3*(j+1)=3*j+2+1 by omega,Nat.choose_succ_succ',cycles,pow_succ]
  rw [add_mul,add_mul,add_comm]
  congr 1
  calc
    _ = (n+2).choose (3*j+2) * ((3*j+2)*(3*j+1)) * cycles j * z^j * z := by ring
    _ = _ := by rw [h]; ring

theorem step (z n : ℕ) : F z (n+3) = F z (n+2) + (n+2)*(n+1)*z * F z n := by
  rw [longer z (n+3) (n+1) (by omega),longer z (n+2) (n+1) (by omega),
    longer z n n (by omega),sum_range_succ' (f := term z (n+3)),
    sum_range_succ' (f := term z (n+2))]
  simp only [term_step, sum_add_distrib, ← Finset.mul_sum]
  have t (k : ℕ) : term z k 0 = 1 := by simp [term,cycles]
  rw [t,t]
  ring


/-- A version valid at the two initial positions as well. -/
theorem jump (k z n : ℕ) :
    (F z (n+1) : ZMod k) = F z n + (n : ZMod k)*(n-1)*z*F z (n-2) := by
  match n with
  | 0 => simp
  | 1 => simp
  | n+2 =>
    rw [step]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring

theorem parameter {b c k : ℕ} (h : b ≡ c [MOD k]) (n : ℕ) : F b n ≡ F c n [MOD k] := by
  rw [← ZMod.natCast_eq_natCast_iff] at h ⊢
  simp only [F,term,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,h]

private theorem induction3 (p : ℕ → Prop) (h0 : p 0) (h1 : p 1) (h2 : p 2)
    (hs : ∀ n, p n → p (n+2) → p (n+3)) (n : ℕ) : p n := by
  have h (i : ℕ) : p i ∧ p (i+1) ∧ p (i+2) := by
    induction i with
    | zero => exact ⟨h0,h1,h2⟩
    | succ i ih => exact ⟨ih.2.1,ih.2.2,hs i ih.1 ih.2.2⟩
  exact (h n).1

/-- Shifting the index by a modulus multiplies by the value at that modulus. -/
theorem shift (z m n : ℕ) : F z (m+n) ≡ F z m * F z n [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
  have r : (F z (m+1) : ZMod m) = F z m := by rw [jump]; simp
  induction n using induction3 with
  | h0 => simp
  | h1 => simpa using r
  | h2 =>
    rw [show m+2=m+1+1 by omega,jump,r]
    simp
  | hs n h g =>
    rw [← add_assoc,step,step z n]
    rw [← add_assoc] at g
    push_cast
    rw [h,g,ZMod.natCast_self]
    ring

private theorem kill_term (z m j : ℕ) (hm : m.Coprime 3) :
    m ∣ term z m (j+1) := by
  have h : 3*(j+1) ∣ 3^(j+1)*cycles (j+1) := by
    obtain ⟨q,hq⟩ := factorial_dvd_factorial (show j+1 ≤ 3*j+2 by omega)
    refine ⟨q, Nat.eq_of_mul_eq_mul_left (factorial_pos (j+1)) ?_⟩
    calc
      _ = 3^(j+1)*(j+1).factorial*cycles (j+1) := by ring
      _ = _ := by rw [factorial_cycles,show 3*(j+1) = 3*j+2+1 by omega,
                          factorial_succ (3*j+2),hq]; ring
  apply (hm.pow_right (j+1)).dvd_mul_left.mp
  obtain ⟨q,hq⟩ := h
  cases m with
  | zero => simp at hm
  | succ m =>
    refine ⟨m.choose (3*j+2) * q * z^(j+1), ?_⟩
    unfold term
    calc
      _ = (m+1).choose (3*(j+1)) * (3^(j+1)*cycles (j+1)) *  z^(j+1) := by ring
      _ = _ := by
        rw [hq,show 3*(j+1) = 3*j+2+1 by omega,← mul_assoc,← Nat.add_one_mul_choose_eq]
        ring

theorem coprime_base (z m : ℕ) (hm : m.Coprime 3) : F z m ≡ 1 [MOD m] := by
  rw [F,sum_range_succ',show term z m 0 = 1 by simp [term,cycles]]
  exact (Nat.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun j _ => kill_term z m j hm)).add_right 1

/-- Paired shifts satisfy the original recurrence modulo 3m. -/
private def pair (m z n : ℕ) : ZMod (3*m) :=
  F z (2*m+n) + (F z m : ZMod (3*m)) * F z (m+n)

private theorem cancel_offset {m : ℕ} (hm : 3 ∣ m) (r x y : ZMod (3*m))
    (h : (m : ZMod (3*m))*x = m*y) :
    (2*m+r)*(2*m+r-1)*x + (m+r)*(m+r-1)*y = r*(r-1)*(x+y) := by
  have t : 3 * (m : ZMod (3*m)) = 0 := by exact_mod_cast (ZMod.natCast_self (3*m))
  have q : (m : ZMod (3*m))^2 = 0 := by
    rw [sq,← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact Nat.mul_dvd_mul hm (dvd_refl m)
  linear_combination (4*x+y)*q + (2*r-1)*(x*t - h)

private theorem pair_step (z m : ℕ) (hm : 3 ∣ m) (hp : 2 ≤ m) (n : ℕ) :
    pair m z (n+1) = pair m z n +
      (n : ZMod (3*m))*(n-1)*z*
        ((F z (2*m+n-2) : ZMod (3*m)) + (F z m : ZMod (3*m)) * F z (m+n-2)) := by
  have eq : (m : ZMod (3*m))*F z (2*m+n-2) =
      m*((F z m : ZMod (3*m)) * F z (m+n-2)) := by
    rw [show 2*m+n-2 = m+(m+n-2) by omega]
    have e := ((shift z m (m+n-2)).of_dvd hm).mul_right' m
    rw [← ZMod.natCast_eq_natCast_iff] at e
    push_cast at e
    rw [mul_comm (m : ZMod (3*m)),e]
    ring
  unfold pair
  rw [← add_assoc, ← add_assoc m n 1, jump, jump (3*m) z (m+n)]
  push_cast
  linear_combination (z : ZMod (3*m)) * cancel_offset hm n _ _ eq

theorem cube_step (z m : ℕ) (hm : 3 ∣ m) (hp : 2 ≤ m) :
    F z (3*m) ≡ F z m ^ 3 [MOD 3*m] := by
  have pair_eq (n : ℕ) : pair m z n = pair m z 0 * F z n := by
    induction n using induction3 with
    | h0 => simp
    | h1 => rw [pair_step z m hm hp]; simp
    | h2 =>
      rw [pair_step z m hm hp 1,pair_step z m hm hp 0]
      simp
    | hs n h g =>
      rw [pair_step z m hm hp (n+2),g,step z n,
        show 2*m+(n+2)-2 = 2*m+n by omega,show m+(n+2)-2=m+n by omega]
      rw [pair] at h
      rw [h]
      push_cast
      ring
  have e := pair_eq m
  unfold pair at e
  rw [show 2*m+m=3*m by omega,show m+m=2*m by omega,add_zero,add_zero] at e
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow]
  linear_combination e

private theorem cube_one {x m : ℕ} (hm : 3 ∣ m) (h : x ≡ 1 [MOD m]) :
    x^3 ≡ 1 [MOD 3*m] := by
  have t := h.of_dvd hm
  obtain ⟨k,hk⟩ : 3 ∣ x^2+x+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    simpa using (((t.pow 2).add t).add_right 1).trans (show 1^2+1+1 ≡ 0 [MOD 3] from
      Nat.modEq_zero_iff_dvd.mpr (by norm_num))
  have e := (h.mul_left' 3).mul_left k
  rw [← ZMod.natCast_eq_natCast_iff] at e ⊢
  have he := congrArg (Nat.cast : ℕ → ZMod (3*m)) hk
  push_cast at he e ⊢
  linear_combination ((x : ZMod (3*m))-1)*he + e

private theorem sq_three (z : ℕ) (hz : ¬ z ≡ 1 [MOD 3]) : F z 3 ^ 2 ≡ 1 [MOD 3] := by
  have e : F z 3 = 1 + 2*z := by rw [step z 0]; simp
  have h : (F z 3 : ZMod 3) ≠ 0 := by
    rw [e]
    push_cast
    intro hn
    apply hz
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
    have h3 : (3 : ZMod 3) = 0 := by exact_mod_cast ZMod.natCast_self 3
    linear_combination (z : ZMod 3)*h3 - hn
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,Nat.cast_one]
  exact ZMod.pow_card_sub_one_eq_one h

theorem sq_power (z e : ℕ) (hz : ¬ z ≡ 1 [MOD 3]) :
    F z (3^(e+1)) ^ 2 ≡ 1 [MOD 3^(e+1)] := by
  induction e with
  | zero => simpa using sq_three z hz
  | succ e ih =>
    have h3 : 3 ∣ 3^(e+1) := dvd_pow_self 3 (Nat.succ_ne_zero _)
    have hp : 2 ≤ 3^(e+1) := by
      have : 3 ≤ 3^(e+1) := Nat.le_of_dvd (by positivity) h3
      omega
    rw [pow_succ' 3 (e+1)]
    apply ((cube_step z _ h3 hp).pow 2).trans
    rw [← pow_mul,mul_comm 3 2,pow_mul]
    exact cube_one h3 ih

private theorem double_shift (z m n : ℕ) (h : F z m ^ 2 ≡ 1 [MOD m]) :
    F z (2*m+n) ≡ F z n [MOD m] := by
  rw [two_mul,add_assoc]
  apply (shift z m (m+n)).trans
  apply ((shift z m n).mul_left (F z m)).trans
  rw [← mul_assoc,← sq]
  simpa only [one_mul] using h.mul_right (F z n)

theorem pure_period (m n : ℕ) (hm : m.Coprime 3) :
    a (n+m) ≡ a n [MOD m] := by
  have h : n+m ≡ n [MOD m] := by simp [Nat.ModEq]
  unfold a
  apply (parameter h _).trans
  rw [add_comm]
  apply (shift n m n).trans
  simpa only [one_mul] using (coprime_base n m hm).mul_right (F n n)


/-- One normalized block in characteristic 27, with z = 1 + 3u.
The two initial congruences modulo nine are written after multiplying by three. -/
private theorem window (q u : ZMod 27) (g : ℕ → ZMod 27)
    (h : ∀ n : ℕ, g (n+3) = g (n+2) +
       (9*q+n+2)*(9*q+n+1)*(1+3*u)*g n)
    (y : 3*g 1 = 3*g 0) (w : 3*g 2 = 3*g 0) :
    3*g 4 = 18*u*g 0 ∧
    g 7 = 9*((1+2*u)^2+2+2*u)*g 0 ∧
    g 8 = 9*((1+2*u)^2+4+6*u)*g 0 ∧
    g 9 = 18*g 0 := by
  have a : 3*g 3 = 9*(1+2*u)*g 0 := by
    rw [h 0]
    push_cast
    linear_combination (norm := (ring_nf; reduce_mod_char)) w
  have b : 3*g 4 = 18*u*g 0 := by
    rw [h 1]
    push_cast
    linear_combination (norm := (ring_nf; reduce_mod_char))
      a + ((9*q+3)*(9*q+2)*(1+3*u))*y
  have c : 3*g 5 = 9*(1+2*u)*g 0 := by
    rw [h 2]
    push_cast
    linear_combination (norm := (ring_nf; reduce_mod_char))
      b + ((9*q+4)*(9*q+3)*(1+3*u))*w
  have d : g 6 = 9*((1+2*u)^2+2)*g 0 := by
    rw [h 3,h 2,h 1]
    push_cast
    linear_combination (norm := (ring_nf; reduce_mod_char))
      (7+20*u)*a + ((3*q+1)*(9*q+2)*(1+3*u))*y + ((9*q+4)*(3*q+1)*(1+3*u))*w
  have e : g 7 = 9*((1+2*u)^2+2+2*u)*g 0 := by
    rw [h 4]
    push_cast
    linear_combination (norm := (ring_nf; reduce_mod_char))
      d + ((3*q+2)*(9*q+5)*(1+3*u))*b
  have f : g 8 = 9*((1+2*u)^2+4+6*u)*g 0 := by
    rw [h 5]
    push_cast
    linear_combination (norm := (ring_nf; reduce_mod_char))
      e + ((9*q+7)*(3*q+2)*(1+3*u))*c
  refine ⟨b,e,f,?_⟩
  rw [h 6,d,f]
  push_cast
  ring_nf
  reduce_mod_char


private def Scaled (u q : ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ i, F (1+3*u) (9*q+i) = 9^q * g i) ∧ ¬ 3 ∣ g 0 ∧
    g 1 ≡ g 0 [MOD 9] ∧ g 2 ≡ g 0 [MOD 9]

private theorem norm_step {q u : ℕ} {g : ℕ → ℕ} (h : Scaled u q g) (n : ℕ) :
    g (n+3) = g (n+2) + (9*q+n+2)*(9*q+n+1)*(1+3*u)*g n := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 9^q by positivity)
  rw [← h.1, ← add_assoc,step,add_assoc (9*q) n 2,h.1,h.1]
  ring

private theorem norm_window {q u : ℕ} {g : ℕ → ℕ} (h : Scaled u q g) :
    g 4 ≡ 6*u*g 0 [MOD 9] ∧
    g 7 ≡ 9*((1+2*u)^2+2+2*u)*g 0 [MOD 27] ∧
    9 ∣ g 8 ∧ g 9 ≡ 18*g 0 [MOD 27] := by
  have s (i : ℕ) (hi : g i ≡ g 0 [MOD 9]) :
      3*(g i : ZMod 27) = 3*(g 0 : ZMod 27) := by
    have t : 3*g i ≡ 3*g 0 [MOD 27] := hi.mul_left' 3
    rw [← ZMod.natCast_eq_natCast_iff] at t
    push_cast at t
    exact t
  have hstep (n : ℕ) : (g (n+3) : ZMod 27) = (g (n+2) : ZMod 27) +
      (9*(q : ZMod 27)+n+2)*(9*q+n+1)*(1+3*u)*g n := by
    rw [norm_step h n]
    push_cast
    rfl
  obtain ⟨b,e,f,t⟩ := window q u (fun i => (g i : ZMod 27)) hstep
    (s 1 h.2.2.1) (s 2 h.2.2.2)
  refine ⟨?_,?_,?_,?_⟩
  · apply Nat.ModEq.mul_left_cancel' (c := 3) (by norm_num)
    rw [show 3*9 = 27 by norm_num,← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [b]
    ring
  · rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact e
  · have w : g 8 ≡ 9*((1+2*u)^2+4+6*u)*g 0 [MOD 27] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact f
    exact Nat.modEq_zero_iff_dvd.mp ((w.of_dvd (show 9 ∣ 27 by norm_num)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))
  · rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact t

private theorem propagate {q u : ℕ} {g : ℕ → ℕ} (h : Scaled u q g) :
    ∃ g', Scaled u (q+1) g' := by
  obtain ⟨_,e,f,d⟩ := norm_window h
  have h7 : 9 ∣ g 7 := Nat.modEq_zero_iff_dvd.mp ((e.of_dvd
    (show 9 ∣ 27 by norm_num)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))
  have h9 : 9 ∣ g 9 := Nat.modEq_zero_iff_dvd.mp ((d.of_dvd
    (show 9 ∣ 27 by norm_num)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by norm_num) _)))
  have h10 : g 10 ≡ g 9 [MOD 81] := by
    rw [norm_step h 7]
    have hq : 9 ∣ 9*q+7+2 := ⟨q+1,by ring⟩
    have v := Nat.mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq (9*q+7+1))
      (1+3*u)) h7
    exact (Nat.modEq_zero_iff_dvd.mpr v).add_left _
  have h11 : g 11 ≡ g 9 [MOD 81] := by
    rw [norm_step h 8]
    have hq : 9 ∣ 9*q+8+1 := ⟨q+1,by ring⟩
    have v := Nat.mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq (9*q+8+2))
      (1+3*u)) f
    exact ((Nat.modEq_zero_iff_dvd.mpr v).add_left _).trans h10
  have init (n : ℕ) (t : g n ≡ g 9 [MOD 81]) : 9 ∣ g n :=
    Nat.modEq_zero_iff_dvd.mp ((t.of_dvd (show 9 ∣ 81 by norm_num)).trans h9.modEq_zero_nat)
  have divs (n : ℕ) : 9 ∣ g (9+n) := by
    induction n using induction3 with
    | h0 => exact h9
    | h1 => exact init _ h10
    | h2 => exact init _ h11
    | hs n a b =>
      rw [← add_assoc,norm_step h]
      rw [← add_assoc] at b
      exact dvd_add b (dvd_mul_of_dvd_right a _)
  let g' := fun n => g (9+n)/9
  have val (n : ℕ) : 9*g' n = g (9+n) := Nat.mul_div_cancel' (divs n)
  have lift (n : ℕ) (t : g (9+n) ≡ g 9 [MOD 81]) : g' n ≡ g' 0 [MOD 9] := by
    apply Nat.ModEq.mul_left_cancel' (c := 9) (by norm_num)
    rw [val,val]
    exact t
  refine ⟨g',?_,?_,lift 1 h10,lift 2 h11⟩
  · intro i
    rw [show 9*(q+1)+i=9*q+(9+i) by ring,h.1,pow_succ,mul_assoc,val]
  · have t : g' 0 ≡ 2*g 0 [MOD 3] := by
      apply Nat.ModEq.mul_left_cancel' (c := 9) (by norm_num)
      rw [val,← mul_assoc]
      exact d
    intro hc
    have := Nat.modEq_zero_iff_dvd.mp (t.symm.trans hc.modEq_zero_nat)
    exact h.2.1 ((Nat.prime_three.dvd_mul.mp this).resolve_left (by norm_num))

private theorem scaled_exists (q u : ℕ) : ∃ g, Scaled u q g := by
  induction q with
  | zero =>
    refine ⟨F (1+3*u), ?_⟩
    simp [Scaled,Nat.ModEq]
  | succ q ih =>
    obtain ⟨g,h⟩ := ih
    exact propagate h


/-- Exact number of factors of three, without any choice of a valuation of zero. -/
def ExactThree (e x : ℕ) : Prop := ∃ r, ¬3 ∣ r ∧ x = 3^e * r

private theorem extract {v x b : ℕ} (h : x ≡ 3^v*b [MOD 3^(v+1)]) (hb : ¬3 ∣ b) :
    ExactThree v x := by
  rw [pow_succ] at h
  have h0 := h.of_dvd (dvd_mul_right (3^v) 3)
  obtain ⟨r,hr⟩ := Nat.modEq_zero_iff_dvd.mp (h0.trans (dvd_mul_right _ _).modEq_zero_nat)
  refine ⟨r,?_,hr⟩
  rw [hr] at h
  have h1 := Nat.ModEq.mul_left_cancel' (by positivity) h
  exact fun t => hb (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans t.modEq_zero_nat))

private theorem raise {q x r v : ℕ} (h : x = 9^q * r) (hr : ExactThree v r) :
    ExactThree (2*q+v) x := by
  obtain ⟨c,hc,e⟩ := hr
  refine ⟨c,hc,?_⟩
  rw [h,e,pow_add,pow_mul,show (3:ℕ)^2=9 by norm_num,mul_assoc]

private theorem unit_mul {x y : ℕ} (hx : ¬3 ∣ x) (hy : ¬3 ∣ y) : ¬3 ∣ x*y :=
  fun h => (Nat.prime_three.dvd_mul.mp h).elim hx hy

theorem first_phase (q : ℕ) : ExactThree (2*q) (a (9*q+1)) := by
  obtain ⟨g,h⟩ := scaled_exists q (3*q)
  have t : ExactThree 0 (g 1) := by
    apply extract (b := g 0) _ h.2.1
    simpa using h.2.2.1.of_dvd (show 3 ∣ 9 by norm_num)
  unfold a
  simpa only [add_zero,show 1+3*(3*q)=9*q+1 by ring] using raise (h.1 1) t

theorem second_phase (q : ℕ) : ExactThree (2*q+1) (a (9*q+4)) := by
  obtain ⟨g,h⟩ := scaled_exists q (3*q+1)
  have t : ExactThree 1 (g 4) := by
    apply extract (b := 2*(3*q+1)*g 0) _ (unit_mul (unit_mul (by norm_num) (by omega)) h.2.1)
    rw [show 3^1*(2*(3*q+1)*g 0)=6*(3*q+1)*g 0 by ring]
    exact (norm_window h).1
  unfold a
  simpa only [show 1+3*(3*q+1)=9*q+4 by ring] using raise (h.1 4) t

theorem third_phase (q : ℕ) : ExactThree (2*q+2) (a (9*q+7)) := by
  obtain ⟨g,h⟩ := scaled_exists q (3*q+2)
  have t : ExactThree 2 (g 7) := by
    have r : ¬3 ∣ (1+2*(3*q+2))^2+2+2*(3*q+2) := by
      rw [show (1+2*(3*q+2))^2+2+2*(3*q+2)=3*(12*q^2+22*q+10)+1 by ring]
      omega
    exact extract (v := 2) (b := ((1+2*(3*q+2))^2+2+2*(3*q+2))*g 0)
      (by rw [← mul_assoc]; exact (norm_window h).2.1) (unit_mul r h.2.1)
  unfold a
  simpa only [show 1+3*(3*q+2)=9*q+7 by ring] using raise (h.1 7) t

/-- The valuation follows a staircase, increasing twice per three successive terms
of the subsequence indexed by 3j+1. -/
theorem staircase (j : ℕ) : ExactThree ((2*j+2)/3) (a (3*j+1)) := by
  let q := j/3
  rcases (show j = 3*q ∨ j = 3*q+1 ∨ j = 3*q+2 by unfold q; omega) with h|h|h
  · rw [show (2*j+2)/3=2*q by omega,show 3*j+1=9*q+1 by omega]
    exact first_phase q
  · rw [show (2*j+2)/3=2*q+1 by omega,show 3*j+1=9*q+4 by omega]
    exact second_phase q
  · rw [show (2*j+2)/3=2*q+2 by omega,show 3*j+1=9*q+7 by omega]
    exact third_phase q

theorem ExactThree.test {r x : ℕ} (h : ExactThree r x) (s : ℕ) :
    3^s ∣ x ↔ s ≤ r := by
  obtain ⟨t,ht,rfl⟩ := h
  constructor
  · intro h
    by_contra! hc
    have d := (pow_dvd_pow 3 (show r+1 ≤ s by omega)).trans h
    rw [pow_succ] at d
    exact ht (Nat.dvd_of_mul_dvd_mul_left (by positivity) d)
  · exact fun e => dvd_mul_of_dvd_left (pow_dvd_pow 3 e) _


/-- The period p works from index N, with no assertion of minimality. -/
def After (m p N : ℕ) : Prop := ∀ n ≥ N, a (n+p) ≡ a n [MOD m]

theorem After.multiple {m p N : ℕ} (h : After m p N) (i : ℕ) : After m (p*i) N := by
  intro n hn
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    rw [mul_add,mul_one,← add_assoc]
    exact (h (n+p*i) (by omega)).trans ih

/-- For a modulus with exactly e+1 factors of 3. -/
def onset (e : ℕ) := 2 + 3*((3*e)/2)

theorem vanishing (e n : ℕ) (hn : n ≡ 1 [MOD 3]) :
    3^(e+1) ∣ a n ↔ onset e ≤ n := by
  have r : n = 3*(n/3)+1 := by
    unfold Nat.ModEq at hn
    omega
  have t := (staircase (n/3)).test (e+1)
  rw [← r] at t
  rw [t,onset]
  omega

theorem stable (e n : ℕ) (hn : ¬ n ≡ 1 [MOD 3]) :
    a (n+2*3^(e+1)) ≡ a n [MOD 3^(e+1)] := by
  have h : n+2*3^(e+1) ≡ n [MOD 3^(e+1)] := by simp [Nat.ModEq]
  apply (parameter h _).trans
  rw [add_comm n (2*3^(e+1))]
  exact double_shift n _ n (sq_power n e hn)

theorem power_period (e : ℕ) : After (3^(e+1)) (2*3^(e+1)) (onset e) := by
  intro n h
  by_cases hn : n ≡ 1 [MOD 3]
  · have hs : n+2*3^(e+1) ≡ 1 [MOD 3] := by
      have t : 3 ∣ 2*3^(e+1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      exact ((t.modEq_zero_nat).add_left n).trans hn
    exact ((vanishing e _ hs).mpr (by omega)).modEq_zero_nat.trans
      ((vanishing e _ hn).mpr h).zero_modEq_nat
  · exact stable e n hn

theorem mixed_period (e d : ℕ) (hd : d.Coprime 3) :
    After (3^(e+1)*d) (2*(3^(e+1)*d)) (onset e) := by
  intro n hn
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (hd.symm.pow_left (e+1))]
  constructor
  · rw [← mul_assoc]
    exact (power_period e).multiple d n hn
  · have t : After d d 0 := fun i _ => pure_period d i hd
    rw [← mul_assoc,mul_comm (2*3^(e+1)) d]
    exact t.multiple _ n (by omega)

/-- No positive period, however large, can start sooner. -/
theorem earliest {e d p N : ℕ} (hp : 0 < p) (h : After (3^(e+1)*d) p N) :
    onset e ≤ N := by
  by_contra! hn
  let b := 1+3*(3*e/2)
  have nb : N ≤ b := by unfold b; unfold onset at hn; omega
  have hb : b ≡ 1 [MOD 3] := by unfold b Nat.ModEq; omega
  have pos : 0 < p*3 := by omega
  have t : b+p*3 ≡ 1 [MOD 3] := by unfold Nat.ModEq at hb ⊢; omega
  have v := (vanishing e _ t).mpr (by unfold onset; unfold b; omega)
  have s := (h.multiple 3 b nb).of_dvd (dvd_mul_right (3^(e+1)) d)
  have w := (vanishing e b hb).mp (Nat.modEq_zero_iff_dvd.mp (s.symm.trans v.modEq_zero_nat))
  unfold onset b at w
  omega

/-- Bala's existence statement with an explicit period and the least starting index. -/
theorem bala (m : ℕ) (hm : 0 < m) :
    ∃ N, After m (2*m) N ∧ ∀ p S, 0 < p → After m p S → N ≤ S := by
  obtain ⟨s,d,hd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 3 (by norm_num)
  have co := (Nat.prime_three.coprime_iff_not_dvd.mpr hd).symm
  cases s with
  | zero =>
    rw [pow_zero,one_mul,mul_comm 2 d]
    have t : After d d 0 := fun i _ => pure_period d i co
    exact ⟨0,t.multiple 2,fun _ _ _ _ => Nat.zero_le _⟩
  | succ e => exact ⟨onset e,mixed_period e d co,fun _ _ hp h => earliest hp h⟩


/-! Changing the weight by three. The terms of order at least two in the
binomial expansion carry one more factor of three than the usual shift. -/
private def wt (n j : ℕ) := n.choose (3*j) * cycles j

private theorem wt_id {j n : ℕ} (hj : 3*j ≤ n) :
    wt n j * (3^j * j.factorial * (n-3*j).factorial) = n.factorial := by
  unfold wt
  calc
    _ = n.choose (3*j) * (3^j * j.factorial * cycles j) * (n-3*j).factorial := by ring
    _ = _ := by rw [factorial_cycles,Nat.choose_mul_factorial_mul_factorial hj]

private theorem mark {i j n : ℕ} (hi : i ≤ j) (hj : 3*j ≤ n) :
    wt n j * j.choose i = wt n i * wt (n-3*i) (j-i) := by
  have a := wt_id (n := n-3*i) (j := j-i) (by omega)
  rw [show n-3*i-3*(j-i) = n-3*j by omega] at a
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 3^j*i.factorial*(j-i).factorial*(n-3*j).factorial
    by positivity)
  calc
    _ = wt n j * (3^j * (j.choose i * i.factorial * (j-i).factorial) *
        (n-3*j).factorial) := by ring
    _ = n.factorial := by rw [Nat.choose_mul_factorial_mul_factorial hi,wt_id hj]
    _ = wt n i * (3^i * i.factorial * (wt (n-3*i) (j-i) *
        (3^(j-i)*(j-i).factorial*(n-3*j).factorial))) := by
      rw [a,wt_id (by omega : 3*i ≤ n)]
    _ = _ := by
      rw [show 3^j=3^i*3^(j-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
      ring

private theorem high_weight (n i : ℕ) : 3*n ∣ 3^(i+2) * wt n (i+2) := by
  have h : (i+2).factorial * 3 ∣ (3*i+5).factorial := by
    have a := factorial_dvd_factorial (show i+2 ≤ 3*i+2 by omega)
    have b : 3 ∣ 3*i+2+1 := ⟨i+1,by ring⟩
    have c := Nat.mul_dvd_mul a b
    rw [mul_comm (3*i+2).factorial,← factorial_succ] at c
    exact c.trans (factorial_dvd_factorial (by omega))
  obtain ⟨r,hr⟩ := h
  have eq : 3^(i+2) * cycles (i+2) = (3*i+5+1)*3*r := by
    apply Nat.eq_of_mul_eq_mul_left (factorial_pos (i+2))
    calc
      _ = 3^(i+2)*(i+2).factorial*cycles (i+2) := by ring
      _ = _ := by rw [factorial_cycles,show 3*(i+2)=3*i+5+1 by omega,
                         factorial_succ (3*i+5),hr]; ring
  cases n with
  | zero => simp [wt,Nat.choose_eq_zero_of_lt (show 0 < 3*(i+2) by omega)]
  | succ n =>
    refine ⟨n.choose (3*i+5)*r,?_⟩
    calc
      _ = (n+1).choose (3*(i+2)) * (3^(i+2)*cycles (i+2)) := by unfold wt; ring
      _ = _ := by
        rw [eq,show 3*(i+2)=3*i+5+1 by omega,← mul_assoc,← mul_assoc,
          ← Nat.add_one_mul_choose_eq]
        ring

private theorem wt_one (n : ℕ) : 3 * wt (n+3) 1 = (n+3)*(n+2)*(n+1) := by
  have t := wt_id (n := n+3) (j := 1) (by omega)
  rw [show n+3-3*1=n by omega,pow_one, factorial_one,mul_one,
    factorial_succ (n+2), factorial_succ (n+1),factorial_succ n] at t
  apply Nat.eq_of_mul_eq_mul_right (factorial_pos n)
  calc
    _ = wt (n+3) 1 * (3 * n.factorial) := by ring
    _ = _ := by rw [t]; ring

private theorem high_order (z n j : ℕ) (hj : 3*j ≤ n) :
    3*n ∣ ∑ i ∈ range (j-1), wt n j *
      (3^(i+2)*z^(j-(i+2))*j.choose (i+2)) := by
  apply Finset.dvd_sum
  intro i hi
  have le : i+2 ≤ j := by have := mem_range.mp hi; omega
  rw [show wt n j * (3^(i+2)*z^(j-(i+2))*j.choose (i+2)) =
      3^(i+2) * (wt n j * j.choose (i+2)) * z^(j-(i+2)) by ring,mark le hj,← mul_assoc]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (high_weight n i) _) _


private theorem difference_term (z n j : ℕ) (hj : 3*j ≤ n) :
    term (z+3) (n+3) (j+1) ≡ term z (n+3) (j+1) +
      (n+3)*(n+2)*(n+1)*term z n j [MOD 3*(n+3)] := by
  let f := fun i => wt (n+3) (j+1) * (3^i * z^(j+1-i) * (j+1).choose i)
  have e : term (z+3) (n+3) (j+1) = (∑ i ∈ range j, f (i+2)) + f 1 + f 0 := by
    change wt (n+3) (j+1)*(z+3)^(j+1) = _
    rw [add_comm z 3,add_pow,Finset.mul_sum,sum_range_succ',sum_range_succ']
    rfl
  have a : f 0 = term z (n+3) (j+1) := by simp [f,term,wt]
  have b : f 1 = (n+3)*(n+2)*(n+1)*term z n j := by
    calc
      _ = 3*(wt (n+3) (j+1) * (j+1).choose 1) * z^j := by
        simp only [f,pow_one,Nat.add_sub_cancel]
        ring
      _ = _ := by
        rw [mark (show 1 ≤ j+1 by omega) (by omega : 3*(j+1) ≤ n+3),
          show n+3-3*1=n by omega,Nat.add_sub_cancel,← mul_assoc,wt_one]
        unfold wt term
        ring
  have t : 3*(n+3) ∣ ∑ i ∈ range j, f (i+2) := by
    have g := high_order z (n+3) (j+1) (by omega)
    rw [Nat.add_sub_cancel] at g
    exact g
  rw [e,a,b]
  apply ((t.modEq_zero_nat.add_right _).add_right _).trans
  rw [zero_add,add_comm _ (term z (n+3) (j+1))]

theorem weight_shift (z n : ℕ) :
    F (z+3) (n+3) ≡ F z (n+3) + (n+3)*(n+2)*(n+1)*F z n [MOD 3*(n+3)] := by
  rw [F,F,F,show (n+3)/3=n/3+1 by omega,
    sum_range_succ' (f := term (z+3) (n+3)),sum_range_succ' (f := term z (n+3)),
    add_assoc,add_comm (term z (n+3) 0),← add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  have t (u : ℕ) : term u (n+3) 0 = 1 := by simp [term,cycles]
  rw [t,t]
  apply Nat.ModEq.add_right
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ZMod.natCast_eq_natCast_iff]
  exact difference_term z n j (by have := mem_range.mp hj; omega)


private theorem mul3 {m x y : ℕ} (h : x ≡ y [MOD 3]) :
    (m : ZMod (3*m)) * x = m*y := by
  have h' := h.mul_right' m
  rw [← ZMod.natCast_eq_natCast_iff] at h'
  push_cast at h'
  rw [mul_comm (m : ZMod (3*m)),h']
  ring

private theorem vanish3 {m : ℕ} (hm : 3 ∣ m) :
    3 * (m : ZMod (3*m)) = 0 ∧ (m : ZMod (3*m))^2 = 0 := by
  constructor
  · exact_mod_cast ZMod.natCast_self (3*m)
  · rw [sq,← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact Nat.mul_dvd_mul hm (dvd_refl m)

private theorem plus_two (m z : ℕ) (hm : 3 ∣ m) (hp : 3 ≤ m) :
    (F z (m+2) : ZMod (3*m)) = F z m := by
  have h : F z (m-2) ≡ F z (m-1) [MOD 3] := by
    have e : m-2 ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
    rw [← ZMod.natCast_eq_natCast_iff] at e ⊢
    rw [show m-1=m-2+1 by omega,jump,e]
    simp
  have eq := mul3 (m := m) h
  rw [jump (3*m) z (m+1),jump (3*m) z m,show m+1-2=m-1 by omega]
  push_cast
  linear_combination ((z : ZMod (3*m))*(F z (m-1)+(F z (m-2) : ZMod (3*m)))) *
    (vanish3 hm).2 - (z : ZMod (3*m))*eq

private theorem plus_five (m z : ℕ) (hm : 3 ∣ m) (hp : 3 ≤ m) :
    (F z (m+5) : ZMod (3*m)) = (1+20*(z : ZMod (3*m)))*F z m := by
  rw [step z (m+2),step z (m+1),step z m]
  push_cast
  rw [plus_two m z hm hp,jump (3*m) z m]
  obtain ⟨t,q⟩ := vanish3 hm
  let x := (z : ZMod (3*m)) * F z m
  let y := ((m : ZMod (3*m))-1) * (z : ZMod (3*m))^2 * F z (m-2)
  linear_combination (3*x+(m+5)*y)*q + (5*x+2*y)*t

private theorem weight_link (m : ℕ) (hm : 3 ∣ m) (hp : 3 ≤ m) :
    (F (m+5) m : ZMod (3*m)) = (1+(m : ZMod (3*m)))*F (m+2) m := by
  have e : (m-3+2)*(m-3+1)*F (m+2) (m-3) ≡ F (m+2) m [MOD 3] := by
    have h := (shift (m+2) 3 (m-3)).of_dvd (dvd_refl 3)
    rw [show 3+(m-3)=m by omega, step (m+2) 0,F2,F0] at h
    apply Nat.ModEq.trans _ h.symm
    apply Nat.ModEq.mul_right
    have r : m-3+1 ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
    have s : m-3+2 ≡ 2 [MOD 3] := by unfold Nat.ModEq; omega
    exact (s.mul r).trans (by unfold Nat.ModEq; simp only [mul_one, zero_add]; omega)
  have h := weight_shift (m+2) (m-3)
  rw [Nat.sub_add_cancel hp,← ZMod.natCast_eq_natCast_iff] at h
  have t := mul3 (m := m) e
  push_cast at h t
  linear_combination h + t


/-- Two fixed positions detect a missing factor of three in any candidate period. -/
theorem witness (p : ℕ) (h : 3 ∣ p) (hp : 3 ≤ p) :
    a (p+5) ≡ (101+p)*a (p+2) [MOD 3*p] := by
  rw [← ZMod.natCast_eq_natCast_iff,a,a,Nat.cast_mul,plus_five p (p+5) h hp,
    plus_two p (p+2) h hp,weight_link p h hp]
  push_cast
  obtain ⟨t,q⟩ := vanish3 h
  linear_combination ((F (p+2) p : ZMod (3*p)))*(40*t+20*q)

private theorem unit_three (z n : ℕ) (hz : ¬ z ≡ 1 [MOD 3]) :
    F z n ^ 2 ≡ 1 [MOD 3] := by
  induction n using induction3 with
  | h0 | h1 | h2 => simp [Nat.ModEq]
  | hs n h _ =>
    rw [add_comm n 3]
    apply ((shift z 3 n).pow 2).trans
    rw [mul_pow]
    simpa only [one_mul] using (sq_three z hz).mul h

private theorem period_three {e p N : ℕ} (h : After (3^(e+1)) p N) : 3 ∣ p := by
  by_contra h3
  let n := 3*N+4
  have hn : n ≡ 1 [MOD 3] := by unfold n Nat.ModEq; omega
  have hn' : ¬ n+p ≡ 1 [MOD 3] := by unfold Nat.ModEq at hn ⊢; omega
  have he := (h n (by unfold n; omega)).of_dvd (show 3 ∣ 3^(e+1) from
    dvd_pow_self 3 (Nat.succ_ne_zero _))
  have s : 3 ∣ a n := (vanishing 0 n hn).mpr (by unfold n onset; omega)
  have t := ((he.trans s.modEq_zero_nat).pow 2).symm.trans (unit_three _ _ hn')
  norm_num [Nat.ModEq] at t

private theorem repeat_unit {n : ℕ} (hn : ¬ n ≡ 1 [MOD 3]) (e r : ℕ) :
    a (n+2*3^(e+1)*r) ≡ a n [MOD 3^(e+1)] := by
  induction r with
  | zero => simp [Nat.ModEq]
  | succ r ih =>
    rw [mul_add,mul_one,← add_assoc]
    have d : 3 ∣ 2*3^(e+1)*r :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _) _
    have g : n+2*3^(e+1)*r ≡ n [MOD 3] := d.modEq_zero_nat.add_left _
    exact (stable e _ (fun a => hn (g.symm.trans a))).trans ih

private theorem pull_back {e p N : ℕ} (h : After (3^(e+1)) p N)
    (n : ℕ) (hn : ¬ n ≡ 1 [MOD 3]) : a (p+n) ≡ a n [MOD 3^(e+1)] := by
  have hp := period_three h
  have hs : ¬ p+n ≡ 1 [MOD 3] := by unfold Nat.ModEq at hn ⊢; omega
  have e1 : N ≤ 2*3^(e+1)*N := Nat.le_mul_of_pos_left N (by positivity)
  have g := h (n+2*3^(e+1)*N) (by omega)
  rw [show n+2*3^(e+1)*N+p=p+n+2*3^(e+1)*N by ring] at g
  exact (repeat_unit hs e N).symm.trans (g.trans (repeat_unit hn e N))

private theorem two_five : a 2 = 1 ∧ a 5 = 101 := by
  constructor
  · exact F2 _
  · unfold a
    rw [step 5 2,step 5 1,step 5 0,F2,F1,F0]

theorem least_power_period {e p N : ℕ} (hp : 0 < p) (h : After (3^(e+1)) p N) :
    2*3^(e+1) ∣ p := by
  have v := period_three h
  have e2 := pull_back h 2 (by norm_num [Nat.ModEq])
  have e5 := pull_back h 5 (by norm_num [Nat.ModEq])
  rw [two_five.1] at e2
  rw [two_five.2] at e5
  have witness' := witness p v (by omega)
  have dv (j : ℕ) (hj : j ≤ e+1) : 3^j ∣ p := by
    induction j with
    | zero => simp
    | succ j ih =>
      have d := ih (by omega)
      have w : 3^(j+1) ∣ 3*p := by rw [pow_succ']; exact Nat.mul_dvd_mul_left 3 d
      have k := pow_dvd_pow 3 hj
      have eq := ((e5.of_dvd k).symm.trans (witness'.of_dvd w)).trans
        ((e2.of_dvd k).mul_left (101+p))
      rw [mul_one] at eq
      rw [← Nat.modEq_zero_iff_dvd]
      exact Nat.ModEq.add_left_cancel' 101 (by simpa using eq.symm)
  have even : 2 ∣ p := by
    by_contra hn
    have eq := e2.of_dvd (show 3 ∣ 3^(e+1) from dvd_pow_self 3 (by omega))
    have r : p+2=5+2*3^(0+1)*(p/6) := by norm_num; omega
    rw [r] at eq
    have a5 := repeat_unit (n := 5) (by norm_num [Nat.ModEq]) 0 (p/6)
    rw [two_five.2] at a5
    have := eq.symm.trans a5
    norm_num [Nat.ModEq] at this
  exact ((show Nat.Coprime 2 3 by norm_num).pow_right _).mul_dvd_of_dvd_of_dvd even
    (dv _ le_rfl)


/-- Both parameters are sharp. Every positive period is a multiple of the one
displayed here, and none can start before the same cut. -/
theorem classification (e p N : ℕ) (hp : 0 < p) :
    After (3^(e+1)) p N ↔ 2*3^(e+1) ∣ p ∧ onset e ≤ N := by
  constructor
  · intro h
    refine ⟨least_power_period hp h,earliest (d := 1) hp ?_⟩
    simpa using h
  · rintro ⟨⟨r,rfl⟩,hN⟩
    exact fun n hn => (power_period e).multiple r n (hN.trans hn)

theorem nine (p N : ℕ) (hp : 0 < p) :
    After 9 p N ↔ 18 ∣ p ∧ 5 ≤ N := classification 1 p N hp

#print axioms oeis
#print axioms shift
#print axioms cube_step
#print axioms pure_period
#print axioms staircase
#print axioms vanishing
#print axioms mixed_period
#print axioms earliest
#print axioms bala
#print axioms weight_shift
#print axioms witness
#print axioms classification
#print axioms nine

end BalaPeriod
end
