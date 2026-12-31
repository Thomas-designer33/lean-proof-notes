/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The three second-difference complementary equations of Clark Kimberling:
  A305329, A305129 and the title (two summands) of A305330.
  We give a uniform error bound for consecutive ratios.
-/
module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Function Filter Topology
namespace SparseComplement

def gap (a : ℕ → ℕ) (n : ℕ) := a (n+1)-a n

/-- The two increasing lists cover the positive integers. The proof
does not require disjointness once the first complementary value is fixed. -/
structure Data (a b c : ℕ → ℕ) : Prop where
  a0 : a 0=1
  a1 : a 1=2
  b0 : b 0=3
  order : StrictMono b
  cover (x : ℕ) : 0<x → (∃ i, a i=x) ∨ ∃ j, b j=x
  large (n : ℕ) : 3 ≤ c n
  law (n : ℕ) : a (n+1+1)+a n=2*a (n+1)+c n

variable {a b c : ℕ → ℕ} (h : Data a b c)
include h

lemma asc : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => rw [h.a0,h.a1];omega
  | succ n ih => have := h.law n;have := h.large n;omega

lemma addGap (n : ℕ) : a (n+1)=a n+gap a n := by
  have : a n<a (n+1) := asc h (Nat.lt_succ_self n)
  unfold gap
  omega

lemma second (n : ℕ) : gap a (n+1)=gap a n+c n := by
  have t:=h.law n
  have := addGap h n
  have := addGap h (n+1)
  omega

lemma separated {x y : ℕ} (hx : 3≤x) (e : ∃ i, a i=x) (f : ∃ j, a j=y) (u : x<y) :
    x+3<y := by
  obtain ⟨i,rfl⟩ := e
  obtain ⟨j,rfl⟩ := f
  have ij := (asc h).lt_iff_lt.mp u
  have g := (asc h).monotone (show i+1 ≤ j from ij)
  obtain _|i := i
  · rw [h.a0] at hx;omega
  have := second h i
  have := h.large i
  have : a i<a (i+1) := asc h (Nat.lt_succ_self i)
  have := addGap h i
  have := addGap h (i+1)
  omega

lemma skipped (n x : ℕ) (l : b n<x) (r : x<b (n+1)) : ∃ i, a i=x := by
  rcases h.cover x (by omega) with t | ⟨j,rfl⟩
  · exact t
  · have := h.order.lt_iff_lt.mp l
    have := h.order.lt_iff_lt.mp r
    omega

lemma small (n : ℕ) : b n+1 ≤ b (n+1) ∧ b (n+1) ≤ b n+2 := by
  refine ⟨h.order (Nat.lt_succ_self _),?_⟩
  by_contra! e
  have k := h.order.monotone (Nat.zero_le n)
  rw [h.b0] at k
  have t := separated h (by omega : 3 ≤ b n+1)
    (skipped h n (b n+1) (by omega) (by omega))
    (skipped h n (b n+2) (by omega) (by omega)) (by omega)
  omega

lemma pair (n : ℕ) : b n+2 ≤ b (n+1+1) ∧ b (n+1+1) ≤ b n+3 := by
  have u := small h n
  have v := small h (n+1)
  refine ⟨by omega,?_⟩
  by_contra! e
  have k := h.order.monotone (Nat.zero_le n)
  rw [h.b0] at k
  have t := separated h (by omega : 3 ≤ b n+1)
    (skipped h n (b n+1) (by omega) (by omega))
    (skipped h (n+1) (b (n+1)+1) (by omega) (by omega)) (by omega)
  omega

def Conclusion (a c : ℕ → ℕ) (d : ℕ) :=
  (∀ n, c (n+1)-c n=d ∨ c (n+1)-c n=d+1) ∧
  Tendsto (gap a) atTop atTop ∧
  Tendsto (fun n => (a (n+1):ℝ) / a n) atTop (𝓝 1)

lemma bounds (inc : ∀ n, c n+1≤c (n+1) ∧ c (n+1)≤c n+3) (n : ℕ) :
    n+1 ≤ c n ∧ c n≤c 0+3*n ∧
    n^2+n+2≤2*gap a n ∧ gap a n≤(c 0+3)*(n+1)^2 ∧ n^3≤6*a n := by
  induction n with
  | zero =>
    have e : gap a 0=1 := by simp [gap,h.a0,h.a1]
    have := h.large 0
    norm_num [e,h.a0]
    omega
  | succ n ih =>
    obtain ⟨u,v,w,y,z⟩:=ih
    have g:=inc n
    rw [second h n,addGap h n]
    refine ⟨by omega,by omega,?_,?_,?_⟩ <;> nlinarith

theorem common (d : ℕ) (hd : 1≤d ∧ d≤2)
    (steps : ∀ n, c n+d≤c (n+1) ∧ c (n+1)≤c n+d+1) : Conclusion a c d := by
  have inc (n : ℕ) : c n+1≤c (n+1) ∧ c (n+1)≤c n+3 := by
    have := steps n
    omega
  refine ⟨fun n => by have := steps n;omega,?_,?_⟩
  · apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    have := bounds h inc n
    nlinarith [Nat.le_self_pow (by omega : 2≠0) n]
  let K := 24*(c 0+3)
  have z : Tendsto (fun n : ℕ => (1:ℝ)+(K:ℝ)/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (K:ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z ?_ ?_
  · filter_upwards with n
    have g := (asc h).monotone (Nat.zero_le n)
    rw [h.a0] at g
    have p : 0<(a n:ℝ) := by exact_mod_cast (show 0<a n by omega)
    rw [le_div_iff₀ p,one_mul]
    exact_mod_cast (asc h (Nat.lt_succ_self n)).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨_,_,_,u,v⟩:=bounds h inc n
    have r : gap a n*n≤K*a n := by
      have j : (n+1)^2≤4*n^2 := by nlinarith
      have l := u.trans (Nat.mul_le_mul_left (c 0+3) j)
      unfold K
      nlinarith [Nat.mul_le_mul_right n l,Nat.mul_le_mul_left (c 0+3) v]
    have g := (asc h).monotone (Nat.zero_le n)
    rw [h.a0] at g
    have p : 0<(a n:ℝ) := by exact_mod_cast (show 0<a n by omega)
    have q : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [addGap h n,Nat.cast_add,add_div,div_self p.ne',add_le_add_iff_left,div_le_div_iff₀ p q]
    exact_mod_cast r

theorem single (s : ℕ) (e : ∀ n, c n=b (n+s)) : Conclusion a c 1 := by
  apply common h 1 (by omega)
  intro n
  rw [e,e,show n+1+s=n+s+1 by omega]
  have := small h (n+s)
  omega

theorem adjacent (s : ℕ) (e : ∀ n, c n=b (n+s)+b (n+s+1)) : Conclusion a c 2 := by
  apply common h 2 (by omega)
  intro n
  rw [e,e,show n+1+s=n+s+1 by omega]
  have := pair h (n+s)
  omega

#print axioms small
#print axioms pair
#print axioms bounds
#print axioms common
#print axioms single
#print axioms adjacent
end SparseComplement
end
