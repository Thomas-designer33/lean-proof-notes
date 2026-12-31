/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Two weighted greedy triples. OEIS A304497 and A304500, Clark Kimberling.
  The same count works for both weights. Start with the minimum rule itself.
-/
module
public import TwoSubscripts

@[expose] public section
open TwoSubscripts
namespace TripleRows

variable {x c : ℕ → ℕ} {w : Bool}

/-- At step i of the interleaved stream only completed pairs have a third term. -/
def used (x c : ℕ → ℕ) (i t : ℕ) :=
  (∃ j<i, x j=t) ∨ (∃ j<i/2, c j=t)

structure Greedy (x c : ℕ → ℕ) : Prop where
  positive (i : ℕ) : 1≤x i
  fresh (i : ℕ) : ¬used x c i (x i)
  least (i t : ℕ) : 0<t → t<x i → used x c i t

lemma Greedy.mono (g : Greedy x c) : StrictMono x := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_contra! h
  apply g.fresh (i+1)
  rcases h.eq_or_lt with e|e
  · exact Or.inl ⟨i,by omega,e.symm⟩
  rcases g.least i _ (g.positive _) e with ⟨j,l,hj⟩|⟨j,l,hj⟩
  · exact Or.inl ⟨j,by omega,hj⟩
  · exact Or.inr ⟨j,by omega,hj⟩

lemma Greedy.pair (g : Greedy x c) (m : StrictMono c)
    (h : ∀ i, x (2*i+1)<c i) : Pair c x := by
  refine ⟨m,g.mono,fun i => (g.positive _).trans (h i).le,?_,?_,?_⟩
  · have := g.positive 0
    by_contra! ne
    rcases g.least 0 1 (by omega) (by omega) with ⟨i,hi,_⟩|⟨i,hi,_⟩ <;> omega
  · intro i j e
    have l := g.mono.lt_iff_lt.mp ((h i).trans_eq e)
    exact g.fresh j (Or.inr ⟨i,by omega,e⟩)
  · intro t ht
    have l := stretch g.mono 0 t
    rw [zero_add] at l
    have := g.positive 0
    rcases g.least t t ht (by omega) with ⟨i,_,e⟩|⟨i,_,e⟩
    · exact Or.inr ⟨i,e⟩
    · exact Or.inl ⟨i,e⟩

structure Weighted (x c : ℕ → ℕ) (w : Bool) : Prop extends Greedy x c where
  rule (n : ℕ) : c n=x (2*n)+x (2*n+1)+(if w then x (2*n+1) else x (2*n))

def Fits (c : ℕ → ℕ) (w : Bool) (q : ℕ) :=
  7*q+(if w then 4 else 3)≤c q ∧ c q≤7*q+6

def Bounds (x c : ℕ → ℕ) (w : Bool) (n : ℕ) :=
  (7*n+1≤3*x (2*n) ∧ 3*x (2*n)≤7*n+(if w then 4 else 5)) ∧
  (7*n+5≤3*x (2*n+1) ∧ 3*x (2*n+1)≤7*n+8) ∧ Fits c w n

variable (g : Weighted x c w)
include g

lemma gap (q : ℕ) : c q+6≤c (q+1) := by
  rw [g.rule,g.rule,mul_add,mul_one]
  have := stretch g.mono (2*q) 2
  have u := stretch g.mono (2*q+1) 2
  rw [show 2*q+1+2=2*q+2+1 by omega] at u
  split <;> omega

theorem partition : Pair c x := by
  apply g.toGreedy.pair
  · exact strictMono_nat_of_lt_succ fun n => by have := gap g n;omega
  · intro n;rw [g.rule];have := g.positive (2*n);omega

lemma first : x 0=1 ∧ x 1=2 := by
  have t:=partition g
  refine ⟨t.start,t.rank 0 1 (by intro j l;omega) ?_⟩
  have l:=g.mono (show 0<1 by omega)
  rw [g.rule, mul_zero,zero_add]
  have := t.start
  omega

theorem row {q r : ℕ} (f : Fits c w q) (hr : r<6) :
    x (6*q+r)=7*q+r+1+(if c q≤7*q+r+1 then 1 else 0) := by
  have t:=partition g
  unfold Fits at f
  split
  · rw [t.rank (q+1) (6*q+r) _ _]
    · omega
    · intro i hi
      have := t.left.monotone (show i≤q by omega)
      omega
    · have := gap g q
      split at f <;> omega
  · rw [t.rank q (6*q+r) _ _]
    · omega
    · intro i hi
      have := t.left.monotone (show i+1≤q from hi)
      have := gap g i
      omega
    · omega

theorem bounds (n : ℕ) : Bounds x c w n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · subst n
      unfold Bounds Fits
      rw [g.rule,mul_zero,zero_add,(first g).1,(first g).2]
      split <;> omega
    let q := n/3
    let r := 2*(n%3)
    have e : 2*n=6*q+r := by unfold q r;omega
    have l : r<5 := by unfold r;omega
    have f := (ih q (by unfold q;omega)).2.2
    have u := row g f (show r<6 by omega)
    have v := row g f (show r+1<6 by omega)
    rw [←add_assoc] at v
    unfold Bounds Fits
    rw [g.rule,e,u,v]
    unfold Fits at f
    by_cases h : w=true
    · simp only [ite_eq_left h] at f ⊢
      split <;> split <;> omega
    · simp only [ite_eq_right h] at f ⊢
      split <;> split <;> omega

theorem A304497 (h : w=false) (n : ℕ) :
    (1≤3*x (2*n)-7*n ∧ 3*x (2*n)-7*n≤5) ∧
    (5≤3*x (2*n+1)-7*n ∧ 3*x (2*n+1)-7*n≤8) ∧
    (3≤c n-7*n ∧ c n-7*n≤6) := by
  have b := bounds g n
  simp only [Bounds,Fits,h,Bool.false_eq_true,ite_false] at b
  omega

theorem A304500 (h : w=true) (n : ℕ) :
    (1≤3*x (2*n)-7*n ∧ 3*x (2*n)-7*n≤4) ∧
    (5≤3*x (2*n+1)-7*n ∧ 3*x (2*n+1)-7*n≤8) ∧
    (4≤c n-7*n ∧ c n-7*n≤6) := by
  have b := bounds g n
  simp only [Bounds,Fits,h,ite_true] at b
  omega

#print axioms partition
#print axioms row
#print axioms bounds
#print axioms A304497
#print axioms A304500
end TripleRows
end
