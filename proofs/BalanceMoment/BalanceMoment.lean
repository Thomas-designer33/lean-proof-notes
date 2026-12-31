/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A256075. A square-sum certificate for the least 1-to-9
  balanced numeral and a parity obstruction for all ten digits.
-/
module
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace BalanceMoment

def value (a b c d e f g h i : ℤ) :=
  100000000*a+10000000*b+1000000*c+100000*d+10000*e+1000*f+100*g+10*h+i

def balanced (a b c d _e f g h i : ℤ) :=
  4*a+3*b+2*c+d=f+2*g+3*h+4*i

def candidates := {v : ℤ | ∃ a b c d e f g h i : ℤ,
  [a,b,c,d,e,f,g,h,i].Perm [1,2,3,4,5,6,7,8,9] ∧ balanced a b c d e f g h i ∧
  v=value a b c d e f g h i}

variable {a b c d e f g h i : ℤ}

def cost (a b c d e f g h i : ℤ) :=
  (a-11)^2+(b-10)^2+(c-9)^2+(d-8)^2+(e-7)^2+(f-6)^2+(g-5)^2+(h-4)^2+(i-3)^2

theorem energy (p : [a,b,c,d,e,f,g,h,i].Perm [1,2,3,4,5,6,7,8,9])
    (t : balanced a b c d e f g h i) : cost a b c d e f g h i=156 := by
  have h₁ := p.sum_eq
  have h₂ := (p.map (fun x => x^2)).sum_eq
  norm_num at h₁ h₂
  unfold cost
  unfold balanced at t
  linear_combination h₂-14*h₁-2*t

lemma close {x : ℤ} (u : x^2≤3) : -1≤x ∧ x≤1 := by
  constructor
  · by_contra! h
    nlinarith [show x≤ -2 by omega]
  · by_contra! h
    nlinarith [show 2≤x by omega]

lemma forced (p : [(1:ℤ),3,7,d,e,f,g,h,i].Perm [1,2,3,4,5,6,7,8,9])
    (t : cost 1 3 7 d e f g h i=156) :
    d=9 ∧ e=8 ∧ f=6 ∧ g=5 ∧ h=4 ∧ i=2 := by
  unfold cost at t
  have z := sq_nonneg (d-8)
  have y := sq_nonneg (e-7)
  have x := sq_nonneg (f-6)
  have w := sq_nonneg (g-5)
  have v := sq_nonneg (h-4)
  have u := sq_nonneg (i-3)
  have bd := close (x:=d-8) (by linarith)
  have be := close (x:=e-7) (by linarith)
  have bf := close (x:=f-6) (by linarith)
  have bg := close (x:=g-5) (by linarith)
  have bh := close (x:=h-4) (by linarith)
  have bi := close (x:=i-3) (by linarith)
  have r := p.mem_iff.mpr (show (9:ℤ)∈[1,2,3,4,5,6,7,8,9] by simp)
  have s := p.mem_iff.mpr (show (8:ℤ)∈[1,2,3,4,5,6,7,8,9] by simp)
  have j := p.mem_iff.mpr (show (2:ℤ)∈[1,2,3,4,5,6,7,8,9] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r s j
  have hd : d=9 := by omega
  have he : e=8 := by omega
  have hi : i=2 := by omega
  rw [hd,he,hi] at t
  have m : (f-6)^2=0 := by linarith
  have n : (g-5)^2=0 := by linarith
  have o : (h-4)^2=0 := by linarith
  rw [sq_eq_zero_iff] at m n o
  omega

theorem least : IsLeast candidates 137986542 := by
  constructor
  · refine ⟨1,3,7,9,8,6,5,4,2,?_,by norm_num [balanced],by norm_num [value]⟩
    apply List.perm_iff_count.mpr
    intro n
    simp only [List.count_cons,List.count_nil]
    ac_rfl
  · rintro v ⟨a,b,c,d,e,f,g,h,i,p,t,rfl⟩
    unfold value
    have u : ∀ k∈[a,b,c,d,e,f,g,h,i], 1≤k := by
      intro k hk
      have r := p.mem_iff.mp hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at r
      omega
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] at u
    have q := energy p t
    by_contra! l
    have ha : a=1 := by omega
    subst a
    have r := q
    unfold cost at r
    have z := sq_nonneg (d-8)
    have y := sq_nonneg (e-7)
    have x := sq_nonneg (f-6)
    have w := sq_nonneg (g-5)
    have v := sq_nonneg (h-4)
    have j := sq_nonneg (i-3)
    have hb : b=3 := by
      have m : 3≤b := by
        by_contra! h
        nlinarith only [r,z,y,x,w,v,j,sq_nonneg (c-9),show b≤2 by omega,
          mul_self_nonneg (b-2)]
      omega
    subst b
    have hc : c=7 := by
      have m : 7≤c := by
        by_contra! h
        nlinarith only [r,z,y,x,w,v,j,show c≤6 by omega,mul_self_nonneg (c-6)]
      omega
    subst c
    have := forced p q
    omega

theorem ten {j : ℤ} (p : [a,b,c,d,e,f,g,h,i,j].Perm [0,1,2,3,4,5,6,7,8,9]) :
    9*a+7*b+5*c+3*d+e ≠ f+3*g+5*h+7*i+9*j := by
  have t := p.sum_eq
  norm_num at t
  omega

#print axioms energy
#print axioms least
#print axioms ten

end BalanceMoment
end
