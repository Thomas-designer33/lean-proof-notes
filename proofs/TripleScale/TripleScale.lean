/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The three multiplier-three equations A295138, A295139, A295140.
  Complementarity bounds the gaps in the case of a negative contribution.
-/
module
public import RankSeries

@[expose] public section
noncomputable section
open RankSeries Filter Topology
namespace TripleScale
variable {a b : ℕ → ℕ} {s m : ℕ} {f : ℕ → ℕ}

/-- A simultaneous growth argument. No prior sparsity assumption. -/
theorem negative (g : Complement a b) (hm : 2≤m) (hf : Monotone f)
    (rec : ∀ n, a (n+2)+b (n+s)=m*a n+f n)
    (lo : a 0≤s+3) (hi : s+3≤a 1)
    (v : a 1+2≤a 2) (w : a 2+2≤a 3) (w' : a 3+2≤a 4) : Sparse a 1 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases H : k≤3
    · rcases show k=1 ∨ k=2 ∨ k=3 by omega with rfl|rfl|rfl <;> assumption
    obtain ⟨n,e⟩:=Nat.exists_eq_add_of_le (show 2≤k by omega)
    rw [add_comm] at e
    have nn : 2≤n := by omega
    have bound (j : ℕ) (u : 1≤j) (l : j≤k) : 2*j+s+1≤a j := by
      induction j,u using Nat.le_induction with
      | base => omega
      | succ j hj h =>
        have := ih j (by omega) hj
        have := h (by omega)
        omega
    have high:=bound (n+2) (by omega) (by omega)
    have upper : b (n+s)≤2*n+s+2 := by
      have:=g.cross (n+1) (n+s)
      have:=bound (n+1) (by omega) (by omega)
      omega
    have small : b (n+1+s)≤b (n+s)+2 := by
      by_contra! h
      have between (x : ℕ) (h₁ : b (n+s)<x) (h₂ : x<b (n+1+s)) :
          ∃ i, a i=x := by
        rcases g.cover x (by omega) with t | ⟨i,rfl⟩
        · exact t
        have := g.right.lt_iff_lt.mp h₁
        have := g.right.lt_iff_lt.mp h₂
        omega
      obtain ⟨i,p⟩:=between (b (n+s)+1) (by omega) (by omega)
      obtain ⟨j,q⟩:=between (b (n+s)+2) (by omega) (by omega)
      have t:=firstBound g (n+s)
      have one := g.left.lt_iff_lt.mp (show a 0<a i by omega)
      have lt := g.left.lt_iff_lt.mp (show a i<a j by omega)
      have last := g.left.lt_iff_lt.mp (show a j<a (n+2) by omega)
      have := ih i (by omega) one
      have := g.left.monotone (show i+1≤j from lt)
      omega
    have r:=rec n
    have r':=rec (n+1)
    have m':=Nat.mul_le_mul_left m (ih n (by omega) (by omega))
    rw [mul_add] at m'
    have f':=hf (show n≤n+1 by omega)
    rw [e,show n+2+1=n+1+2 by omega]
    omega

lemma subtractTerm (r : ℕ) (rec : ∀ n, a (n+2)+b n=3*a n+4)
    (S : HasSum (fun n : ℕ => (b (r+2*n):ℝ)*(1/3:ℝ)^n) (W b 2 (1/3) r)) :
    Strand a 2 (1/3) r (a r+1/3*(6-W b 2 (1/3) r)) := by
  have v : HasSum (fun n : ℕ => 4*(1/3:ℝ)^n) 6 := by
    have t:=(hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/3) (by norm_num)).mul_left 4
    norm_num at t
    exact t
  apply telescope r (f:=fun n => (4:ℝ)-b n)
  · intro n
    have e : (a (n+2):ℝ)+b n=3*a n+4 := by exact_mod_cast rec n
    linarith
  · apply (v.sub S).congr_fun
    intro n
    rw [sub_mul]

variable (g : Complement a b) (e₀ : a 0=1)
include g e₀

theorem A295138 (e₁ : a 1=2) (rec : ∀ n, a (n+2)=3*a n+b (n+1)) :
    Two a 3 14507 14508 20678 20679 10000 := by
  have b₁ : b 1=4 := g.rank (i:=1) (by omega)
    (by have q:=rec 0; have t:=firstBound g 1;norm_num [e₀] at q ⊢;omega)
  have e₂ : a 2=7 := by simpa [e₀,b₁] using rec 0
  have b₂ : b 2=5 := g.rank (i:=1) (by omega) (by norm_num [e₂])
  have e₃ : a 3=11 := by simpa [e₁,b₂] using rec 1
  have b₃ : b 3=6 := g.rank (i:=1) (by omega) (by norm_num [e₂])
  have e₄ : a 4=27 := by simpa [e₂,b₃] using rec 2
  have s : Sparse a 4 := singleSparse g rec (by omega) (by omega)
  have z : 0<(1:ℝ)/3 := by norm_num
  have u : (1:ℝ)/3<1 := by norm_num
  have M : ((3:ℕ):ℝ)*(1/3)=1 := by norm_num
  obtain ⟨h₀,c₀⟩:=estimate g s (by omega : 0<2) z u (1) (by omega)
  obtain ⟨h₁,c₁⟩:=estimate g s (by omega : 0<2) z u (2) (by omega)
  have f:=oneTerm rec M 0 h₀
  have h:=oneTerm rec M 1 h₁
  norm_num [weight,err,cut,e₀,e₁,e₂,e₃,e₄] at c₀ c₁
  norm_num [e₀,e₁] at f h
  refine two z M f h (by linarith) (by linarith) ?_ ?_ <;>
    rw [Between,lt_div_iff₀ (by linarith),div_lt_iff₀ (by linarith)] <;>
    norm_num <;> constructor <;> linarith

theorem A295139 (e₁ : a 1=2) (rec : ∀ n, a (n+2)=3*a n+b (n+0)) :
    Two a 3 15240 15241 19683 19684 10000 := by
  have b₀ : b 0=3 := g.rank (i:=1) (by omega)
    (by have q:=rec 0; have t:=g.bp 0;norm_num [e₀] at q ⊢;omega)
  have e₂ : a 2=6 := by simpa [e₀,b₀] using rec 0
  have b₁ : b 1=4 := g.rank (i:=1) (by omega) (by norm_num [e₂])
  have e₃ : a 3=10 := by simpa [e₁,b₁] using rec 1
  have b₂ : b 2=5 := g.rank (i:=1) (by omega) (by norm_num [e₂])
  have e₄ : a 4=23 := by simpa [e₂,b₂] using rec 2
  have b₃ : b 3=7 := g.rank (i:=2) (by omega) (by norm_num [e₃])
  have e₅ : a 5=37 := by simpa [e₃,b₃] using rec 3
  have s : Sparse a 5 := singleSparse g rec (by omega) (by omega)
  have z : 0<(1:ℝ)/3 := by norm_num
  have u : (1:ℝ)/3<1 := by norm_num
  have M : ((3:ℕ):ℝ)*(1/3)=1 := by norm_num
  obtain ⟨h₀,c₀⟩:=estimate g s (by omega : 0<2) z u (0) (by omega)
  obtain ⟨h₁,c₁⟩:=estimate g s (by omega : 0<2) z u (1) (by omega)
  have f:=oneTerm rec M 0 h₀
  have h:=oneTerm rec M 1 h₁
  norm_num [weight,err,cut,e₀,e₁,e₂,e₃,e₄,e₅] at c₀ c₁
  norm_num [e₀,e₁] at f h
  refine two z M f h (by linarith) (by linarith) ?_ ?_ <;>
    rw [Between,lt_div_iff₀ (by linarith),div_lt_iff₀ (by linarith)] <;>
    norm_num <;> constructor <;> linarith

theorem A295140 (e₁ : a 1=3) (rec : ∀ n, a (n+2)+b n=3*a n+4) :
    Two a 3 19892 19893 15081 15082 10000 := by
  have b₀ : b 0=2 := g.rank (i:=0) (by omega) (by norm_num [e₁])
  have e₂ : a 2=5 := by have t:=rec 0;norm_num [e₀,b₀] at t;omega
  have b₁ : b 1=4 := g.rank (i:=1) (by omega) (by norm_num [e₂])
  have e₃ : a 3=9 := by have t:=rec 1;norm_num [e₁,b₁] at t;omega
  have b₂ : b 2=6 := g.rank (i:=2) (by omega) (by norm_num [e₃])
  have e₄ : a 4=13 := by have t:=rec 2;norm_num [e₂,b₂] at t;omega
  have b₃ : b 3=7 := g.rank (i:=2) (by omega) (by norm_num [e₃])
  have e₅ : a 5=24 := by have t:=rec 3;norm_num [e₃,b₃] at t;omega
  have b₄ : b 4=8 := g.rank (i:=2) (by omega) (by norm_num [e₃])
  have e₆ : a 6=35 := by have t:=rec 4;norm_num [e₄,b₄] at t;omega
  have sp : Sparse a 1 := negative g (s:=0) (m:=3) (f:=fun _ => 4) (by omega)
    monotone_const rec (by omega) (by omega) (by omega) (by omega) (by omega)
  have s : Sparse a 6 := fun i hi => sp i (by omega)
  have z : 0<(1:ℝ)/3 := by norm_num
  have u : (1:ℝ)/3<1 := by norm_num
  have M : ((3:ℕ):ℝ)*(1/3)=1 := by norm_num
  obtain ⟨h₀,c₀⟩:=estimate g s (by omega : 0<2) z u (0) (by omega)
  obtain ⟨h₁,c₁⟩:=estimate g s (by omega : 0<2) z u (1) (by omega)
  have f:=subtractTerm 0 rec h₀
  have h:=subtractTerm 1 rec h₁
  norm_num [weight,err,cut,e₀,e₁,e₂,e₃,e₄,e₅,e₆] at c₀ c₁
  norm_num [e₀,e₁] at f h
  refine two z M f h (by linarith) (by linarith) ?_ ?_ <;>
    rw [Between,lt_div_iff₀ (by linarith),div_lt_iff₀ (by linarith)] <;>
    norm_num <;> constructor <;> linarith

#print axioms negative
#print axioms A295138
#print axioms A295139
#print axioms A295140
end TripleScale
end
