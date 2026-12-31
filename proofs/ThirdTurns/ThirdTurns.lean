/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Three ratio limits from each complementary equation of stride three.
  A295064 and A295065, Clark Kimberling, 19 November 2017.
-/
module
public import RankSeries

@[expose] public section
noncomputable section
open RankSeries Filter Topology
namespace ThirdTurns

def Triple (a : ℕ → ℕ) (p q r : ℕ) := ∃ x y w : ℝ,
  Along a 3 0 x ∧ Along a 3 1 y ∧ Along a 3 2 w ∧ x*y*w=8 ∧
  Between x p (p+1) 100000 ∧ Between y q (q+1) 100000 ∧ Between w r (r+1) 100000

variable {a b : ℕ → ℕ}

lemma assemble {x y w z : ℝ} {p q r : ℕ} (hz : 0<z) (M : ((8:ℕ):ℝ)*z=1)
    (f : Strand a 3 z 0 x) (g : Strand a 3 z 1 y) (h : Strand a 3 z 2 w)
    (hx : 0<x) (hy : 0<y) (hw : 0<w)
    (i : Between (y/x) p (p+1) 100000) (j : Between (w/y) q (q+1) 100000)
    (k : Between (8*x/w) r (r+1) 100000) : Triple a p q r := by
  have a₃:=advance f M
  norm_num at a₃
  refine ⟨_,_,_,quotient f g hz hx,quotient g h hz hy,quotient h a₃ hz hw,?_,i,j,k⟩
  field_simp

variable (g : Complement a b) (e₀ : a 0=1) (e₁ : a 1=3) (e₂ : a 2=5)
include g e₁ e₂
lemma early (u : 9≤a 3) : b 1=4 ∧ b 2=6 ∧ b 3=7 := by
  exact ⟨g.rank (i:=1) (by omega) (by norm_num [e₂]),
    g.rank (i:=2) (by omega) (by norm_num;omega),
    g.rank (i:=2) (by omega) (by norm_num;omega)⟩

include e₀
theorem A295064 (rec : ∀ n, a (n+3)=8*a n+b (n+2)) :
    Triple a 211685 152808 247315 := by
  obtain ⟨b₁,b₂,b₃⟩:=early g e₁ e₂ (by have q:=rec 0; have := g.bp 2;norm_num [e₀] at q;omega)
  have e₃ : a 3=14 := by simpa [e₀,b₂] using rec 0
  have e₄ : a 4=31 := by simpa [e₁,b₃] using rec 1
  have s : Sparse a 4 := singleSparse g rec (by omega) (by omega)
  have z : 0<(1:ℝ)/8 := by norm_num
  have u : (1:ℝ)/8<1 := by norm_num
  have M : ((8:ℕ):ℝ)*(1/8)=1 := by norm_num
  obtain ⟨h₀,c₀⟩:=estimate g s (by omega : 0<3) z u (2) (by omega)
  obtain ⟨h₁,c₁⟩:=estimate g s (by omega : 0<3) z u (3) (by omega)
  obtain ⟨h₂,c₂⟩:=estimate g s (by omega : 0<3) z u (4) (by omega)
  have f:=oneTerm rec M 0 h₀
  have h:=oneTerm rec M 1 h₁
  have v:=oneTerm rec M 2 h₂
  norm_num [weight,err,cut,e₀,e₁,e₂,e₃,e₄] at c₀ c₁ c₂
  norm_num [e₀,e₁,e₂] at f h v
  refine assemble z M f h v (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ <;>
    rw [Between,lt_div_iff₀ (by linarith),div_lt_iff₀ (by linarith)] <;>
    norm_num <;> constructor <;> linarith

theorem A295065 (rec : ∀ n, a (n+3)=8*a n+b (n+1)) :
    Triple a 237498 154656 217801 := by
  obtain ⟨b₁,b₂,b₃⟩:=early g e₁ e₂ (by have q:=rec 0; have := g.bp 1;norm_num [e₀] at q;omega)
  have e₃ : a 3=12 := by simpa [e₀,b₁] using rec 0
  have e₄ : a 4=30 := by simpa [e₁,b₂] using rec 1
  have s : Sparse a 4 := singleSparse g rec (by omega) (by omega)
  have z : 0<(1:ℝ)/8 := by norm_num
  have u : (1:ℝ)/8<1 := by norm_num
  have M : ((8:ℕ):ℝ)*(1/8)=1 := by norm_num
  obtain ⟨h₀,c₀⟩:=estimate g s (by omega : 0<3) z u (1) (by omega)
  obtain ⟨h₁,c₁⟩:=estimate g s (by omega : 0<3) z u (2) (by omega)
  obtain ⟨h₂,c₂⟩:=estimate g s (by omega : 0<3) z u (3) (by omega)
  have f:=oneTerm rec M 0 h₀
  have h:=oneTerm rec M 1 h₁
  have v:=oneTerm rec M 2 h₂
  norm_num [weight,err,cut,e₀,e₁,e₂,e₃,e₄] at c₀ c₁ c₂
  norm_num [e₀,e₁,e₂] at f h v
  refine assemble z M f h v (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ <;>
    rw [Between,lt_div_iff₀ (by linarith),div_lt_iff₀ (by linarith)] <;>
    norm_num <;> constructor <;> linarith

#print axioms A295064
#print axioms A295065
end ThirdTurns
end
