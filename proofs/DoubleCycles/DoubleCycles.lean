/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A295066 and A295067, Clark Kimberling, November 2017.
  Which of the parity limits exceeds the geometric mean?
-/
module
public import RankSeries

@[expose] public section
noncomputable section
open RankSeries
namespace DoubleCycles
variable {a b : ℕ → ℕ} (g : Complement a b) (e₀ : a 0=1) (e₁ : a 1=3)
include g e₀ e₁

theorem A295066 (rec : ∀ n, a (n+2)=2*a n+b (n+1)) :
    Two a 2 13940 13941 14346 14347 10000 := by
  have b₁ : b 1=4 := g.rank (i:=1) (by omega)
    (by have q:=rec 0;have t:=(g.cross 1 1).mpr (by omega);norm_num [e₀] at q ⊢;omega)
  have e₂ : a 2=6 := by simpa [e₀,b₁] using rec 0
  have b₂ : b 2=5 := g.rank (i:=1) (by omega) (by norm_num [e₂])
  have e₃ : a 3=11 := by simpa [e₁,b₂] using rec 1
  have b₃ : b 3=7 := g.rank (i:=2) (by omega) (by norm_num [e₃])
  have e₄ : a 4=19 := by simpa [e₂,b₃] using rec 2
  have b₄ : b 4=8 := g.rank (i:=2) (by omega) (by norm_num [e₃])
  have e₅ : a 5=30 := by simpa [e₃,b₄] using rec 3
  have b₅ : b 5=9 := g.rank (i:=2) (by omega) (by norm_num [e₃])
  have e₆ : a 6=47 := by simpa [e₄,b₅] using rec 4
  have s : Sparse a 6 := singleSparse g rec (by omega) (by omega)
  have z : 0<(1:ℝ)/2 := by norm_num
  have u : (1:ℝ)/2<1 := by norm_num
  have M : ((2:ℕ):ℝ)*(1/2)=1 := by norm_num
  obtain ⟨h₀,c₀⟩:=estimate g s (by omega : 0<2) z u (1) (by omega)
  obtain ⟨h₁,c₁⟩:=estimate g s (by omega : 0<2) z u (2) (by omega)
  have f:=oneTerm rec M 0 h₀
  have h:=oneTerm rec M 1 h₁
  norm_num [weight,err,cut,e₀,e₁,e₂,e₃,e₄,e₅,e₆] at c₀ c₁
  norm_num [e₀,e₁] at f h
  refine two z M f h (by linarith) (by linarith) ?_ ?_ <;>
    rw [Between,lt_div_iff₀ (by linarith),div_lt_iff₀ (by linarith)] <;>
    norm_num <;> constructor <;> linarith

theorem A295067 (rec : ∀ n, a (n+2)=2*a n+b (n+0)) :
    Two a 2 16718 16719 11963 11964 10000 := by
  have b₀ : b 0=2 := g.rank (i:=0) (by omega) (by norm_num [e₁])
  have e₂ : a 2=4 := by simpa [e₀,b₀] using rec 0
  have b₁ : b 1=5 := g.rank (i:=2) (by omega)
    (by have q:=rec 1;norm_num [e₁] at q ⊢;omega)
  have e₃ : a 3=11 := by simpa [e₁,b₁] using rec 1
  have b₂ : b 2=6 := g.rank (i:=2) (by omega) (by norm_num [e₃])
  have e₄ : a 4=14 := by simpa [e₂,b₂] using rec 2
  have b₃ : b 3=7 := g.rank (i:=2) (by omega) (by norm_num [e₃])
  have e₅ : a 5=29 := by simpa [e₃,b₃] using rec 3
  have b₄ : b 4=8 := g.rank (i:=2) (by omega) (by norm_num [e₃])
  have e₆ : a 6=36 := by simpa [e₄,b₄] using rec 4
  have b₅ : b 5=9 := g.rank (i:=2) (by omega) (by norm_num [e₃])
  have e₇ : a 7=67 := by simpa [e₅,b₅] using rec 5
  have s : Sparse a 7 := singleSparse g rec (by omega) (by omega)
  have z : 0<(1:ℝ)/2 := by norm_num
  have u : (1:ℝ)/2<1 := by norm_num
  have M : ((2:ℕ):ℝ)*(1/2)=1 := by norm_num
  obtain ⟨h₀,c₀⟩:=estimate g s (by omega : 0<2) z u (0) (by omega)
  obtain ⟨h₁,c₁⟩:=estimate g s (by omega : 0<2) z u (1) (by omega)
  have f:=oneTerm rec M 0 h₀
  have h:=oneTerm rec M 1 h₁
  norm_num [weight,err,cut,e₀,e₁,e₂,e₃,e₄,e₅,e₆,e₇] at c₀ c₁
  norm_num [e₀,e₁] at f h
  refine two z M f h (by linarith) (by linarith) ?_ ?_ <;>
    rw [Between,lt_div_iff₀ (by linarith),div_lt_iff₀ (by linarith)] <;>
    norm_num <;> constructor <;> linarith

#print axioms A295066
#print axioms A295067
end DoubleCycles
end
