/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Two variants of the multiplier-four complementary sequence.
  A295062 and A295063, Clark Kimberling, November 2017.
-/
module
public import RankSeries

@[expose] public section
noncomputable section
open RankSeries Filter Topology
namespace FourthRatios
variable {a b : ℕ → ℕ} (g : Complement a b) (e₀ : a 0=1) (e₁ : a 1=3)
include g e₀ e₁

lemma start : b 0=2 := g.rank (i:=0) (by omega) (by norm_num [e₁])

theorem A295062 (rec : ∀ n, a (n+2)=4*a n+b (n+0)) :
    Two a 4 23274 23275 17186 17187 10000 := by
  have b₀:=start g e₀ e₁
  have e₂ : a 2=6 := by simpa [e₀,b₀] using rec 0
  have b₁ : b 1=4 := g.rank (i:=1) (by omega) (by norm_num [e₂])
  have e₃ : a 3=16 := by simpa [e₁,b₁] using rec 1
  have b₂ : b 2=5 := g.rank (i:=1) (by omega) (by norm_num [e₂])
  have e₄ : a 4=29 := by simpa [e₂,b₂] using rec 2
  have s : Sparse a 4 := singleSparse g rec (by omega) (by omega)
  have z : 0<(1:ℝ)/4 := by norm_num
  have u : (1:ℝ)/4<1 := by norm_num
  have M : ((4:ℕ):ℝ)*(1/4)=1 := by norm_num
  obtain ⟨h₀,c₀⟩:=estimate g s (by omega : 0<2) z u (0) (by omega)
  obtain ⟨h₁,c₁⟩:=estimate g s (by omega : 0<2) z u (1) (by omega)
  have f:=oneTerm rec M 0 h₀
  have h:=oneTerm rec M 1 h₁
  norm_num [weight,err,cut,e₀,e₁,e₂,e₃,e₄] at c₀ c₁
  norm_num [e₀,e₁] at f h
  refine two z M f h (by linarith) (by linarith) ?_ ?_ <;>
    rw [Between,lt_div_iff₀ (by linarith),div_lt_iff₀ (by linarith)] <;>
    norm_num <;> constructor <;> linarith

omit g e₀ e₁ in
lemma sumOfTwo (r : ℕ) (rec : ∀ n, a (n+2)=4*a n+b (n+1)+b n)
    (S : HasSum (fun n : ℕ => (b (r+2*n):ℝ)*(1/4:ℝ)^n) (W b 2 (1/4) r))
    (T : HasSum (fun n : ℕ => (b (r+1+2*n):ℝ)*(1/4:ℝ)^n) (W b 2 (1/4) (r+1))) :
    Strand a 2 (1/4) r (a r+1/4*(W b 2 (1/4) r+W b 2 (1/4) (r+1))) := by
  apply telescope r (f:=fun n => (b n:ℝ)+b (n+1))
  · intro n
    rw [rec]
    push_cast
    ring
  · apply (S.add T).congr_fun
    intro n
    rw [add_mul,show r+2*n+1=r+1+2*n by omega]

theorem A295063 (rec : ∀ n, a (n+2)=4*a n+b (n+1)+b n) :
    Two a 4 18263 18264 21901 21902 10000 := by
  have b₀:=start g e₀ e₁
  have b₁ : b 1=4 := g.rank (i:=1) (by omega)
    (by have r:=rec 0;norm_num [e₀,b₀] at r ⊢;omega)
  have e₂ : a 2=10 := by simpa [e₀,b₀,b₁] using rec 0
  have b₂ : b 2=5 := g.rank (i:=1) (by omega) (by norm_num [e₂])
  have e₃ : a 3=21 := by simpa [e₁,b₁,b₂] using rec 1
  have s : Sparse a 3 := by
    intro i hi
    obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le (show 2≤ i by omega)
    have := g.left (show n<n+1 by omega)
    have := g.right (show n<n+1 by omega)
    have := g.right (show n+1<n+1+1 by omega)
    rw [add_comm 2 n,show n+2+1=n+1+2 by omega,rec,rec]
    omega
  have z : 0<(1:ℝ)/4 := by norm_num
  have u : (1:ℝ)/4<1 := by norm_num
  have M : ((4:ℕ):ℝ)*(1/4)=1 := by norm_num
  obtain ⟨h₀,c₀⟩:=estimate g s (by omega : 0<2) z u (0) (by omega)
  obtain ⟨h₁,c₁⟩:=estimate g s (by omega : 0<2) z u (1) (by omega)
  obtain ⟨h₂,c₂⟩:=estimate g s (by omega : 0<2) z u (2) (by omega)
  have f:=sumOfTwo 0 rec h₀ h₁
  have h:=sumOfTwo 1 rec h₁ h₂
  norm_num [weight,err,cut,e₀,e₁,e₂,e₃] at c₀ c₁ c₂
  norm_num [e₀,e₁] at f h
  refine two z M f h (by linarith) (by linarith) ?_ ?_ <;>
    rw [Between,lt_div_iff₀ (by linarith),div_lt_iff₀ (by linarith)] <;>
    norm_num <;> constructor <;> linarith

#print axioms A295062
#print axioms A295063
end FourthRatios
end
