/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A295068 and A295069 have the same limiting ratios for a structural reason.
  Translating one partition down by one gives the other partition exactly.
-/
module
public import TripleScale

@[expose] public section
noncomputable section
open RankSeries Filter Topology
namespace TranslatedLimits

variable {a b c e : ℕ → ℕ}

/-- A295069, with subtraction moved to the other side. -/
structure Lower (a b : ℕ → ℕ) : Prop extends Complement a b where
  first : a 0=3
  second : a 1=4
  rule (n : ℕ) : a (n+2)+b n=2*a n+(n+2)

/-- A295068. -/
structure Upper (a b : ℕ → ℕ) : Prop extends Complement a b where
  first : a 0=4
  second : a 1=5
  bzero : b 0=1
  rule (n : ℕ) : a (n+2)+b (n+1)=2*a n+(n+2)

def down (a : ℕ → ℕ) (n : ℕ) := a n-1
def drop (b : ℕ → ℕ) (n : ℕ) := b (n+1)-1

lemma translate (h : Upper a b) : Lower (down a) (drop b) := by
  have lo (n : ℕ) : 4≤a n := h.first ▸ h.left.monotone (Nat.zero_le n)
  have hi (n : ℕ) : 1<b (n+1) := by
    have := h.right (show 0<n+1 by omega)
    rw [h.bzero] at this
    exact this
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,by simp [down,h.first],by simp [down,h.second],?_⟩
  · intro i j u
    have := h.left u
    have := lo i
    unfold down;omega
  · intro i j u
    have := h.right (show i+1<j+1 by omega)
    have := hi i
    unfold drop;omega
  · intro i;have:=lo i;unfold down;omega
  · intro i;have:=hi i;unfold drop;omega
  · intro i j
    have:=lo i
    have:=h.dis i (j+1)
    unfold down drop;omega
  · intro x hx
    rcases h.cover (x+1) (by omega) with ⟨i,t⟩|⟨i,t⟩
    · exact Or.inl ⟨i,by simp [down,t]⟩
    · obtain _|i:=i
      · rw [h.bzero] at t;omega
      · exact Or.inr ⟨i,by simp [drop,t]⟩
  · intro n
    have := lo n
    have := lo (n+2)
    have := hi n
    have := h.rule n
    unfold down drop;omega

variable (h : Lower a b)
include h

lemma initial : a 2=7 ∧ a 3=9 ∧ a 4=13 := by
  have g:=h.toComplement
  have e₀:=h.first
  have e₁:=h.second
  have b₀ : b 0=1 := by have := g.cross 0 0;have := g.bp 0;omega
  have b₁ : b 1=2 := by have := g.cross 0 1;have := firstBound g 1;omega
  have e₂ : a 2=7 := by have t:=h.rule 0;norm_num [e₀,b₀] at t;omega
  have e₃ : a 3=9 := by have t:=h.rule 1;norm_num [e₁,b₁] at t;omega
  have b₂ : b 2=5 := g.rank (i:=1) (by omega) (by norm_num [e₂])
  exact ⟨e₂,e₃,by have t:=h.rule 2;norm_num [e₂,b₂] at t;omega⟩

lemma gaps : Sparse a 1 := by
  obtain ⟨v,w,t⟩:=initial h
  have := h.first
  have := h.second
  exact TripleScale.negative h.toComplement (s:=0) (m:=2) (f:=fun n => n+2)
    (by omega) (by intro i j l;exact Nat.add_le_add_right l 2) h.rule (by omega) (by omega) (by omega) (by omega) (by omega)

lemma lowRank (n : ℕ) : b n≤2*n+2 := by
  have v (k : ℕ) : 2*k+4≤a (k+1) := by
    induction k with
    | zero => simpa using h.second.ge
    | succ k ih =>
      have := gaps h (k+1) (by omega)
      change 2*(k+1)+4 ≤ a (k+1+1)
      omega
  have := v n
  have := h.toComplement.cross (n+1) n
  omega

lemma compare (g : Lower c e) (n : ℕ) (u : ∀ j, j≤n → a j=c j) : b n≤e n := by
  by_contra! f
  let i:=e n-(n+1)
  have := firstBound g.toComplement n
  have := lowRank h n
  have v := u i (by unfold i;omega)
  have := h.toComplement.cross i n
  have := g.toComplement.cross i n
  unfold i at *
  omega

theorem unique (g : Lower c e) : a=c ∧ b=e := by
  have v (n : ℕ) : a n=c n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain _|_|n:=n
      · rw [h.first,g.first]
      · rw [h.second,g.second]
      have t := compare h g n (fun i l => ih i (by omega))
      have u := compare g h n (fun i l => (ih i (by omega)).symm)
      have := ih n (by omega)
      have := h.rule n
      have := g.rule n
      change a (n+2)=c (n+2)
      omega
  exact ⟨funext v,funext fun n => le_antisymm (compare h g n fun i _ => v i)
    (compare g h n fun i _ => (v i).symm)⟩

theorem shift (g : Upper c e) (n : ℕ) : c n=a n+1 ∧ e (n+1)=b n+1 := by
  obtain ⟨u,v⟩:=unique h (translate g)
  have := h.ap n
  have := h.bp n
  rw [u,v] at *
  unfold down drop at *
  omega

lemma phase (r : ℕ)
    (S : HasSum (fun n : ℕ => (b (r+2*n):ℝ)*(1/2:ℝ)^n) (W b 2 (1/2) r)) :
    Strand a 2 (1/2) r (a r+1/2*(8+2*(r:ℝ)-W b 2 (1/2) r)) := by
  have v : HasSum (fun n : ℕ => ((r:ℝ)+2*n+2)*(1/2:ℝ)^n) (8+2*(r:ℝ)) := by
    have t:=(hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (r:ℝ)
    have w:=(rampSum (by norm_num : (0:ℝ)<1/2) (by norm_num) 0).mul_left 2
    norm_num at t w
    rw [show 8+2*(r:ℝ)=(r:ℝ)*2+8 by ring]
    apply (t.add w).congr_fun
    intro n
    ring
  apply telescope r (f:=fun n => (n:ℝ)+2-b n)
  · intro n
    have e : (a (n+2):ℝ)+b n=2*a n+((n:ℝ)+2) := by exact_mod_cast h.rule n
    linarith
  · apply (v.sub S).congr_fun
    intro n
    push_cast
    ring

#print axioms translate
#print axioms shift
#print axioms phase
def Values (a : ℕ → ℕ) (x y : ℝ) :=
  Strand a 2 (1/2) 0 x ∧ Strand a 2 (1/2) 1 y ∧ 0<x ∧ 0<y ∧
  Between (y/x) 13368 13369 10000 ∧ Between (2*x/y) 14960 14961 10000

theorem values : ∃ x y, Values a x y := by
  have g:=h.toComplement
  have e₀:=h.first
  have e₁:=h.second
  obtain ⟨e₂,e₃,e₄⟩:=initial h
  have b₃ : b 3=6 := g.rank (i:=1) (by omega) (by norm_num [e₂])
  have e₅ : a 5=17 := by have t:=h.rule 3;norm_num [e₃,b₃] at t;omega
  have b₄ : b 4=8 := g.rank (i:=2) (by omega) (by norm_num [e₃])
  have e₆ : a 6=24 := by have t:=h.rule 4;norm_num [e₄,b₄] at t;omega
  have b₅ : b 5=10 := g.rank (i:=3) (by omega) (by norm_num [e₄])
  have e₇ : a 7=31 := by have t:=h.rule 5;norm_num [e₅,b₅] at t;omega
  have b₆ : b 6=11 := g.rank (i:=3) (by omega) (by norm_num [e₄])
  have e₈ : a 8=45 := by have t:=h.rule 6;norm_num [e₆,b₆] at t;omega
  have s : Sparse a 8 := fun i hi => gaps h i (by omega)
  have z : 0<(1:ℝ)/2 := by norm_num
  have u : (1:ℝ)/2<1 := by norm_num
  obtain ⟨h₀,c₀⟩:=estimate g s (by omega : 0<2) z u 0 (by omega)
  obtain ⟨h₁,c₁⟩:=estimate g s (by omega : 0<2) z u 1 (by omega)
  have p:=phase h 0 h₀
  have q:=phase h 1 h₁
  norm_num [weight,err,cut,e₀,e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈] at c₀ c₁
  norm_num [e₀,e₁] at p q
  refine ⟨_,_,p,q,by linarith,by linarith,?_,?_⟩ <;>
    rw [Between,lt_div_iff₀ (by linarith),div_lt_iff₀ (by linarith)] <;>
    norm_num <;> constructor <;> linarith

omit h
lemma liftStrand {r : ℕ} {x : ℝ} (v : ∀ n, c n=a n+1) (u : Strand a 2 (1/2) r x) :
    Strand c 2 (1/2) r x := by
  have z:=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have w:=u.add z
  rw [add_zero] at w
  apply w.congr
  intro n
  simp only [v,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

lemma limits {x y : ℝ} (v : Values a x y) :
    Two a 2 13368 13369 14960 14961 10000 := by
  obtain ⟨p,q,hx,hy,t,u⟩:=v
  refine two (by norm_num : (0:ℝ)<1/2) (by norm_num) p q hx hy t ?_
  simpa only [Nat.cast_ofNat] using u

include h in
theorem A295069 : Two a 2 13368 13369 14960 14961 10000 := by
  obtain ⟨_,_,v⟩:=values h
  exact limits v

theorem A295068 (g : Upper c e) : Two c 2 13368 13369 14960 14961 10000 := by
  have t:=translate g
  obtain ⟨x,y,p,q,w⟩:=values t
  have v (n : ℕ) := (shift t g n).1
  exact limits (x:=x) (y:=y) ⟨liftStrand v p,liftStrand v q,w⟩

include h in
theorem sameLimits (g : Upper c e) : ∃ x y, Values a x y ∧ Values c x y := by
  obtain ⟨x,y,p,q,w⟩:=values h
  have v (n : ℕ) := (shift h g n).1
  exact ⟨x,y,⟨p,q,w⟩,⟨liftStrand v p,liftStrand v q,w⟩⟩

#print axioms A295068
#print axioms A295069
#print axioms sameLimits

end TranslatedLimits
end
