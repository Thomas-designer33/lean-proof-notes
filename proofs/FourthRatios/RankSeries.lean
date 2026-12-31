/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Residue-class limits for complementary equations, beginning with A295061.
  Integrate rank jumps against a geometric weight. Only the locations
  of the first few jumps are needed, never a search through candidate terms.
-/
module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open Filter Finset Topology
namespace RankSeries

variable {a b : ℕ → ℕ} {d m J : ℕ} {z : ℝ}

structure Complement (a b : ℕ → ℕ) : Prop where
  left : StrictMono a
  right : StrictMono b
  ap (i : ℕ) : 1≤a i
  bp (i : ℕ) : 1≤b i
  dis (i j : ℕ) : a i≠b j
  cover (x : ℕ) : 1≤x → (∃ i, a i=x) ∨ ∃ j, b j=x

/-- Is the i-th hole already past at rank t? -/
theorem Complement.cross (g : Complement a b) (i t : ℕ) :
    i+t+1<b t ↔ a i≤ i+t+1 := by
  constructor
  · intro h
    by_contra! f
    have u : Icc 1 (i+t+1) ⊆ (range i).image a ∪ (range t).image b := by
      intro x e
      obtain ⟨l,r⟩:=mem_Icc.mp e
      rcases g.cover x l with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact mem_union_left _ (mem_image_of_mem a
          (mem_range.mpr (g.left.lt_iff_lt.mp (r.trans_lt f))))
      · exact mem_union_right _ (mem_image_of_mem b
          (mem_range.mpr (g.right.lt_iff_lt.mp (r.trans_lt h))))
    have v:=(card_le_card u).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
    rw [Nat.card_Icc,card_range,card_range] at v
    omega
  · intro h
    by_contra! f
    have u : (range (i+1)).image a ∪ (range (t+1)).image b ⊆ Icc 1 (i+t+1) := by
      intro x e
      rcases mem_union.mp e with l|l
      · obtain ⟨j,v,rfl⟩:=mem_image.mp l
        exact mem_Icc.mpr ⟨g.ap _, (g.left.monotone
          (Nat.le_of_lt_succ (mem_range.mp v))).trans h⟩
      · obtain ⟨j,v,rfl⟩:=mem_image.mp l
        exact mem_Icc.mpr ⟨g.bp _, (g.right.monotone
          (Nat.le_of_lt_succ (mem_range.mp v))).trans f⟩
    have sep : Disjoint ((range (i+1)).image a) ((range (t+1)).image b) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨r,_,rfl⟩:=mem_image.mp hx
      obtain ⟨s,_,e⟩:=mem_image.mp hy
      exact g.dis r s e.symm
    have v:=card_le_card u
    rw [Nat.card_Icc,card_union_of_disjoint sep,card_image_of_injective _ g.left.injective,
      card_image_of_injective _ g.right.injective,card_range,card_range] at v
    omega

lemma Complement.rank (g : Complement a b) {t i : ℕ}
    (lo : a i≤ i+t+1) (hi : i+1+t+1<a (i+1)) : b t=i+t+2 := by
  have := g.cross i t
  have := g.cross (i+1) t
  omega

lemma firstBound (g : Complement a b) (t : ℕ) : t+1≤b t := by
  induction t with
  | zero => exact g.bp _
  | succ t ih => have := g.right (show t<t+1 by omega);omega

def cut (a : ℕ → ℕ) (d t i : ℕ) := (a i+d-1-(i+t+1))/d

lemma cutoff (a : ℕ → ℕ) (hd : 0<d) (t i n : ℕ) :
    cut a d t i≤n ↔ a i≤ i+(t+d*n)+1 := by
  rw [cut,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd,Nat.succ_eq_add_one,add_mul,one_mul,mul_comm n d]
  omega

def line (b : ℕ → ℕ) (J t : ℕ) := min (b t) (J+t+1)

theorem addJump (g : Complement a b) (hd : 0<d) (J t n : ℕ) :
    line b (J+1) (t+d*n)=line b J (t+d*n)+if cut a d t J≤n then 1 else 0 := by
  unfold line
  have := cutoff a hd t J n
  have := g.cross J (t+d*n)
  split <;> omega

def weight (a : ℕ → ℕ) (d : ℕ) (z : ℝ) (t : ℕ) : ℕ → ℝ
  | 0 => ((t:ℝ)+1)/(1-z)+d*z/(1-z)^2
  | i+1 => weight a d z t i + z^(cut a d t i)/(1-z)

lemma stepSum (hz : 0<z) (hu : z<1) (k : ℕ) :
    HasSum (fun n : ℕ => ((if k≤n then 1 else 0 : ℕ) : ℝ)*z^n) (z^k/(1-z)) := by
  rw [←hasSum_nat_add_iff' k,Finset.sum_eq_zero (fun i hi => by
    rw [ite_eq_right (by have:=mem_range.mp hi;omega),Nat.cast_zero,zero_mul]),sub_zero,
    div_eq_mul_inv]
  apply ((hasSum_geometric_of_lt_one hz.le hu).mul_left (z^k)).congr_fun
  intro n
  rw [ite_eq_left (by omega),Nat.cast_one,one_mul,pow_add,mul_comm]

lemma rampSum (hz : 0<z) (hu : z<1) (k : ℕ) :
    HasSum (fun n : ℕ => ((n+1-k:ℕ):ℝ)*z^n) (z^k*(1/(1-z)^2)) := by
  have v:=hasSum_choose_mul_geometric_of_norm_lt_one 1
    (show ‖z‖<1 by rwa [Real.norm_eq_abs,abs_of_pos hz])
  rw [←hasSum_nat_add_iff' k,Finset.sum_eq_zero (fun i hi => by
    rw [Nat.sub_eq_zero_of_le (by have:=mem_range.mp hi;omega),Nat.cast_zero,zero_mul]),sub_zero]
  apply (v.mul_left (z^k)).congr_fun
  intro n
  rw [Nat.choose_one_right,show n+k+1-k=n+1 by omega,pow_add]
  ring

theorem weightedLine (g : Complement a b) (hd : 0<d) (hz : 0<z) (hu : z<1)
    (t J : ℕ) :
    HasSum (fun n : ℕ => (line b J (t+d*n):ℝ)*z^n) (weight a d z t J) := by
  induction J with
  | zero =>
    have f:=((rampSum hz hu 0).mul_left (d:ℝ)).add
      ((hasSum_geometric_of_lt_one hz.le hu).mul_left ((t:ℝ)+1-d))
    rw [weight,show ((t:ℝ)+1)/(1-z)+d*z/(1-z)^2=
      d*(z^0*(1/(1-z)^2))+((t:ℝ)+1-d)*(1-z)⁻¹ by
        have : 1-z≠0:=by linarith
        field_simp;ring]
    apply f.congr_fun
    intro n
    rw [line,zero_add,min_eq_right (firstBound g _),Nat.sub_zero]
    push_cast
    ring
  | succ J ih =>
    rw [weight]
    apply (ih.add (stepSum hz hu (cut a d t J))).congr_fun
    intro n
    rw [addJump g hd,Nat.cast_add,add_mul]

def Sparse (a : ℕ → ℕ) (J : ℕ) := ∀ i, J≤ i → a i+2≤a (i+1)

lemma later (s : Sparse a J) (i : ℕ) (hi : J≤ i) : a J+2*(i-J)≤a i := by
  induction i,hi using Nat.le_induction with
  | base => simp
  | succ i hi ih => have := s i hi;omega

lemma tail (g : Complement a b) (s : Sparse a J) (hd : 0<d) (t n : ℕ)
    (lt : t≤a J-(J+1)) (base : J+1≤a J) :
    b (t+d*n)≤line b J (t+d*n)+d*(n+1-cut a d t J) := by
  let k:=cut a d t J
  let i:=J+d*(n+1-k)
  have u:=g.cross i (t+d*n)
  have v:=later s i (by unfold i;omega)
  have bound : b (t+d*n)≤ i+(t+d*n)+1 := by
    by_contra! f
    have h:=u.mp f
    by_cases e : n<k
    · have := (cutoff a hd t J n).not.mp (by exact not_le.mpr e)
      have l : i=J := by simp [i,show n+1-k=0 by omega]
      rw [l] at h
      omega
    have e1 : d*k < a J-(J+t+1)+d := by
      have r : k*d ≤ (a J+d-1-(J+t+1)) := Nat.div_mul_le_self _ _
      rw [mul_comm] at r
      omega
    have e2 : d*(n+1-k)+d*k=d*n+d := by
      rw [←mul_add,Nat.sub_add_cancel (by omega),mul_add,mul_one]
    unfold i at h v
    omega
  unfold line
  unfold i k at bound
  omega

def W (b : ℕ → ℕ) (d : ℕ) (z : ℝ) (t : ℕ) :=
  ∑' n : ℕ, (b (t+d*n):ℝ)*z^n

def err (a : ℕ → ℕ) (d : ℕ) (z : ℝ) (t J : ℕ) :=
  d*(z^(cut a d t J)*(1/(1-z)^2))

theorem estimate (g : Complement a b) (s : Sparse a J) (hd : 0<d)
    (hz : 0<z) (hu : z<1) (t : ℕ) (lt : J+t+1≤a J) :
    HasSum (fun n : ℕ => (b (t+d*n):ℝ)*z^n) (W b d z t) ∧
    weight a d z t J≤W b d z t ∧ W b d z t≤weight a d z t J+err a d z t J := by
  have low := weightedLine g hd hz hu t J
  have high := low.add ((rampSum hz hu (cut a d t J)).mul_left (d:ℝ))
  have u (n : ℕ) : (b (t+d*n):ℝ)*z^n≤(line b J (t+d*n):ℝ)*z^n+
      d*(((n+1-cut a d t J:ℕ):ℝ)*z^n) := by
    rw [←mul_assoc,←add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast tail g s hd t n (by omega) (by omega)
  have h := (Summable.of_nonneg_of_le (fun n => by positivity) u high.summable).hasSum
  refine ⟨h,hasSum_le ?_ low h,hasSum_le u h high⟩
  intro n
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (min_le_left (b (t+d*n)) (J+(t+d*n)+1))

#print axioms estimate
def Strand (a : ℕ → ℕ) (d : ℕ) (z : ℝ) (r : ℕ) (x : ℝ) :=
  Tendsto (fun n : ℕ => (a (r+d*n):ℝ)*z^n) atTop (𝓝 x)

def Along (a : ℕ → ℕ) (d r : ℕ) (x : ℝ) :=
  Tendsto (fun n : ℕ => (a (r+d*n+1):ℝ) / a (r+d*n)) atTop (𝓝 x)

theorem telescope (r : ℕ) {f : ℕ → ℝ} {L : ℝ}
    (rec : ∀ n, (a (n+d):ℝ)*z=a n+z*f n)
    (S : HasSum (fun n => f (r+d*n)*z^n) L) :
    Strand a d z r (a r+z*L) := by
  have u (n : ℕ) : (a (r+d*n):ℝ)*z^n=a r+z*∑ i ∈ range n, f (r+d*i)*z^i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add d n,mul_one,←add_assoc,pow_succ, mul_comm (z^n),←mul_assoc,rec,
        add_mul,ih,sum_range_succ]
      ring
  exact ((tendsto_const_nhds (x:=(a r:ℝ))).add
    (S.tendsto_sum_nat.const_mul z)).congr (fun n => (u n).symm)

lemma oneTerm {s : ℕ} (rec : ∀ n, a (n+d)=m*a n+b (n+s))
    (factor : (m:ℝ)*z=1) (r : ℕ)
    (S : HasSum (fun n : ℕ => (b (r+s+d*n):ℝ)*z^n) (W b d z (r+s))) :
    Strand a d z r (a r+z*W b d z (r+s)) := by
  apply telescope r (f:=fun n => (b (n+s):ℝ))
  · intro n
    rw [rec,Nat.cast_add,Nat.cast_mul]
    linear_combination (a n:ℝ)*factor
  · apply S.congr_fun
    intro n
    rw [show r+d*n+s=r+s+d*n by omega]

lemma advance {x : ℝ} (u : Strand a d z 0 x) (factor : (m:ℝ)*z=1) :
    Strand a d z d (m*x) := by
  have h:= (u.comp (tendsto_add_atTop_nat 1)).const_mul (m:ℝ)
  apply h.congr
  intro n
  simp only [Function.comp_apply,zero_add,mul_add,mul_one,pow_succ]
  rw [add_comm d (d*n)]
  linear_combination ((a (d*n+d):ℝ)*z^n)*factor

lemma quotient {x y : ℝ} {r : ℕ} (u : Strand a d z r x)
    (v : Strand a d z (r+1) y) (hz : 0<z) (hx : 0<x) : Along a d r (y/x) := by
  apply (v.div u hx.ne').congr
  intro n
  simp only [Pi.div_apply,show r+1+d*n=r+d*n+1 by omega]
  rw [mul_div_mul_right _ _ (pow_ne_zero _ hz.ne')]

def Between (x : ℝ) (l u D : ℕ) := (l:ℝ)/D<x ∧ x<(u:ℝ)/D

def Two (a : ℕ → ℕ) (m l u p q D : ℕ) :=
  ∃ x y : ℝ, Along a 2 0 x ∧ Along a 2 1 y ∧ x*y=m ∧
    Between x l u D ∧ Between y p q D

lemma two {l u p q D : ℕ} {x y : ℝ} (hz : 0<z) (factor : (m:ℝ)*z=1)
    (f : Strand a 2 z 0 x) (g : Strand a 2 z 1 y) (hx : 0<x) (hy : 0<y)
    (i : Between (y/x) l u D) (j : Between (m*x/y) p q D) : Two a m l u p q D := by
  exact ⟨_,_,quotient f g hz hx,quotient g (advance f factor) hz hy,by field_simp,i,j⟩

lemma singleSparse {s : ℕ} (g : Complement a b) (rec : ∀ n, a (n+d)=m*a n+b (n+s))
    (hm : 1≤m) (l : d≤J) : Sparse a J := by
  intro i hi
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le (l.trans hi)
  have v := Nat.mul_le_mul_left m (show a n+1≤a (n+1) from g.left (show n<n+1 by omega))
  rw [mul_add,mul_one] at v
  have w := g.right (show n+s<n+1+s by omega)
  rw [add_comm d n,show n+d+1=n+1+d by omega,rec,rec]
  omega

theorem A295061 (g : Complement a b) (e₀ : a 0=1) (e₁ : a 1=3)
    (rec : ∀ n, a (n+2)=4*a n+b (n+1)) :
    Two a 4 19056 19057 20990 20991 10000 := by
  have b₁ : b 1=4 := g.rank (i:=1) (by omega)
    (by have r:=rec 0;have q:=g.bp 1;norm_num [e₀] at r ⊢;omega)
  have e₂ : a 2=8 := by simpa [e₀,b₁] using rec 0
  have b₂ : b 2=5 := g.rank (i:=1) (by omega) (by norm_num [e₂])
  have e₃ : a 3=17 := by simpa [e₁,b₂] using rec 1
  have b₃ : b 3=6 := g.rank (i:=1) (by omega) (by norm_num [e₂])
  have e₄ : a 4=38 := by simpa [e₂,b₃] using rec 2
  have s : Sparse a 4 := singleSparse g rec (by omega) (by omega)
  have z : 0<(1:ℝ)/4 := by norm_num
  have u : (1:ℝ)/4<1 := by norm_num
  have M : ((4:ℕ):ℝ)*(1/4)=1 := by norm_num
  obtain ⟨h₀,c₀⟩:=estimate g s (by omega : 0<2) z u (0+1) (by omega)
  obtain ⟨h₁,c₁⟩:=estimate g s (by omega : 0<2) z u (1+1) (by omega)
  have f:=oneTerm rec M 0 h₀
  have h:=oneTerm rec M 1 h₁
  norm_num [weight,err,cut,e₀,e₁,e₂,e₃,e₄] at c₀ c₁
  norm_num [e₀,e₁] at f h
  have x : 0<(1:ℝ)+1/4*W b 2 (1/4) 1 := by linarith
  have y : 0<(3:ℝ)+1/4*W b 2 (1/4) 2 := by linarith
  refine two z M f h x y ?_ ?_
  · rw [Between,lt_div_iff₀ x,div_lt_iff₀ x]
    norm_num;constructor <;> linarith
  · rw [Between,lt_div_iff₀ y,div_lt_iff₀ y]
    norm_num;constructor <;> linarith

#print axioms telescope
#print axioms two
#print axioms A295061

def ratio (a : ℕ → ℕ) (n : ℕ) := (a (n+1):ℝ)/a n

lemma combine {P : ℝ → Prop} {x y : ℝ} (f : Along a 2 0 x) (g : Along a 2 1 y)
    (px : ∀ᶠ t in 𝓝 x, P t) (py : ∀ᶠ t in 𝓝 y, P t) :
    ∀ᶠ n in atTop, P (ratio a n) := by
  obtain ⟨N,h⟩:=eventually_atTop.1 (f.eventually px)
  obtain ⟨M,k⟩:=eventually_atTop.1 (g.eventually py)
  filter_upwards [eventually_ge_atTop (2*(N+M))] with n hn
  by_cases u : n%2=0
  · have v:=h (n/2) (by omega)
    rw [show 0+2*(n/2)=n by omega] at v
    exact v
  · have v:=k (n/2) (by omega)
    rw [show 1+2*(n/2)=n by omega] at v
    exact v

theorem onlyTwo {x y L : ℝ} (f : Along a 2 0 x) (g : Along a 2 1 y)
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (h : Tendsto (ratio a ∘ u) atTop (𝓝 L)) : L=x ∨ L=y := by
  let F : ℝ → ℝ := fun t => (t-x)*(t-y)
  have hF (t : ℝ) : Tendsto F (𝓝 t) (𝓝 (F t)) :=
    (tendsto_id.sub_const x).mul (tendsto_id.sub_const y)
  have ew : Tendsto (F ∘ ratio a) atTop (𝓝 0) := by
    apply tendsto_def.2
    intro U hU
    exact combine (P:=fun t => F t∈U) f g
      ((hF x).eventually (by simpa [F] using hU))
      ((hF y).eventually (by simpa [F] using hU))
  have e : F L=0 := tendsto_nhds_unique ((hF L).comp h) (ew.comp hu)
  simpa [F,mul_eq_zero,sub_eq_zero] using e

#print axioms onlyTwo

end RankSeries
end
