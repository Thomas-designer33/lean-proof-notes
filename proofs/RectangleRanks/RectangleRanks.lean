/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Three order arrays of Clark Kimberling. Splitting the strict lower set at
  the target row gives one rank formula for all positive rectangle sizes.
-/
module
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace RectangleRanks
open Finset

abbrev Grid := ℕ → ℕ → ℕ

/-- Zero-based coordinates and one-based labels along descending antidiagonals. -/
def tri (n : ℕ) := n*(n+1)/2
def natural (x y : ℕ) := tri (x+y) + x + 1

def before (h w x y u v : ℕ) : Prop :=
  h*x+w*y < h*u+w*v ∨ (h*x+w*y = h*u+w*v ∧ x < u)

def respects (f : Grid) : Prop := ∀ x y u v, before 1 1 x y u v → f x y < f u v

def block (h w : ℕ) (f : Grid) (x y : ℕ) :=
  ∑ i ∈ range h, ∑ j ∈ range w, f (h*x+i) (w*y+j)

/-- The finite strict lower set is exhibited explicitly, ruling out infinite-rank
artifacts. Distinct positions also have distinct values. -/
def IsOrder (f r : Grid) : Prop :=
  (∀ x y u v, f x y = f u v → x = u ∧ y = v) ∧
  ∀ x y, ∃ s : Finset (ℕ × ℕ), (∀ i j, (i,j) ∈ s ↔ f i j < f x y) ∧ r x y = s.card + 1

private theorem twice (n : ℕ) : 2 * tri n = n*(n+1) := by
  unfold tri
  exact Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)

theorem natural_respects : respects natural := by
  intro x y u v h
  simp only [before,one_mul] at h
  unfold natural
  rcases h with h|⟨e,t⟩
  · have r := Nat.mul_le_mul (show x+y+1 ≤ u+v from h)
      (show x+y+1+1 ≤ u+v+1 by omega)
    nlinarith only [r,twice (x+y),twice (u+v),Nat.zero_le u,Nat.zero_le y]
  · rw [e]
    omega

variable {h w : ℕ} {f : Grid}

theorem block_mono (hh : 0 < h) (hw : 0 < w) (hf : respects f)
    {x y u v : ℕ} (lt : before h w x y u v) : block h w f x y < block h w f u v := by
  apply Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hh.ne')
  intro i _
  apply Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hw.ne')
  intro j _
  apply hf
  simp only [before,one_mul]
  rcases lt with lt|⟨e,t⟩
  · left; omega
  · right
    have := Nat.mul_lt_mul_of_pos_left t hh
    omega

theorem trichotomy (hw : 0 < w) (h x y u v : ℕ) :
    before h w x y u v ∨ (x = u ∧ y = v) ∨ before h w u v x y := by
  have k : x=u → h*x+w*y=h*u+w*v → y=v := by
    rintro rfl e
    exact Nat.eq_of_mul_eq_mul_left hw (Nat.add_left_cancel e)
  unfold before
  omega

theorem block_lt_iff (hh : 0 < h) (hw : 0 < w) (hf : respects f) (x y u v : ℕ) :
    block h w f x y < block h w f u v ↔ before h w x y u v := by
  refine ⟨fun t => ?_,block_mono hh hw hf⟩
  rcases trichotomy hw h x y u v with p|⟨rfl,rfl⟩|p
  · exact p
  · exact (lt_irrefl _ t).elim
  · exact (not_lt_of_ge (block_mono hh hw hf p).le t).elim



/-- Rows above the target include ties. Columns to its left within the remaining
rows must lie strictly below the target's weighted diagonal. -/
private theorem split (hh : 0 < h) (hw : 0 < w) (x y u v : ℕ) :
    before h w u v x y ↔
      (u < x ∧ v ≤ y + h*(x-u)/w) ∨
      (x ≤ u ∧ v < y ∧ u ≤ x + (w*(y-v)-1)/h) := by
  unfold before
  by_cases t : u < x
  · have he : v ≤ y + h*(x-u)/w ↔ v-y ≤ h*(x-u)/w := by
      generalize h*(x-u)/w = r; omega
    have hv := Nat.mul_lt_mul_of_pos_left t hh
    rw [he,Nat.le_div_iff_mul_le hw,mul_comm (v-y),Nat.mul_sub w v y,Nat.mul_sub h x u]
    omega
  · have hx := Nat.mul_le_mul_left h (show x ≤ u by omega)
    by_cases ty : v < y
    · have he : u ≤ x + (w*(y-v)-1)/h ↔ u-x ≤ (w*(y-v)-1)/h := by
        generalize (w*(y-v)-1)/h = r; omega
      have hv := Nat.mul_lt_mul_of_pos_left ty hw
      rw [he,Nat.le_div_iff_mul_le hh,mul_comm (u-x),Nat.mul_sub h u x,Nat.mul_sub w y v]
      omega
    · have hv := Nat.mul_le_mul_left w (show y ≤ v by omega)
      omega

private def top (h w x y : ℕ) : Finset (ℕ × ℕ) :=
  (range x).biUnion fun u => (range (y + h*(x-u)/w + 1)).image (fun v => (u,v))

private def side (h w x y : ℕ) : Finset (ℕ × ℕ) :=
  (range y).biUnion fun v =>
    (range ((w*(y-v)-1)/h + 1)).image (fun i => (x+i,v))

private theorem mem_top (h w x y u v : ℕ) :
    (u,v) ∈ top h w x y ↔ u < x ∧ v ≤ y + h*(x-u)/w := by
  simp [top]

private theorem mem_side (h w x y u v : ℕ) :
    (u,v) ∈ side h w x y ↔ x ≤ u ∧ v < y ∧ u ≤ x + (w*(y-v)-1)/h := by
  simp only [side,mem_biUnion,mem_range,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨z,hz,i,hi,e,rfl⟩
    omega
  · rintro ⟨le,lt,cap⟩
    exact ⟨v,lt,u-x,by omega,by omega,rfl⟩

private theorem size_top (h w x y : ℕ) :
    (top h w x y).card = x*(y+1) + ∑ k ∈ range x, h*(k+1)/w := by
  rw [top,card_biUnion]
  · have ct : (∑ _i ∈ range x, (y+1)) = x*(y+1) := by simp
    rw [← ct,← sum_range_reflect (fun k => h*(k+1)/w) x,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [card_image_of_injective,card_range,show x-i = x-1-i+1 by have := mem_range.mp hi; omega]
    · rw [add_right_comm]
    · intro a b e
      exact (Prod.mk.inj e).2
  · intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro a hi hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,e⟩ := mem_image.mp hj
    exact ne (Prod.mk.inj e).1.symm

private theorem size_side (h w x y : ℕ) :
    (side h w x y).card = ∑ k ∈ range y, ((w*(k+1)-1)/h + 1) := by
  rw [side,card_biUnion]
  · rw [← sum_range_reflect (fun k => ((w*(k+1)-1)/h+1)) y]
    apply sum_congr rfl
    intro i hi
    rw [card_image_of_injective,card_range,show y-i = y-1-i+1 by have := mem_range.mp hi; omega]
    intro a b e
    exact Nat.add_left_cancel (Prod.mk.inj e).1
  · intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro a hi hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,e⟩ := mem_image.mp hj
    exact ne (Prod.mk.inj e).2.symm


/-- Separable rank formula, valid even when h and w have a common factor. -/
def rank (h w x y : ℕ) :=
  x*(y+1) + (∑ k ∈ range x, h*(k+1)/w) +
    (∑ k ∈ range y, ((w*(k+1)-1)/h + 1)) + 1

theorem rectangle (hh : 0 < h) (hw : 0 < w) (hf : respects f) :
    IsOrder (block h w f) (rank h w) := by
  constructor
  · intro x y u v e
    rcases trichotomy hw h x y u v with p|p|p
    · exact ((block_mono hh hw hf p).ne e).elim
    · exact p
    · exact ((block_mono hh hw hf p).ne e.symm).elim
  intro x y
  refine ⟨top h w x y ∪ side h w x y,?_,?_⟩
  · intro i j
    rw [mem_union,mem_top,mem_side,block_lt_iff hh hw hf,split hh hw]
  · rw [rank,card_union_of_disjoint,size_top,size_side]
    rw [disjoint_left]
    rintro ⟨i,j⟩ ha hb
    exact (not_le_of_gt (mem_top _ _ _ _ _ _ |>.mp ha).1) (mem_side _ _ _ _ _ _ |>.mp hb).1

theorem corner (h w x y : ℕ) :
    rank h w (x+1) (y+1) + rank h w x y =
    rank h w (x+1) y + rank h w x (y+1) + 1 := by
  unfold rank
  ring

theorem IsOrder.increasing {r : Grid} (hr : IsOrder f r) {x y u v : ℕ}
    (h : f x y < f u v) : r x y < r u v := by
  obtain ⟨s,hs,es⟩ := hr.2 x y
  obtain ⟨t,ht,et⟩ := hr.2 u v
  rw [es,et]
  apply Nat.add_lt_add_right
  apply card_lt_card
  constructor
  · rintro ⟨i,j⟩ h'
    exact (ht i j).mpr (((hs i j).mp h').trans h)
  · intro h'
    exact lt_irrefl _ ((hs x y).mp (h' ((ht x y).mpr h)))

theorem IsOrder.transfer {r g : Grid} (hr : IsOrder f r)
    (hm : ∀ x y u v, f x y < f u v → g x y < g u v) : IsOrder g r := by
  have k {x y u v} (he : f x y = f u v) : g x y = g u v := by
    obtain ⟨rfl,rfl⟩ := hr.1 x y u v he
    rfl
  constructor
  · intro x y u v h
    apply hr.1
    exact le_antisymm (le_of_not_gt fun c => (hm _ _ _ _ c).ne h.symm)
      (le_of_not_gt fun c => (hm _ _ _ _ c).ne h)
  · intro x y
    obtain ⟨s,hs,es⟩ := hr.2 x y
    refine ⟨s,fun i j => ?_,es⟩
    rw [hs]
    refine ⟨hm _ _ _ _,fun t => ?_⟩
    rcases lt_trichotomy (f i j) (f x y) with c|c|c
    · exact c
    · exact (t.ne (k c)).elim
    · exact (not_lt_of_ge (hm _ _ _ _ c).le t).elim


/-- Uniform magnification leaves the entire order array unchanged. -/
theorem scaled (hh : 0 < h) (hw : 0 < w) (hf : respects f) (d : ℕ) (hd : 0 < d) :
    IsOrder (block (d*h) (d*w) f) (rank h w) := by
  apply (rectangle hh hw hf).transfer
  intro x y u v t
  rw [block_lt_iff hh hw hf] at t
  apply block_mono (Nat.mul_pos hd hh) (Nat.mul_pos hd hw) hf
  simp only [before,mul_assoc,← mul_add]
  rcases t with t|⟨e,t⟩
  · exact Or.inl (Nat.mul_lt_mul_of_pos_left t hd)
  · exact Or.inr ⟨congrArg (d * ·) e,t⟩

private theorem gauss (n : ℕ) : (∑ k ∈ range n, (k+1)) = tri n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [sum_range_succ,ih]
    nlinarith only [twice n,twice (n+1)]

private theorem quarter (n : ℕ) : (∑ k ∈ range n, (k+1)/2) = n^2/4 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    rw [sum_range_succ,sum_range_succ,ih]
    rw [show (n+2)^2=n^2+4*(n+1) by ring]
    omega

private theorem rank11 : rank 1 1 = natural := by
  funext x y
  simp only [rank,one_mul,Nat.div_one,Nat.add_sub_cancel,gauss,natural]
  nlinarith only [twice x,twice y,twice (x+y)]

/-- The order array of every square blocking is the original diagonal labeling. -/
theorem square (hf : respects f) (d : ℕ) (hd : 0 < d) :
    IsOrder (block d d f) natural := by
  simpa only [mul_one,rank11] using scaled (h := 1) (w := 1) (by norm_num) (by norm_num) hf d hd

/-- The order array for horizontal pairs. -/
def horizontal (x y : ℕ) := x*(y+1) + x^2/4 + y*(y+1) + 1

/-- A056537 in zero-based square coordinates. -/
def vertical (x y : ℕ) := x*(x+y+2) + (y+1)^2/4 + 1

private theorem pair_sum (x : ℕ) : (∑ k ∈ range x, 2*(k+1)) = x*(x+1) := by
  simp only [two_mul]
  rw [Finset.sum_add_distrib,gauss,← two_mul,twice]

private theorem rank12 : rank 1 2 = horizontal := by
  funext x y
  have p (k : ℕ) : (2*(k+1)-1)/1 + 1 = 2*(k+1) := by omega
  simp only [rank,one_mul,quarter,p,pair_sum,horizontal]

private theorem rank21 : rank 2 1 = vertical := by
  funext x y
  have t : (∑ k ∈ range y, (k/2+1)) = (y+1)^2/4 := by
    rw [← quarter,sum_range_succ']
    simp only [show (0+1)/2 = 0 by norm_num,add_zero]
    exact sum_congr rfl fun _ _ => by omega
  simp only [rank,one_mul,Nat.div_one,Nat.add_sub_cancel,pair_sum,t,vertical]
  ring

/-- The triangular formula from A056537, for 1 ≤ k ≤ n. -/
def table (n k : ℕ) := (n-k+1)^2/4 + k*n + k - n

theorem table_formula (x y : ℕ) : table (x+y+1) (x+1) = vertical x y := by
  unfold table vertical
  rw [show x+y+1-(x+1)=y by omega]
  have e : (x+1)*(x+y+1)+(x+1) = x*(x+y+2)+1+(x+y+1) := by ring
  omega

theorem tall_pairs (hf : respects f) (d : ℕ) (hd : 0 < d) :
    IsOrder (block (d*2) d f) vertical := by
  simpa only [mul_one,rank21] using scaled (h := 2) (w := 1) (by norm_num) (by norm_num) hf d hd

theorem wide_pairs (hf : respects f) (d : ℕ) (hd : 0 < d) :
    IsOrder (block d (d*2) f) horizontal := by
  simpa only [mul_one,rank12] using scaled (h := 1) (w := 2) (by norm_num) (by norm_num) hf d hd


/-- A163254 in zero-based coordinates. The parity here is that of the
original one-based row number. -/
def nonsquares (x y : ℕ) := (y+1)^2 + x*(y+1) +
   (if (x+1)%2 = 1 then ((x+1)^2+3)/4 else (x+1)^2/4)

private theorem parity (x : ℕ) :
    (if (x+1)%2=1 then ((x+1)^2+3)/4 else (x+1)^2/4) = x^2/4 + x/2 + 1 := by
  obtain ⟨k,rfl|rfl⟩ : ∃ k, x=2*k ∨ x=2*k+1 := ⟨x/2,by omega⟩
  · rw [ite_eq_left (by omega),show (2*k+1)^2+3=4*k^2+4*k+4 by ring,
      show (2*k)^2=4*k^2 by ring]
    omega
  · rw [ite_eq_right (by omega),show (2*k+1+1)^2=4*k^2+8*k+4 by ring,
      show (2*k+1)^2=4*k^2+4*k+1 by ring]
    omega

theorem nonsquares_offset (x y : ℕ) :
    nonsquares x y = horizontal x y + (x+2*y)/2 + 1 := by
  rw [nonsquares,parity,horizontal,show (x+2*y)/2=x/2+y by omega]
  ring

/-- The order array of A163254 is A163255, by definition of the latter. -/
theorem interspersion : IsOrder nonsquares horizontal := by
  have r : IsOrder (block 1 2 natural) horizontal := wide_pairs natural_respects 1 (by norm_num)
  apply r.transfer
  intro x y u v t
  have d := r.increasing t
  rw [block_lt_iff (by norm_num) (by norm_num) natural_respects] at t
  simp only [before,one_mul] at t
  rw [nonsquares_offset,nonsquares_offset]
  omega

/-- A361974, A361975 and A361976 in one statement. -/
theorem kimberling :
    (IsOrder (block 1 2 natural) horizontal ∧ IsOrder nonsquares horizontal) ∧
    IsOrder (block 2 1 natural) (fun x y => table (x+y+1) (x+1)) ∧
    IsOrder (block 2 2 natural) natural := by
  simp only [table_formula]
  exact ⟨⟨wide_pairs natural_respects 1 (by norm_num),interspersion⟩,
    tall_pairs natural_respects 1 (by norm_num),square natural_respects 2 (by norm_num)⟩


theorem IsOrder.injective {r : Grid} (hr : IsOrder f r) :
    Function.Injective (fun p : ℕ × ℕ => r p.1 p.2) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  change r x y = r u v at h
  rcases lt_trichotomy (f x y) (f u v) with t|t|t
  · exact ((hr.increasing t).ne h).elim
  · obtain ⟨rfl,rfl⟩ := hr.1 x y u v t
    rfl
  · exact ((hr.increasing t).ne h.symm).elim

/-- No positive rank is skipped, even for an infinite grid. -/
theorem IsOrder.complete {r : Grid} (hr : IsOrder f r) (n : ℕ) :
    ∃! p : ℕ × ℕ, r p.1 p.2 = n+1 := by
  classical
  let label := fun p : ℕ × ℕ => r p.1 p.2
  have hit : ∃ k, ∃ x y, f x y = k ∧ n < r x y := by
    by_contra! hn
    have sub : (range (n+2)).image (fun x => r x 0) ⊆ range (n+1) := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (Nat.lt_succ_of_le (hn (f i 0) i 0 rfl))
    have hj : Function.Injective (fun i => r i 0) := by
      intro i j h
      have t : (i,0) = (j,0) := hr.injective h
      exact (Prod.mk.inj t).1
    have d := card_le_card sub
    rw [card_image_of_injective _ hj,card_range,card_range] at d
    omega
  obtain ⟨x,y,eq,lt⟩ := Nat.find_spec hit
  obtain ⟨s,hs,es⟩ := hr.2 x y
  have sub : s.image label ⊂ range (n+1) := by
    constructor
    · intro a h
      obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp h
      apply mem_range.mpr
      change r i j < n+1
      by_contra! hge
      have e := Nat.find_min' hit (m := f i j) ⟨i,j,rfl,hge⟩
      exact not_lt_of_ge (eq.le.trans e) ((hs i j).mp hm)
    · intro ht
      obtain ⟨⟨i,j⟩,_,e⟩ := mem_image.mp (ht (mem_range.mpr (Nat.zero_lt_succ n)))
      change r i j = 0 at e
      obtain ⟨_,_,w⟩ := hr.2 i j
      omega
  have h := card_lt_card sub
  rw [card_image_of_injective s hr.injective,card_range] at h
  have t : r x y = n+1 := by omega
  exact ⟨(x,y),t, fun p he => hr.injective (he.trans t.symm)⟩


theorem IsOrder.unique {r t : Grid} (hr : IsOrder f r) (ht : IsOrder f t) : r = t := by
  funext x y
  obtain ⟨s,hs,e⟩ := hr.2 x y
  obtain ⟨u,hu,d⟩ := ht.2 x y
  have se : s=u := by
    ext ⟨i,j⟩
    rw [hs,hu]
  rw [e,d,se]

private theorem gap (h w x : ℕ) :
    rank h w (x+1) 0 = rank h w x 0 + 1 + h*(x+1)/w := by
  unfold rank
  rw [sum_range_succ]
  simp only [Nat.zero_add,mul_one]
  omega

/-- The rank array determines the aspect ratio, without taking limits.
The first column alone already suffices. -/
theorem rigidity {a b : ℕ} (hh : 0 < h) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) :
    rank h w = rank a b ↔ h*b = a*w := by
  constructor
  · intro e
    have t := gap h w (w*b-1)
    rw [e,gap a b] at t
    have d := Nat.sub_add_cancel (show 1 ≤ w*b from Nat.mul_pos hw hb)
    rw [d,show a*(w*b)=a*w*b by ring, Nat.mul_div_cancel _ hb,
      show h*(w*b)=h*b*w by ring,Nat.mul_div_cancel _ hw] at t
    omega
  · intro e
    have r := scaled hh hw natural_respects b hb
    have s := scaled ha hb natural_respects w hw
    rw [mul_comm b h,e,mul_comm a w,mul_comm b w] at r
    exact r.unique s

#print axioms rigidity
#print axioms rectangle
#print axioms corner
#print axioms scaled
#print axioms square
#print axioms table_formula
#print axioms interspersion
#print axioms kimberling
#print axioms IsOrder.complete

end RectangleRanks
end
