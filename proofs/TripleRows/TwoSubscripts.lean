/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The two advanced subscripts of OEIS A304799. Clark Kimberling, May 2018.
  Count an initial segment once, then pair the two remainders modulo h+k.
-/
module
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset Function
namespace TwoSubscripts
variable {a b : ℕ → ℕ} {h k d : ℕ}

/-- Increasing complementary sequences indexed from zero. -/
structure Pair (a b : ℕ → ℕ) : Prop where
  left : StrictMono a
  right : StrictMono b
  pos (i : ℕ) : 1≤a i
  start : b 0=1
  dis (i j : ℕ) : a i≠b j
  rest (x : ℕ) : 0<x → (∃ i, a i=x) ∨ ∃ j, b j=x

def taken (a b : ℕ → ℕ) (i j : ℕ) := (range i).image a ∪ (range j).image b

lemma Pair.size (g : Pair a b) (i j : ℕ) : #(taken a b i j)=i+j := by
  have t : Disjoint ((range i).image a) ((range j).image b) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    obtain ⟨s,_,e⟩ := mem_image.mp hy
    exact g.dis r s e.symm
  rw [taken,card_union_of_disjoint t,card_image_of_injective _ g.left.injective,
    card_image_of_injective _ g.right.injective,card_range,card_range]

theorem Pair.rank (g : Pair a b) (i j : ℕ)
    (lo : ∀ t < i, a t < i+j+1) (hi : i+j+1 < a i) : b j=i+j+1 := by
  apply le_antisymm
  · by_contra! t
    have sub : Icc 1 (i+j+1) ⊆ taken a b i j := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_Icc.mp hx
      rcases g.rest x hx with ⟨r,rfl⟩|⟨r,rfl⟩
      · exact mem_union_left _ (mem_image_of_mem a
          (mem_range.mpr (g.left.lt_iff_lt.mp (hx'.trans_lt hi))))
      · exact mem_union_right _ (mem_image_of_mem b
          (mem_range.mpr (g.right.lt_iff_lt.mp (hx'.trans_lt t))))
    have := card_le_card sub
    rw [Nat.card_Icc,g.size] at this
    omega
  · by_contra! t
    have sub : taken a b i (j+1) ⊆ Icc 1 (i+j) := by
      intro x hx
      rcases mem_union.mp hx with e|e
      · obtain ⟨r,hr,rfl⟩:=mem_image.mp e
        exact mem_Icc.mpr ⟨g.pos _,Nat.le_of_lt_succ (lo r (mem_range.mp hr))⟩
      · obtain ⟨r,hr,rfl⟩:=mem_image.mp e
        have l := g.right.monotone (Nat.zero_le r)
        rw [g.start] at l
        exact mem_Icc.mpr ⟨l,le_trans (g.right.monotone (Nat.le_of_lt_succ
          (mem_range.mp hr))) (Nat.le_of_lt_succ t)⟩
    have := card_le_card sub
    rw [Nat.card_Icc,g.size] at this
    omega

structure Law (a b : ℕ → ℕ) (h k d : ℕ) : Prop extends Pair a b where
  hp : 1≤h
  less : h<k
  total : d=h+k
  rule (n : ℕ) : a n=b (h*n)+b (k*n)

lemma stretch (m : StrictMono b) (x y : ℕ) : b x+y≤b (x+y) := by
  induction y with
  | zero => simp
  | succ y ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (m (Nat.lt_succ_self _)))

def Fits (a : ℕ → ℕ) (d q : ℕ) := d*q+q+2≤a q ∧ a q≤d*q+q+3

variable (g : Law a b h k d)
include g

lemma size : 3≤d := by have := g.hp;have := g.less;have := g.total;omega

lemma gap (q : ℕ) : a q+d ≤ a (q+1) := by
  rw [g.rule,g.rule,g.total,mul_add,mul_add,mul_one,mul_one]
  have := stretch g.right (h*q) h
  have := stretch g.right (k*q) k
  omega

theorem row {q r : ℕ} (f : Fits a d q) (l : r<d) :
    b (d*q+r)=d*q+q+r+1 + if a q≤d*q+q+r+1 then 1 else 0 := by
  have dd := size g
  unfold Fits at f
  split
  · rw [g.toPair.rank (q+1) (d*q+r) _ _]
    · omega
    · intro t ht
      have := g.left.monotone (show t≤q by omega)
      omega
    · have := gap g q
      omega
  · rw [g.toPair.rank q (d*q+r) _ _]
    · omega
    · intro t ht
      have := g.left.monotone (show t+1≤q from ht)
      have := gap g t
      omega
    · omega

lemma combine (n u v r s : ℕ) (eu : h*n=d*u+r) (ev : k*n=d*v+s)
    (ru : r<d) (sv : s<d) (fu : Fits a d u) (fv : Fits a d v) : Fits a d n := by
  have dd := size g
  have sum : d*n=d*u+d*v+(r+s) := by
    calc
      _ = h*n+k*n := by rw [g.total,add_mul]
      _ = _ := by omega
  have pair : (n=u+v ∧ r=0 ∧ s=0) ∨ (n=u+v+1 ∧ r+s=d) := by
    have w : u+v≤n := by
      by_contra! y
      have := Nat.mul_le_mul_left d (show n+1≤u+v by omega)
      nlinarith
    have t : n≤u+v+1 := by
      by_contra! y
      have := Nat.mul_le_mul_left d (show u+v+2≤n by omega)
      nlinarith
    by_cases e : n=u+v
    · left;refine ⟨e,?_⟩
      rw [e,mul_add] at sum
      omega
    · right
      have y : n=u+v+1 := by omega
      rw [y,mul_add,mul_add,mul_one] at sum
      exact ⟨y,by omega⟩
  have t := g.rule n
  rw [eu,ev,row g fu ru,row g fv sv] at t
  unfold Fits at *
  split at t <;> split at t <;> omega

theorem fit (n : ℕ) : Fits a d n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · subst n
      simp [Fits,g.rule 0,g.start]
    have t:=g.total
    have s:=g.less
    have r:=g.hp
    have p : 0<d := by omega
    apply combine g n (h*n/d) (k*n/d) (h*n%d) (k*n%d)
      (Nat.div_add_mod _ _).symm (Nat.div_add_mod _ _).symm
      (Nat.mod_lt _ p) (Nat.mod_lt _ p)
    · apply ih
      rw [Nat.div_lt_iff_lt_mul p,mul_comm n]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    · apply ih
      rw [Nat.div_lt_iff_lt_mul p,mul_comm n]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

lemma zeroA : a 0=2 := by simp [g.rule 0,g.start]

theorem baseRow (r : ℕ) (l : 0<r) (u : r<d) : b r=r+2 := by
  have v := row g (fit g 0) u
  simp only [mul_zero,zero_add,zeroA g,ite_eq_left (show 2≤r+1 by omega)] at v
  exact v

theorem firstA : a 1=d+4 := by
  have := g.hp
  have := g.less
  have := g.total
  rw [g.rule,mul_one,mul_one,baseRow g h (by omega) (by omega),baseRow g k (by omega) (by omega)]
  omega

lemma border (q : ℕ) : b (d*q)=d*q+q+1 := by
  have f:=fit g q
  have e:=row g f (show 0<d by have := size g;omega)
  unfold Fits at f
  simpa only [add_zero,ite_eq_right (by omega : ¬a q ≤ d*q+q+1)] using e

lemma next : b (d+1)=d+3 := by
  have t := row g (fit g 1) (show 1<d by have := size g;omega)
  rw [mul_one,firstA g,ite_eq_right (by omega)] at t
  omega

theorem reset (q : ℕ) : a (d*q)=(d+1)*(d*q)+2 := by
  rw [g.rule,mul_left_comm h,mul_left_comm k,border g,border g,g.total]
  ring

theorem rangeA (x : ℕ) :
    (∃ n, a n=(d+1)*n+x) ↔ x=2 ∨ x=3 := by
  constructor
  · rintro ⟨n,e⟩
    have := fit g n
    unfold Fits at this
    rw [add_mul,one_mul] at e
    omega
  · rintro (rfl|rfl)
    · exact ⟨0,by simp [zeroA g]⟩
    · exact ⟨1,by rw [firstA g,mul_one]⟩

lemma err (n : ℕ) : (d+1)*n+(d-1)≤d*b n ∧ d*b n≤(d+1)*n+(2*d-1) := by
  have dd:=size g
  let q:=n/d
  let r:=n%d
  have u : r<d := Nat.mod_lt n (by omega)
  have eq : n=d*q+r := (Nat.div_add_mod _ _).symm
  have f:=fit g q
  rw [eq,row g f u]
  unfold Fits at f
  have a' : d-1+1=d := by omega
  have b' : 2*d-1+1=2*d := by omega
  split
  · constructor <;> nlinarith
  · constructor <;> nlinarith

theorem rangeB (x : ℕ) :
    (∃ n, d*b n=(d+1)*n+x) ↔ d-1≤x ∧ x≤2*d-1 := by
  constructor
  · rintro ⟨n,e⟩
    have := err g n
    omega
  · rintro ⟨l,u⟩
    have dd:=size g
    by_cases low : x=d-1
    · exact ⟨d+1,by rw [next g];have : x+1=d := (by omega);nlinarith⟩
    by_cases mid : x=d
    · exact ⟨0,by simp [g.start,mid]⟩
    let n:=2*d-x
    have e : n+x=2*d := by unfold n;omega
    exact ⟨n,by rw [baseRow g n (by omega) (by omega)];nlinarith⟩

lemma secondA (lt : h+1<k) : a 2=2*(d+1)+3 := by
  have hp := g.hp
  have dt := g.total
  have p := row g (fit g 1) (show k-h<d by omega)
  rw [firstA g,mul_one,ite_eq_left (by omega),show d+(k-h)=k*2 by omega] at p
  rw [g.rule,baseRow g (h*2) (by omega) (by omega)]
  omega

lemma drop : ∃ n, a (n+1)=a n+d := by
  by_contra! z
  have e (n : ℕ) (hn : 0<n) : (d+1)*n+3≤a n := by
    induction n,hn using Nat.le_induction with
    | base => change (d+1)*1+3≤a 1;rw [firstA g,mul_one]
    | succ n _ ih =>
      have f := gap g n
      have v:=z n
      change (d+1)*(n+1)+3≤a (n+1)
      rw [mul_add,mul_one]
      omega
  have v := e (d*1) (by have := size g;omega)
  rw [reset g] at v
  omega

lemma flat : ∃ n, a (n+1)=a n+(d+1) := by
  have p := g.hp
  have q := g.less
  have t := g.total
  by_cases u : h+1<k
  · exact ⟨1,by rw [secondA g u,firstA g];omega⟩
  by_contra! bad
  have e (n : ℕ) : a (2*n)=(d+1)*(2*n)+2 := by
    induction n with
    | zero => simp [zeroA g]
    | succ n ih =>
      have f:=fit g (2*n+1)
      have l:=fit g (2*n+2)
      unfold Fits at f l
      have v:=bad (2*n)
      have w:=bad (2*n+1)
      rw [ih] at v
      change a (2*n+2)≠a (2*n+1)+(d+1) at w
      rw [show 2*(n+1)=2*n+2 by omega]
      simp only [mul_add,add_mul,mul_one,one_mul] at f l v w ⊢
      omega
  have x:= bad (2*h)
  have r:= reset g 1
  rw [mul_one] at r
  rw [e,show 2*h+1=d by omega,r] at x
  apply x
  rw [show d=2*h+1 by omega]
  ring

theorem rangeGap (x : ℕ) :
    (∃ n, a (n+1)=a n+x) ↔ d≤x ∧ x≤d+2 := by
  constructor
  · rintro ⟨n,e⟩
    have t:=fit g n
    have u:=fit g (n+1)
    unfold Fits at t u
    rw [mul_add,mul_one] at u
    omega
  · rintro ⟨l,r⟩
    by_cases u : x=d
    · rw [u];exact drop g
    by_cases t : x=d+1
    · rw [t];exact flat g
    exact ⟨0,by rw [zeroA g,firstA g];omega⟩

lemma advance (m : ℕ) : b (m+k)≤b m+k+1 := by
  have t:=g.total
  have p:=g.hp
  have s:=g.less
  let q:=m/d
  let r:=m%d
  have u : r<d := Nat.mod_lt m (by omega)
  have e : m=d*q+r := (Nat.div_add_mod _ _).symm
  have f:=fit g q
  rw [e,row g f u]
  by_cases z : r+k<d
  · rw [Nat.add_assoc,row g f z]
    split <;> split <;> omega
  have v : r+k-d<d := by omega
  have w:=fit g (q+1)
  rw [show d*q+r+k=d*(q+1)+(r+k-d) by rw [mul_add,mul_one];omega,row g w v]
  unfold Fits at f w
  rw [mul_add,mul_one] at w ⊢
  split <;> split <;> omega

theorem rangeDilation (x : ℕ) :
    (∃ n, k*b n=b (k*n)+x) ↔ k-2≤x ∧ x≤2*k-2 := by
  have p:=g.hp
  have t:=g.total
  have l:=g.less
  have dd:=size g
  constructor
  · rintro ⟨n,e⟩
    obtain ⟨u,v⟩ := err g n
    obtain ⟨u',v'⟩ := err g (k*n)
    have u1 : (d+1)*n+d≤d*b n+1 := by omega
    have v1 : d*b n+1≤(d+1)*n+2*d := by omega
    have u2 : (d+1)*(k*n)+d≤d*b (k*n)+1 := by omega
    have v2 : d*b (k*n)+1≤(d+1)*(k*n)+2*d := by omega
    have y := congrArg (d*·) e
    constructor
    · by_contra! f
      have z := Nat.mul_le_mul_left d (show x+3≤k by omega)
      nlinarith only [z,y,v2,Nat.mul_le_mul_left k u1,p,t]
    · by_contra! f
      have z := Nat.mul_le_mul_left d (show 2*k≤x+1 by omega)
      nlinarith only [z,y,u2,Nat.mul_le_mul_left k v1,p,l]
  · rintro ⟨lo,hi⟩
    have u : b (k*1)+x≤k*b 1 := by
      rw [mul_one,baseRow g 1 (by omega) (by omega),baseRow g k (by omega) (by omega)]
      omega
    have endpt : k*b (d+1) ≤ b (k*(d+1))+x := by
      have v := row g (fit g k) (show k<d by omega)
      have f:=fit g k
      unfold Fits at f
      rw [ite_eq_left (by omega : a k≤d*k+k+k+1)] at v
      rw [next g,mul_add k d 1,mul_one,mul_comm k d,v]
      have : k≤x+2 := by omega
      nlinarith
    have exists_le : ∃ m, 1≤m ∧ k*b m ≤ b (k*m)+x := ⟨d+1,by omega,endpt⟩
    let m:=Nat.find exists_le
    have h1 : 1≤m ∧ k*b m ≤ b (k*m)+x := Nat.find_spec exists_le
    refine ⟨m,le_antisymm h1.2 ?_⟩
    by_cases z : m=1
    · rwa [z]
    let j:=m-1
    have y : m=j+1 := by unfold j;omega
    have a' : b (k*j)+x<k*b j := by
      have hh : ¬(1≤j ∧ k*b j≤b (k*j)+x) :=
        Nat.find_min exists_le (show j<m by omega)
      omega
    have w := advance g (k*j)
    have o := Nat.mul_le_mul_left k (show b j+1≤b (j+1) from g.right (Nat.lt_succ_self _))
    rw [mul_add,mul_one] at o
    rw [y,mul_add k j,mul_one]
    omega

/-- Any smaller printed slope misses the upper bound already at n=1. -/
theorem wrongSlope (c : ℕ) (hc : c≤d) : c*1+3<a 1 := by
  rw [firstA g,mul_one]
  omega

#print axioms Pair.rank
#print axioms fit
#print axioms rangeA
#print axioms rangeB
#print axioms rangeGap
#print axioms rangeDilation
#print axioms wrongSlope

end TwoSubscripts
end
