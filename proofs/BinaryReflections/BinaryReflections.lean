/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Binary reflections: Hamilton's OEIS A179697 and Branicky's end-block conjecture.
  https://oeis.org/A179697
-/
module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace ReflectBits
variable {x y z a b d e m n k : ℕ}

def revN : ℕ → ℕ → ℕ
  | 0,_ => 0
  | m+1,x => x%2*2^m + revN m (x/2)

def rev (x : ℕ) := revN (x.log2+1) x

/-- Reverse exactly n bits, including any leading or trailing zeroes. -/
inductive Flip : ℕ → ℕ → ℕ → Prop
  | nil : Flip 0 0 0
  | bit {n x y d : ℕ} (prev : Flip n x y) (small : d<2) :
      Flip (n+1) (2*x+d) (d*2^n+y)

theorem Flip.bound (f : Flip n x y) : x<2^n ∧ y<2^n := by
  induction f with
  | nil => simp
  | @bit n x y d _ small ih =>
    rw [pow_succ]
    have t := Nat.mul_le_mul_right (2^n) (show d≤1 by omega)
    omega

theorem Flip.value (f : Flip n x y) : revN n x=y := by
  induction f with
  | nil => rfl
  | @bit n x y d _ small ih =>
    rw [revN,show (2*x+d)%2=d by omega,show (2*x+d)/2=x by omega,ih]

theorem flipN (n x : ℕ) (h : x<2^n) : Flip n x (revN n x) := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero] at h
    rw [show x=0 by omega]
    exact .nil
  | succ n ih =>
    rw [pow_succ] at h
    have e := Flip.bit (ih (x/2) (by omega)) (show x%2<2 by omega)
    rw [show 2*(x/2)+x%2=x by omega] at e
    exact e

theorem Flip.join (f : Flip m x y) (g : Flip n a b) :
    Flip (m+n) (x*2^n+a) (b*2^m+y) := by
  induction g with
  | nil => simpa
  | @bit n a b d _ lt ih =>
    have h := Flip.bit ih lt
    rw [show m+(n+1)=m+n+1 by omega, pow_succ,
      show x*(2^n*2)+(2*a+d)=2*(x*2^n+a)+d by ring,
      show (d*2^n+b)*2^m+y=d*2^(m+n)+(b*2^m+y) by rw [pow_add]; ring]
    exact h

theorem Flip.sym (f : Flip n x y) : Flip n y x := by
  induction f with
  | nil => exact .nil
  | @bit n x y d _ lt ih =>
    have v : Flip 1 d d := by simpa using Flip.bit Flip.nil lt
    have h := v.join ih
    rw [Nat.add_comm 1 n,show x*2^1+d=2*x+d by ring] at h
    exact h

theorem Flip.fixed (f : Flip n x y) (g : Flip n x z) : y=z :=
  f.value.symm.trans g.value

theorem zeroes (n : ℕ) : Flip n 0 0 := by
  induction n with
  | zero => exact .nil
  | succ n ih => simpa using Flip.bit ih (show 0<2 by omega)

theorem Flip.pad (f : Flip m x y) (n : ℕ) : Flip (m+n) (x*2^n) y := by
  simpa using f.join (zeroes n)

theorem leading (p : 0<x) : 2^x.log2 ≤ x := Nat.log2_self_le (by omega)
theorem ceiling (x : ℕ) : x < 2^(x.log2+1) := Nat.lt_log2_self
theorem actual (x : ℕ) : Flip (x.log2+1) x (rev x) := flipN _ _ (ceiling x)

theorem width {n : ℕ} (lo : 2^n ≤ x) (hi : x < 2^(n+1)) : x.log2=n := by
  have p : 0<x := (by positivity : 0<2^n).trans_le lo
  have b := leading p
  have u := ceiling x
  by_contra e
  rcases lt_or_gt_of_ne e with h|h
  · have := Nat.pow_le_pow_right (by omega : 0<2) (show x.log2+1≤n by omega)
    omega
  · have := Nat.pow_le_pow_right (by omega : 0<2) (show n+1≤x.log2 by omega)
    omega

theorem Flip.isRev (f : Flip (m+1) x y) (lo : 2^m≤x) : rev x=y := by
  rw [rev,width lo f.bound.1,f.value]

theorem limited (p : 0<x) : rev x<2*x := by
  have t := (actual x).bound.2
  rw [pow_succ] at t
  have := leading p
  omega

theorem odd_image (p : 0<x) : rev x%2=1 := by
  have t := leading p
  generalize eq : rev x=y
  have f := (actual x).sym
  rw [eq] at f
  generalize e : x.log2=m at t f
  cases f with
  | @bit _ u v d prev small =>
    have := prev.bound.2
    have : d≠0 := by intro hz; rw [hz,zero_mul] at t; omega
    omega

theorem shrink (p : 0<x) (even : x%2=0) : rev x<x := by
  have h := (flipN x.log2 (x/2) (by
    have t := ceiling x
    rw [pow_succ] at t
    omega)).bound.2
  rw [rev,revN,even,zero_mul,zero_add]
  exact h.trans_le (leading p)

theorem common (lt : x<z) (same : rev x=rev z) : z=2*x ∨ 4*x≤z := by
  have le : x.log2≤z.log2 := by
    by_contra! e
    have h := Nat.pow_le_pow_right (by omega : 0<2) (show z.log2+1≤x.log2 by omega)
    have u := ceiling z
    have p : 0<x := by
      by_contra! r
      have o := odd_image (show 0<z by omega)
      rw [← same,show x=0 by omega,show rev 0=0 by rfl] at o
      omega
    have := leading p
    omega
  let d := z.log2-x.log2
  have f := (actual x).pad d
  rw [show x.log2+1+d=z.log2+1 by dsimp [d]; omega,same] at f
  have e := (actual z).sym.fixed f.sym
  by_cases h : d=0
  · rw [h,pow_zero,mul_one] at e; omega
  by_cases j : d=1
  · rw [j,pow_one] at e; omega
  have := Nat.mul_le_mul_left x (Nat.pow_le_pow_right (by omega : 0<2)
    (show 2≤d by omega))
  omega

def gap (a b : ℕ) := (a-b)+(b-a)
def Member (x : ℕ) : Prop := 0<x ∧ gap (x+rev x) (rev (x+rev x))=x ∧
  gap x (rev x)+rev (gap x (rev x))=x

theorem reduce {x : ℕ} (h : Member x) :
    ∃ a, 0<a ∧ x=2*a ∧ rev a=a ∧ rev (3*a)=5*a := by
  obtain ⟨p,U,V⟩ := h
  have o := odd_image p
  have b := limited p
  unfold gap at U V
  have nz : x≠rev x := by
    intro e
    rw [← e] at V
    simp only [Nat.sub_self,zero_add,show rev 0=0 by rfl] at V
    omega
  have t : rev (x+rev x) = 2*x+rev x := by
    by_contra e
    have s : rev x=rev (x+rev x) := by omega
    have := common (show x<x+rev x by omega) s
    omega
  have s : (x+rev x)%2≠0 := by
    intro h
    have := shrink (show 0<x+rev x by omega) h
    omega
  have j := shrink p (by omega)
  have v : rev (x-rev x)=rev x := by
    rw [Nat.sub_eq_zero_of_le j.le,add_zero] at V
    omega
  have l := limited (show 0<x-rev x by omega)
  have g := common (show x-rev x<x by omega) v
  have e : x=2*rev x := by omega
  refine ⟨rev x,by omega,e,?_,?_⟩
  · rwa [show x-rev x=rev x by omega] at v
  · rw [show 3*rev x=x+rev x by omega,t]; omega


/-- A high block at the left is a low block at the right. Padding allows any block width. -/
theorem Flip.block (f : Flip m x y) (g : Flip a d e) :
    (d*2^m ≤ x*2^a ∧ x*2^a < (d+1)*2^m) ↔ y%2^a=e := by
  have v : 0<2^m := by positivity
  let z := x*2^a
  have hi : z<2^a*2^m := by
    rw [mul_comm]
    exact Nat.mul_lt_mul_of_pos_right f.bound.1 (by positivity)
  have h := flipN a (z/2^m) ((Nat.div_lt_iff_lt_mul v).mpr hi)
  have t := flipN m (z%2^m) (Nat.mod_lt _ v)
  have both := h.join t
  rw [Nat.div_add_mod'] at both
  have hy := f.pad a
  rw [Nat.add_comm m a] at hy
  have eq := hy.fixed both
  have l : y%2^a=revN a (z/2^m) := by
    rw [eq,mul_comm _ (2^a),Nat.mul_add_mod,Nat.mod_eq_of_lt h.bound.2]
  rw [l,← Nat.le_div_iff_mul_le v,← Nat.div_lt_iff_lt_mul v]
  change (d≤z/2^m ∧ z/2^m<d+1) ↔ _
  constructor
  · intro u
    rw [show z/2^m=d by omega,g.value]
  · intro u
    rw [u] at h
    have := g.sym.fixed h.sym
    omega

theorem ends {a : ℕ} (p : 0<a) (pal : rev a=a) (tr : rev (3*a)=5*a) :
    a%16=13 ∧ 11*2^(a.log2+1)≤16*a ∧ 16*a<12*2^(a.log2+1) := by
  let m := a.log2
  have f : Flip (m+1) a a := by simpa only [pal] using actual a
  have lo : 2^m≤a := leading p
  have hi : a<2^m*2 := by rw [← pow_succ]; exact ceiling a
  have u : (3*a).log2=m+2 := by
    have b := (actual (3*a)).bound.2
    rw [tr] at b
    have l := leading (show 0<3*a by omega)
    by_contra e
    rcases lt_or_gt_of_ne e with h|h
    · have j := Nat.pow_le_pow_right (by omega : 0<2)
        (show (3*a).log2+1≤m+2 by omega)
      rw [pow_add _ m 2] at j
      norm_num at j
      omega
    · have j := Nat.pow_le_pow_right (by omega : 0<2)
        (show m+3≤(3*a).log2 by omega)
      rw [pow_add _ m 3] at j
      norm_num at j
      omega
  have g := actual (3*a)
  rw [u,tr] at g
  have e := leading (show 0<3*a by omega)
  rw [u,pow_add] at e
  norm_num at e
  have t : 2*a<3*2^m := by
    by_contra! r
    have b := (f.block (show Flip 2 3 3 from flipN 2 3 (by norm_num))).mp
      (by rw [pow_succ]; norm_num; omega)
    have v := (g.sym.block (show Flip 2 2 1 from flipN 2 2 (by norm_num))).mpr
      (by norm_num at b ⊢; omega)
    rw [pow_succ,pow_add] at v
    norm_num at v
    omega
  have b := (f.block (show Flip 3 5 5 from flipN 3 5 (by norm_num))).mp
    (by rw [pow_succ]; norm_num; omega)
  have v := (g.sym.block (show Flip 3 7 7 from flipN 3 7 (by norm_num))).mpr
    (by norm_num at b ⊢; omega)
  rw [pow_succ,pow_add] at v
  norm_num at v
  have r := (f.block (show Flip 4 11 13 from flipN 4 11 (by norm_num))).mp
    (by rw [pow_succ]; norm_num; omega)
  refine ⟨r,?_⟩
  change 11*2^(m+1)≤16*a ∧ 16*a<12*2^(m+1)
  rw [pow_succ]; omega


theorem Flip.mod3 (f : Flip n x y) : (x*2^n)%3=(2*y)%3 := by
  induction f with
  | nil => rfl
  | @bit n x y d _ _ ih =>
    rw [show (2*x+d)*2^(n+1)=4*(x*2^n)+2*(d*2^n) by rw [pow_succ]; ring,
      Nat.mul_add 2]
    omega

theorem A179697 (x : ℕ) (h : Member x) :
    (∃ d, 11*2^d≤x ∧ x<12*2^d) ∧ x%32=26 ∧ 3 ∣ x ∧ x%4=2 := by
  obtain ⟨a,p,rfl,pal,tr⟩ := reduce h
  obtain ⟨suffix,l,u⟩ := ends p pal tr
  have w : 3≤a.log2 := by
    by_contra! t
    have b := Nat.pow_le_pow_right (by omega : 0<2) (show a.log2+1≤3 by omega)
    have e := ceiling a
    norm_num at b
    omega
  have e : 2^(a.log2+1)=2^(a.log2-2)*8 := by
    rw [show a.log2+1=a.log2-2+3 by omega,pow_add]
    rfl
  rw [e] at l u
  have r := (actual (3*a)).mod3
  rw [tr,mul_assoc] at r
  exact ⟨⟨a.log2-2,by omega,by omega⟩,by omega,by omega,by omega⟩

theorem build (p : 0<a) (pal : rev a=a) (tr : rev (3*a)=5*a) :
    Member (2*a) := by
  have h := (actual a).pad 1
  rw [pal,show a*2^1=2*a by ring] at h
  have v := h.isRev (by rw [pow_succ]; have := leading p; omega)
  unfold Member
  rw [v,show 2*a+a=3*a by omega,tr,show gap (2*a) a=a by unfold gap; omega,pal]
  unfold gap
  omega

theorem characterization (x : ℕ) :
    Member x ↔ ∃ a, 0<a ∧ x=2*a ∧ rev a=a ∧ rev (3*a)=5*a := by
  constructor
  · exact reduce
  · rintro ⟨a,p,rfl,h,t⟩
    exact build p h t

theorem ones (j : ℕ) : Flip j (2^j-1) (2^j-1) := by
  induction j with
  | zero => exact .nil
  | succ j ih =>
    have e := Flip.bit ih (show 1<2 by omega)
    have p : 0<2^j := by positivity
    rw [pow_succ]
    rwa [show 2*(2^j-1)+1=2^j*2-1 by omega,show 1*2^j+(2^j-1)=2^j*2-1 by omega] at e

theorem family (j : ℕ) : Member (6*(2^(j+4)-1)) := by
  have p : 0<2^j := by positivity
  have h : Flip 2 2 1 := flipN 2 2 (by norm_num)
  have u : Flip 4 8 1 := flipN 4 8 (by norm_num)
  have v : Flip 4 7 14 := flipN 4 7 (by norm_num)
  let a := 48*2^j-3
  have pal : Flip (j+5+1) a a := by
    have f := (h.join (ones (j+2))).join h.sym
    rw [show 2+(j+2)=j+4 by omega,show j+4+2=j+5+1 by omega,pow_add _ j 2,pow_add _ j 4] at f
    norm_num at f
    convert f using 1 <;> dsimp [a] <;> omega
  have tr : Flip (j+7+1) (3*a) (5*a) := by
    have f := (u.join (ones j)).join v
    rw [show 4+j=j+4 by omega,show j+4+4=j+7+1 by omega,pow_add _ j 4] at f
    norm_num at f
    convert f using 1 <;> dsimp [a] <;> omega
  rw [show 6*(2^(j+4)-1)=2*a by dsimp [a]; rw [pow_add]; norm_num; omega]
  exact build (by dsimp [a]; omega)
    (pal.isRev (by dsimp [a]; rw [pow_add]; norm_num; omega))
    (tr.isRev (by dsimp [a]; rw [pow_add]; norm_num; omega))

theorem unbounded (m : ℕ) : ∃ x>m, Member x := by
  have h := Nat.lt_two_pow_self (n:=m+4)
  exact ⟨_,by omega,family m⟩

#print axioms characterization
#print axioms A179697
#print axioms family
#print axioms unbounded
end ReflectBits

