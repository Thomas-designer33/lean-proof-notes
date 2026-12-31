/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A264977. The two marked formulas concern a point three below
  3 * 2^n. The first holds. The second holds with +2 in the
  argument, while -2 gives a different formula from n=3 on.
-/
module
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring

@[expose] public section
namespace SternShift

def f (n : ℕ) : ℕ :=
  if n<2 then n else if n%2=0 then 2*f (n/2) else f (n/2) ^^^ f (n/2+1)
termination_by n
decreasing_by all_goals omega

@[simp] lemma firstZero : f 0=0 := by rw [f,ite_eq_left (by omega)]
@[simp] lemma firstOne : f 1=1 := by rw [f,ite_eq_left (by omega)]

theorem even (n : ℕ) : f (2*n)=2*f n := by
  by_cases z : n=0
  · subst n;simp
  rw [f,ite_eq_right (by omega),ite_eq_left (by omega),show 2*n/2=n by omega]

theorem odd (n : ℕ) : f (2*n+1)=f n ^^^ f (n+1) := by
  by_cases z : n=0
  · subst n;simp
  rw [f,ite_eq_right (by omega),ite_eq_right (by omega),show (2*n+1)/2=n by omega]

lemma twice (x y : ℕ) : 2*x ^^^ 2*y = 2*(x ^^^ y) := by
  simpa [Nat.bit_false] using Nat.xor_bit false x false y

lemma mixed (x y : ℕ) : 2*x ^^^ (2*y+1) = 2*(x ^^^ y)+1 := by
  simpa [Nat.bit_true,Nat.bit_false] using Nat.xor_bit false x true y

lemma top (r : ℕ) : 3 ^^^ 2^(r+2) = 2^(r+2)+3 := by
  have h : Even (2*2^r:ℕ) := ⟨2^r,by omega⟩
  rw [Nat.xor_comm,pow_succ',pow_succ' 2 r,show (3:ℕ)=2*1+1 by rfl,mixed,
    Nat.xor_one_of_even h]
  omega

lemma both (r : ℕ) : 3*2^r = 2^r ^^^ 2^(r+1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ' _ r] at ih
    rw [pow_succ' _ (r+1),pow_succ' _ r,twice,← ih];ring

def M (r : ℕ) := 3*2^r
def index (r : ℕ) := 3*(2^r-1)

lemma pos (r : ℕ) : 3≤M r := by
  have h : 1≤(2:ℕ)^r := Nat.one_le_two_pow
  unfold M
  omega

lemma scale (r : ℕ) : M (r+1)=2*M r := by unfold M;rw [pow_succ];ring
lemma loc (r : ℕ) : index r=M r-3 := by rw [index,M,Nat.mul_sub,mul_one]

lemma f2 : f 2=2 := by
  change f (2*1)=2
  rw [even,firstOne]

lemma f3 : f 3=3 := by
  change f (2*1+1)=3
  rw [odd,firstOne,f2]
  rfl

lemma fixed (r : ℕ) : f (M r)=M r := by
  induction r with
  | zero => exact f3
  | succ r ih => rw [scale,even,ih]

theorem boundary (r : ℕ) : f (M r-1)=3 ^^^ 2^r := by
  induction r with
  | zero => exact f2
  | succ r ih =>
    have p := pos r
    rw [scale,show 2*M r-1=2*(M r-1)+1 by omega,odd,ih,
      show M r-1+1=M r by omega,fixed,Nat.xor_assoc]
    have a : M r=2^r ^^^ 2^(r+1) := both r
    rw [a,← Nat.xor_assoc (2^r),Nat.xor_self,Nat.zero_xor]

lemma near (r : ℕ) : f (M (r+1)-2)=6 ^^^ 2^(r+1) := by
  rw [scale,show 2*M r-2=2*(M r-1) by omega,even,boundary,← twice,pow_succ']

theorem first (n : ℕ) (p : 2≤n) : f (index n)=5 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [show 2+r=r+1+1 by omega,loc,scale]
  have t := pos (r+1)
  rw [show 2*M (r+1)-3=2*(M (r+1)-2)+1 by omega,odd,near,
    show M (r+1)-2+1=M (r+1)-1 by omega,boundary,
    Nat.xor_assoc,Nat.xor_comm 3,← Nat.xor_assoc (2^(r+1)) _ 3,Nat.xor_self,Nat.zero_xor]
  rfl

theorem corrected (n : ℕ) (p : 2≤n) : f (index n+2)=2^n+3 := by
  have a := pos n
  rw [loc,show M n-3+2=M n-1 by omega,boundary]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [add_comm 2,top]

theorem actual (r : ℕ) : f (index (r+3)-2)=2^(r+2)+3 := by
  have a := pos (r+2)
  rw [loc,scale,show 2*M (r+2)-3-2=2*(M (r+2)-3)+1 by omega,odd,← loc,
    first _ (by omega),loc,show M (r+2)-3+1=M (r+2)-2 by omega,near,
    ← Nat.xor_assoc,show (5:ℕ) ^^^ 6=3 by rfl,top]

theorem second (n : ℕ) (p : 2≤n) : f (index n-2)=2^n+3 ↔ n=2 := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (by omega : 3≤n)
    rw [e,add_comm 3,actual,pow_succ _ (r+2)] at h
    have z : 1≤(2:ℕ)^(r+2) := Nat.one_le_two_pow
    omega
  · rintro rfl
    change f (2*3+1)=7
    rw [odd,f3,show 3+1=2*2 by rfl,even,f2]
    rfl

#print axioms even
#print axioms odd
#print axioms boundary
#print axioms first
#print axioms corrected
#print axioms actual
#print axioms second

lemma carry (u v : ℕ) : (2*u ^^^ (2*v+1))%4=(2*u+(2*v+1))%4 := by
  rw [mixed]
  have a := Nat.xor_mod_two_eq (m:=u) (n:=v)
  omega

lemma opposite {x y : ℕ} (h : x%2≠y%2) : (x ^^^ y)%4=(x+y)%4 := by
  by_cases l : x%2=0
  · have a := carry (x/2) (y/2)
    rwa [show 2*(x/2)=x by omega,show 2*(y/2)+1=y by omega] at a
  · have a := carry (y/2) (x/2)
    rwa [show 2*(y/2)=y by omega,show 2*(x/2)+1=x by omega,Nat.xor_comm,add_comm] at a

theorem residue (n : ℕ) : f n%4=n%4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases l : n<2
    · rw [f,ite_eq_left l]
    have x := ih (n/2) (by omega)
    rw [f,ite_eq_right l]
    by_cases e : n%2=0
    · rw [ite_eq_left e];omega
    · have y := ih (n/2+1) (by omega)
      rw [ite_eq_right e,opposite (by omega)]
      omega

theorem defect (n : ℕ) : 4∣n-f n := by
  have h := residue n
  omega

#print axioms residue
#print axioms defect

end SternShift
end
