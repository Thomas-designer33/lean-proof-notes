/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A254313, odd lengths. The apparent rounding error can cross
  a boundary only at the third step. Two excluded squares prevent it.
-/
module
public import TrianglePrefix
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace OddPrefix
open TrianglePrefix

noncomputable def s : ℝ := Real.sqrt (1/2)
noncomputable def u (X : ℕ) : ℝ := Real.sqrt (2*((X:ℝ)^2-1))
noncomputable def offset (X : ℕ) := ⌊Int.fract (u X-1/2)/(1-s)⌋₊

lemma nine (m : ℕ) : 10^m%9=1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ];omega

lemma square (z : ℤ) : 9∣z^2 ∨ z^2%3=1 := by
  let q := (z+1)/3
  let r := z-3*q
  have a : -1≤r := by unfold r q;omega
  have b : r≤1 := by unfold r q;omega
  by_cases t : r=0
  · left
    have m : z=3*q := by unfold r at t;omega
    rw [m,mul_pow]
    exact dvd_mul_right _ _
  · right
    have p : 1≤r^2 := (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs t)
    have v : r^2=1 := by nlinarith
    have w : z^2=3*(3*q^2+2*q*r)+1 := by
      calc
        _=(3*q+r)^2 := by unfold r;ring
        _=_ := by linear_combination v
    omega

lemma obstruction (X n : ℕ) (t : X%9=1) :
    tri n≠(X+3)*X ∧ tri n≠(X+3)*X+1 := by
  have p : ((X:ℤ)+3)*X=9*(((X/9:ℕ):ℤ)*(X+4:ℤ))+4 := by
    have r : (X:ℤ)=9*(X/9:ℕ)+1 := by omega
    linear_combination ((X:ℤ)+4)*r
  have v : (2*(n:ℤ)+1)^2=8*(tri n:ℤ)+1 := by
    have m : 2*(tri n:ℤ)=n*((n:ℤ)+1) := by exact_mod_cast twice n
    linear_combination -4*m
  have y := square (2*(n:ℤ)+1)
  have e : (((X+3)*X:ℕ):ℤ)=((X:ℤ)+3)*X := by push_cast;rfl
  omega

lemma rootBounds {X : ℕ} (h : 10≤X) :
    X+1/2≤u X ∧ u X*s≤X ∧ (X:ℝ)-1/10<u X*s := by
  have x : (10:ℝ)≤X := by exact_mod_cast h
  have y : (u X)^2=2*((X:ℝ)^2-1) :=
    Real.sq_sqrt (by nlinarith [show (10:ℝ)≤X from x])
  have p : 0≤u X := Real.sqrt_nonneg _
  have r : 0≤s := Real.sqrt_nonneg _
  have e : (u X*s)^2=(X:ℝ)^2-1 := by
    rw [mul_pow,y,show s^2=1/2 by exact Real.sq_sqrt (by norm_num)]
    ring
  have w := mul_nonneg p r
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left x (by positivity : (0:ℝ)≤X)]
  · nlinarith
  · nlinarith

lemma slope : 0≤s ∧ s<3/4 := by
  have p : 0≤s := Real.sqrt_nonneg _
  have y : s^2=1/2 := Real.sq_sqrt (by norm_num)
  exact ⟨p,by nlinarith⟩

lemma dataQ {X : ℕ} (h : 10≤X) :
    let q := ⌊u X-1/2⌋₊
    X≤q ∧ offset X≤3 ∧
    ∀ j : ℕ, j≤offset X ↔ 2*((q:ℝ)+j)+1≤2*u X+2*j*s := by
  let q := ⌊u X-1/2⌋₊
  let r := u X-1/2
  have p : (X:ℝ)≤r := by unfold r;linarith [(rootBounds h).1]
  have z : 0≤r := (Nat.cast_nonneg _).trans p
  have d : Int.fract r = r-q := by
    have e : (q:ℝ)=(⌊r⌋:ℝ) := by
      rw [← Int.natCast_floor_eq_floor z,Int.cast_natCast]
    rw [e,Int.fract]
  have a := slope.2
  have b : 0<1-s := by linarith
  have c : 0≤ Int.fract r/(1-s) := div_nonneg (Int.fract_nonneg _) b.le
  refine ⟨Nat.le_floor p,?_,?_⟩
  · apply Nat.le_of_lt_succ
    show ⌊Int.fract r/(1-s)⌋₊<4
    rw [Nat.floor_lt c,div_lt_iff₀ b]
    push_cast
    linarith [Int.fract_lt_one r]
  · intro j
    change j≤⌊Int.fract r/(1-s)⌋₊ ↔ 2*((q:ℝ)+j)+1≤_
    rw [Nat.le_floor_iff c,le_div_iff₀ b,d]
    unfold r
    constructor <;> intro e <;> linarith

lemma threshold {X : ℕ} (h : 10≤X) (t : X%9=1) (j : ℕ) :
    tri (⌊u X-1/2⌋₊+j)<(X+j)*X ↔ j≤offset X := by
  let q := ⌊u X-1/2⌋₊
  obtain ⟨a,b,c⟩ := dataQ h
  change ∀ i : ℕ, i≤offset X ↔ 2*((q:ℝ)+i)+1≤2*u X+2*i*s at c
  change tri (q+j)<(X+j)*X ↔ _
  let L := 2*((q:ℝ)+j)+1
  let R := 2*u X+2*j*s
  let B := ((X:ℝ)+j)*X
  have x : (10:ℝ)≤X := by exact_mod_cast h
  have l : 0≤L := by unfold L;positivity
  have r : 0≤R := by
    have := slope.1
    have p : 0≤u X := Real.sqrt_nonneg _
    unfold R
    positivity
  have el : L^2=8*(tri (q+j):ℝ)+1 := by
    have m : 2*(tri (q+j):ℝ)=((q:ℝ)+j)*(q+j+1) := by exact_mod_cast twice (q+j)
    unfold L
    linear_combination -4*m
  have er : R^2=8*B+1+(2*(j:ℝ)^2-9-8*j*((X:ℝ)-u X*s)) := by
    have v : (u X)^2=2*((X:ℝ)^2-1) := Real.sq_sqrt (by nlinarith)
    have w : s^2=1/2 := Real.sq_sqrt (by norm_num)
    unfold R B
    linear_combination 4*v+4*(j:ℝ)^2*w
  have hb : (((X+j)*X:ℕ):ℝ)=B := by unfold B;push_cast;rfl
  obtain ⟨_,low,high⟩ := rootBounds h
  have e : j≤offset X ↔ L^2≤R^2 := (c j).trans (sq_le_sq₀ l r).symm
  constructor
  · intro y
    by_contra! z
    have v : R^2<L^2 := lt_of_not_ge (fun g => z.not_ge (e.mpr g))
    have m : (tri (q+j):ℝ)+1≤B := by
      rw [← hb]
      exact_mod_cast y
    have w : 1≤(j:ℝ) := by exact_mod_cast (show 1≤j by omega)
    have g : (X:ℝ)-u X*s≤1/10 := by linarith
    nlinarith only [el,er,v,m,w,mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ)≤j),
      mul_le_mul_of_nonneg_left w (by positivity : (0:ℝ)≤j)]
  · intro y
    have v := e.mp y
    have w := mul_le_mul_of_nonneg_left low (by positivity : (0:ℝ)≤j)
    by_cases p : j≤2
    · have z : (j:ℝ)≤2 := by exact_mod_cast p
      have m : (tri (q+j):ℝ)<B := by nlinarith [show (0:ℝ)≤j by positivity]
      rw [← hb] at m
      exact_mod_cast m
    · have z : j=3 := by omega
      have u' : (j:ℝ)=3 := by exact_mod_cast z
      have m : (tri (q+j):ℝ)<B+2 := by
        nlinarith only [el,er,v,w,u',congrArg (fun x : ℝ => x^2) u']
      rw [← hb] at m
      have d : tri (q+j)<(X+j)*X+2 := by exact_mod_cast m
      subst j
      have := obstruction X (q+3) t
      omega

lemma five {X : ℕ} (h : 5∣X) (n : ℕ) : tri n+1≠X*X := by
  intro y
  let z : ℤ := 2*n+1
  let q := (z+2)/5
  let r := z-5*q
  have l : -2≤r := by unfold r q;omega
  have t : r≤2 := by unfold r q;omega
  have q1 : 0≤r^2 := sq_nonneg _
  have q2 : r^2≤4 := by nlinarith
  have e : z^2=5*(5*q^2+2*q*r)+r^2 := by unfold r;ring
  have v : z^2=8*(tri n:ℤ)+1 := by
    have m : 2*(tri n:ℤ)=n*((n:ℤ)+1) := by exact_mod_cast twice n
    unfold z
    linear_combination -4*m
  have w : 5∣X*X := dvd_mul_of_dvd_left h _
  have := square r
  omega

theorem positiveLength (m : ℕ) (h : 0<m) :
    let X := 10^m
    firstMissing (10*X*X) (X+offset X) := by
  let X := 10^m
  have x : 10≤X := Nat.le_self_pow h.ne' _
  let q := ⌊u X-1/2⌋₊
  have t (j : ℕ) : tri (q+j)<(X+j)*X ↔ j≤offset X := threshold x (nine m) j
  obtain ⟨a,b,_⟩ := dataQ x
  change X≤q at a
  change firstMissing (10*X*X) (X+offset X)
  constructor
  · refine ⟨by omega,?_⟩
    rw [block m (by rfl) (by omega) (by omega)]
    exact skip ((t _).mpr le_rfl) (le_of_not_gt fun z => Nat.not_succ_le_self _ ((t _).mp z))
  · rintro k ⟨v,l⟩
    by_contra! p
    apply l
    by_cases d : k<X
    · exact early (m+1) m (pow_succ' (10:ℕ) m).symm rfl le_rfl v (by omega) (.inr (by omega))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : X≤k)
    rw [block m (by rfl) (by omega) (by omega)]
    have w : tri (q+(j+1))<(X+(j+1))*X := (t _).mpr (by omega)
    have f : X*X≤tri (q+1) := by
      have y : u X-1/2<(q:ℝ)+1 := Nat.lt_floor_add_one _
      have u2 : (u X)^2=2*((X:ℝ)^2-1) := Real.sq_sqrt (by
        have z : (10:ℝ)≤X := by exact_mod_cast x
        nlinarith)
      have e : 2*(tri (q+1):ℝ)=((q:ℝ)+1)*(q+1+1) := by exact_mod_cast twice (q+1)
      by_contra! z
      have m5 : 5∣X := dvd_pow (by omega) h.ne'
      have g : (tri (q+1):ℝ)+2≤(X:ℝ)*X := by
        exact_mod_cast (show tri (q+1)+2≤X*X by have := five m5 (q+1);omega)
      have d' : (u X)^2<((q:ℝ)+1+1/2)^2 :=
        (sq_lt_sq₀ (show 0≤u X from Real.sqrt_nonneg _) (by positivity)).mpr (by linarith)
      nlinarith only [g,e,d',u2]
    refine ⟨q+(j+1),?_,w⟩
    clear p w l d v
    induction j with
    | zero => exact f
    | succ j ih =>
      rw [show q+(j+1+1)=q+(j+1)+1 by omega,tri,show X+(j+1)=X+j+1 by omega,add_mul,one_mul]
      omega

lemma first : firstMissing 10 (1+offset 1) := by
  have b : 1/2≤s := by
    have t : s^2=1/2 := Real.sq_sqrt (by norm_num)
    nlinarith [slope.1]
  have e : Int.fract (u 1-1/2)=1/2 := by
    have v : u 1=0 := by norm_num [u]
    rw [v,Int.fract,show ⌊(0:ℝ)-1/2⌋=(-1:ℤ) by rw [Int.floor_eq_iff];norm_num]
    norm_num
  have z : offset 1=1 := by
    rw [offset,e,Nat.floor_eq_iff' (by omega : (1:ℕ)≠0)]
    have t : 0<1-s := by linarith [slope.2]
    rw [le_div_iff₀ t,div_lt_iff₀ t]
    norm_num
    constructor <;> linarith [slope.2]
  rw [z]
  constructor
  · refine ⟨by omega,?_⟩
    rw [show 10=10*1 by rfl,block (X:=1) 0 rfl (by omega) (by omega)]
    exact skip (i:=1) (by norm_num [tri]) (by norm_num [tri])
  · rintro k ⟨h,v⟩
    by_contra! t
    have p : k=1 := by omega
    exact v ⟨1,0,by norm_num [tri],by norm_num [tri],by norm_num [p,tri],by norm_num [p,tri]⟩

theorem oddLength (m : ℕ) :
    firstMissing (10^(2*m+1))
      (10^m+⌊Int.fract ((Real.sqrt (8*((100:ℝ)^m-1))-1)/2)/(1-Real.sqrt (1/2))⌋₊) := by
  have a : ((10^m:ℕ):ℝ)^2=(100:ℝ)^m := by
    push_cast
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  have r : Real.sqrt (8*((100:ℝ)^m-1))=2*u (10^m) := by
    rw [u,a,show 8*((100:ℝ)^m-1)=2^2*(2*((100:ℝ)^m-1)) by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
  rw [r,show (2*u (10^m)-1)/2=u (10^m)-1/2 by ring,pow_succ',two_mul m,pow_add,← mul_assoc]
  change firstMissing _ (10^m+offset (10^m))
  by_cases h : m=0
  · subst m
    exact first
  · exact positiveLength m (by omega)

#print axioms obstruction
#print axioms five
#print axioms threshold
#print axioms oddLength

end OddPrefix
end
