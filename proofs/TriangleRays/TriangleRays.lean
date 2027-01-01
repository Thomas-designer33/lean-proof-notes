/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Three rays of the Berggren tree and the unique extrema of the area
  in each row. The coordinates are the positive gap and smaller parameter
  in Euclid's parametrization. Row one has depth zero.
-/
module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace TriangleRays

inductive Path where
  | root
  | L (p : Path)
  | M (p : Path)
  | R (p : Path)

open Path

def depth : Path → ℕ
  | root => 0
  | L p | M p | R p => depth p + 1

/-- One-based column of a node, as in A321768. -/
def col : Path → ℕ
  | root => 1
  | L p => 3 * col p - 2
  | M p => 3 * col p - 1
  | R p => 3 * col p

def coords : Path → ℤ × ℤ
  | root => (1, 1)
  | L p => let (x,y) := coords p; (x,x+y)
  | M p => let (x,y) := coords p; (x+2*y,x+y)
  | R p => let (x,y) := coords p; (x+2*y,y)

def x (p : Path) := (coords p).1
def y (p : Path) := (coords p).2

@[simp] theorem xL (p : Path) : x (L p) = x p := rfl
@[simp] theorem yL (p : Path) : y (L p) = x p + y p := rfl
@[simp] theorem xM (p : Path) : x (M p) = x p + 2*y p := rfl
@[simp] theorem yM (p : Path) : y (M p) = x p + y p := rfl
@[simp] theorem xR (p : Path) : x (R p) = x p + 2*y p := rfl
@[simp] theorem yR (p : Path) : y (R p) = y p := rfl

def a (p : Path) := x p * (x p + 2*y p)
def b (p : Path) := 2 * y p * (x p + y p)
def c (p : Path) := (x p + y p)^2 + y p^2
def per (p : Path) := a p + b p + c p
def area (p : Path) := a p * b p / 2

theorem base : (a root,b root,c root) = (3,4,5) := by
  norm_num [a,b,c,x,y,coords]

theorem branchL (p : Path) : (a (L p), b (L p), c (L p)) =
    (a p - 2*b p + 2*c p, 2*a p - b p + 2*c p, 2*a p - 2*b p + 3*c p) := by
  simp only [a,b,c,xL,yL,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem branchM (p : Path) : (a (M p), b (M p), c (M p)) =
    (a p + 2*b p + 2*c p, 2*a p + b p + 2*c p, 2*a p + 2*b p + 3*c p) := by
  simp only [a,b,c,xM,yM,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem branchR (p : Path) : (a (R p), b (R p), c (R p)) =
    (-a p + 2*b p + 2*c p, -2*a p + b p + 2*c p, -2*a p + 2*b p + 3*c p) := by
  simp only [a,b,c,xR,yR,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem factor (p : Path) :
    area p = (x p + 2*y p) * (x p + y p) * x p * y p := by
  unfold area a b
  rw [show x p * (x p + 2*y p) * (2*y p * (x p + y p)) =
    ((x p + 2*y p) * (x p + y p) * x p * y p) * 2 by ring]
  exact Int.mul_ediv_cancel _ (by norm_num)

def left : ℕ → Path
  | 0 => root
  | d+1 => L (left d)

def mid : ℕ → Path
  | 0 => root
  | d+1 => M (mid d)

def right : ℕ → Path
  | 0 => root
  | d+1 => R (right d)

theorem indices (d : ℕ) :
    depth (left d) = d ∧ depth (mid d) = d ∧ depth (right d) = d ∧
    col (left d) = 1 ∧ col (mid d) = (3^d+1)/2 ∧ col (right d) = 3^d := by
  have h : 2 * col (mid d) = 3^d+1 := by
    induction d with
    | zero => rfl
    | succ d ih => rw [mid,col,pow_succ]; omega
  suffices depth (left d) = d ∧ depth (mid d) = d ∧ depth (right d) = d ∧
      col (left d) = 1 ∧ col (right d) = 3^d by omega
  clear h
  induction d with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ d ih =>
    rcases ih with ⟨i,j,k,l,r⟩
    refine ⟨congrArg Nat.succ i,congrArg Nat.succ j,congrArg Nat.succ k,?_,?_⟩
    · rw [left,col,l]
    · rw [right,col,r,pow_succ,mul_comm]

theorem covers (d k : ℕ) (lo : 0 < k) (hi : k ≤ 3^d) :
    ∃ p, depth p = d ∧ col p = k := by
  induction d generalizing k with
  | zero =>
    rw [pow_zero] at hi
    exact ⟨root,rfl,by rw [col]; omega⟩
  | succ d ih =>
    rw [pow_succ] at hi
    obtain ⟨p,hp,hk⟩ := ih ((k+2)/3) (by omega) (by omega)
    by_cases h : 3 * col p - 2 = k
    · exact ⟨L p,by rw [depth,hp],h⟩
    by_cases h' : 3 * col p - 1 = k
    · exact ⟨M p,by rw [depth,hp],h'⟩
    exact ⟨R p,by rw [depth,hp],by rw [col]; omega⟩

/-- At depth d the sum x+2y starts at 3 and rises by at least 2 per step. -/
theorem lower (p : Path) :
    1 ≤ x p ∧ 1 ≤ y p ∧ 2*(depth p:ℤ)+3 ≤ x p + 2*y p := by
  induction p with
  | root => norm_num [x,y,coords,depth]
  | L p ih | M p ih | R p ih =>
    simp only [depth,Nat.cast_add,Nat.cast_one,xL,yL,xM,yM,xR,yR]
    omega

theorem gap_one (p : Path) (h : x p = 1) : p = left (depth p) := by
  induction p with
  | root => rfl
  | L p ih =>
    rw [depth,left]
    exact congrArg L (ih h)
  | M p _ | R p _ =>
    have h' := lower p
    change x p + 2*y p = 1 at h
    omega

theorem edges (d : ℕ) : x (left d) = 1 ∧ y (left d) = (d:ℤ)+1 ∧
    x (right d) = 2*(d:ℤ)+1 ∧ y (right d) = 1 := by
  induction d with
  | zero => norm_num [left,right,x,y,coords]
  | succ d ih =>
    simp only [left,right,xL,yL,xR,yR,Nat.cast_succ]
    omega

/-- Both coordinates are largest on the middle ray. Together they determine
the maximizing path uniquely, even when one coordinate alone ties. -/
theorem upper (p : Path) :
    x p ≤ x (mid (depth p)) ∧ y p ≤ y (mid (depth p)) ∧
    (p = mid (depth p) ∨ x p + y p < x (mid (depth p)) + y (mid (depth p))) := by
  induction p with
  | root => exact ⟨le_rfl,le_rfl,Or.inl rfl⟩
  | L p ih | R p ih =>
    have h := lower p
    simp only [depth,mid,xL,yL,xM,yM,xR,yR]
    exact ⟨by omega,by omega,Or.inr (by omega)⟩
  | M p ih =>
    simp only [depth,mid,xM,yM]
    refine ⟨by omega,by omega,?_⟩
    rcases ih.2.2 with h|h
    · exact Or.inl (congrArg M h)
    · exact Or.inr (by omega)

/-- The local factorization giving the lower bound. -/
theorem area_gap (p : Path) :
    4 * area p = (x p + 2*y p) * ((x p + 2*y p)^2 - 1) +
      (x p + 2*y p) * (x p - 1) * (4*y p*(x p+y p) - x p - 1) := by
  rw [factor]
  ring

theorem min_area (p : Path) :
    area (left (depth p)) ≤ area p ∧
    (area (left (depth p)) = area p ↔ p = left (depth p)) := by
  obtain ⟨hx,hy,hu⟩ := lower p
  have hl : 4 * area (left (depth p)) = (2*(depth p:ℤ)+3) *
      ((2*(depth p:ℤ)+3)^2-1) := by
    rw [area_gap,(edges _).1,(edges _).2.1]
    ring
  have hm : (2*(depth p:ℤ)+3) * ((2*(depth p:ℤ)+3)^2-1) ≤
      (x p + 2*y p) * ((x p + 2*y p)^2-1) := by
    apply mul_le_mul hu _ _ (by omega)
    · nlinarith
    · nlinarith
  by_cases he : x p = 1
  · have eq := gap_one p he
    have ha := congrArg area eq
    exact ⟨ha.ge,iff_of_true ha.symm eq⟩
  have hp : 0 < 4*y p*(x p+y p) - x p - 1 := by nlinarith
  have hpos := mul_pos (mul_pos (show 0 < x p+2*y p by omega)
    (show 0 < x p - 1 by omega)) hp
  have ht : area (left (depth p)) < area p := by linarith only [hl,hm,hpos,area_gap p]
  exact ⟨ht.le, ⟨fun h => (ht.ne h).elim,fun h => congrArg area h.symm⟩⟩

theorem max_area (p : Path) :
    area p ≤ area (mid (depth p)) ∧
    (area p = area (mid (depth p)) ↔ p = mid (depth p)) := by
  obtain ⟨hx,hy,_⟩ := lower p
  obtain ⟨ux,uy,h⟩ := upper p
  rcases h with eq|hs
  · have ha := congrArg area eq
    exact ⟨ha.le,iff_of_true ha eq⟩
  have ht : area p < area (mid (depth p)) := by
    rw [factor,factor]
    have h1 := show 0 < x p by omega
    have h2 := show 0 < y p by omega
    have h3 := show 0 < x (mid (depth p)) by omega
    have h4 := show 0 < y (mid (depth p)) by omega
    apply lt_of_lt_of_le (b :=
      (x p + 2*y p) * (x (mid (depth p))+y (mid (depth p))) * x p * y p)
    · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hs (by positivity)) h1) h2
    · gcongr
  exact ⟨ht.le, ⟨fun h' => (ht.ne h').elim,fun h' => congrArg area h'⟩⟩

/-- Starting at row zero gives the two Pell recurrences with their usual seeds. -/
def pellPair : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => let (r,s) := pellPair n; (r+2*s,r+s)

def U (n : ℕ) := (pellPair n).1
def P (n : ℕ) := (pellPair n).2

theorem Ustep (n : ℕ) : U (n+1) = U n + 2*P n := rfl
theorem Pstep (n : ℕ) : P (n+1) = U n + P n := rfl

theorem pell (n : ℕ) : P 0 = 0 ∧ P 1 = 1 ∧ U 0 = 1 ∧ U 1 = 1 ∧
    P (n+1+1) = 2*P (n+1) + P n ∧ U (n+1+1) = 2*U (n+1) + U n := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩ <;> simp only [Pstep,Ustep] <;> ring

theorem center (d : ℕ) : x (mid d) = U (d+1) ∧ y (mid d) = P (d+1) := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [mid,xM,yM,ih.1,ih.2,Ustep (d+1),Pstep (d+1)]
    exact ⟨rfl,rfl⟩

def evenLeg (n : ℕ) := 2 * P n * P (n+1)
def hyp (n : ℕ) := P (n+1)^2 + P n^2
def border (n : ℕ) := 2 * P (n+1) * U (n+1)
def content (n : ℕ) := U n * U (n+1) * P n * P (n+1)

/-- Row n = d+1. This uses A046727(n) = U(n) U(n+1) for positive n. -/
theorem mid_values (d : ℕ) :
    a (mid d) = U (d+1)*U (d+1+1) ∧ b (mid d) = evenLeg (d+1) ∧
    c (mid d) = hyp (d+1) ∧ per (mid d) = border (d+1) ∧
    area (mid d) = content (d+1) := by
  rw [factor]
  simp only [per,a,b,c,evenLeg,hyp,border,content,(center d).1,(center d).2,
    Ustep (d+1), Pstep (d+1)]
  refine ⟨trivial,trivial,trivial,?_,?_⟩ <;> ring

/-- A046729 and A001653(n+1), the even leg and hypotenuse. -/
theorem leg_recurrences (n : ℕ) :
    evenLeg 0 = 0 ∧ evenLeg 1 = 4 ∧ evenLeg 2 = 20 ∧
    evenLeg (n+1+1+1) = 5*evenLeg (n+1+1)+5*evenLeg (n+1)-evenLeg n ∧
    hyp 0 = 1 ∧ hyp 1 = 5 ∧ hyp (n+1+1) = 6*hyp (n+1) - hyp n := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (solve | norm_num [evenLeg,hyp,P,pellPair]) |
    (simp only [evenLeg,hyp,Pstep,Ustep]; ring)

/-- A001542(n+1) and A029549(n), the perimeter and area. -/
theorem size_recurrences (n : ℕ) :
    border 0 = 2 ∧ border 1 = 12 ∧ border (n+1+1) = 6*border (n+1) - border n ∧
    content 0 = 0 ∧ content 1 = 6 ∧ content 2 = 210 ∧
    content (n+1+1+1) = 35*content (n+1+1) - 35*content (n+1) + content n := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (solve | norm_num [border,content,P,U,pellPair]) |
    (simp only [border,content,Pstep,Ustep]; ring)

theorem side_values (d : ℕ) :
    let n := (d:ℤ)+1
    (a (left d),b (left d),c (left d)) = (2*n+1,2*n*(n+1),2*n*(n+1)+1) ∧
    (a (right d),b (right d),c (right d)) = (4*n^2-1,4*n,4*n^2+1) ∧
    per (left d) = 2*(n+1)*(2*n+1) ∧ per (right d) = 4*n*(2*n+1) ∧
    area (left d) = n*(n+1)*(2*n+1) ∧ area (right d) = (2*n-1)*(2*n)*(2*n+1) := by
  obtain ⟨i,j,k,l⟩ := edges d
  simp only [factor,per,a,b,c,i,j,k,l,Prod.mk.injEq]
  repeat' first | constructor | ring

/-- u and v in the second parametrization, and the usual Euclidean pair.
The program in A321785 takes the square root of c-b. -/
theorem parameters (p : Path) :
    0 < x p ∧ 0 < y p ∧
    c p - b p = x p^2 ∧ c p + b p = (x p+2*y p)^2 ∧
    c p + a p = 2*(x p+y p)^2 ∧ c p - a p = 2*y p^2 ∧
    a p^2 + b p^2 = c p^2 := by
  have h := lower p
  refine ⟨by omega,by omega,?_,?_,?_,?_,?_⟩ <;> simp only [c,b,a] <;> ring

/-- At the root the square proposed in the title of A321785 is seven,
whereas the stated first term is one. -/
theorem title_counterexample : b root^2 - a root^2 = 7 ∧
    b root^2 - a root^2 ≠ (1:ℤ)^2 ∧ c root - b root = 1 := by
  norm_num [a,b,c,x,y,coords]

/-- Reading the last ternary digit recovers a path from its column. -/
def decode : ℕ → ℕ → Path
  | 0, _ => root
  | d+1, k =>
    let p := decode d ((k+2)/3)
    if k%3 = 1 then L p else if k%3 = 2 then M p else R p

theorem decode_col (p : Path) : decode (depth p) (col p) = p := by
  have h : ∀ q, 0 < col q := by
    intro q
    induction q <;> rw [col] <;> omega
  induction p with
  | root => rfl
  | L p ih =>
    have hp := h p
    simp only [depth,col,decode,show (3*col p-2)%3 = 1 by omega,ite_true,
      show (3*col p-2+2)/3 = col p by omega,ih]
  | M p ih =>
    have hp := h p
    simp only [depth,col,decode,show (3*col p-1)%3 = 2 by omega,
      show (3*col p-1+2)/3 = col p by omega,ih]
    norm_num
  | R p ih =>
    simp only [depth,col,decode,show (3*col p)%3 = 0 by omega,
      show (3*col p+2)/3 = col p by omega,ih]
    norm_num

#print axioms decode_col
#print axioms base
#print axioms branchL
#print axioms branchM
#print axioms branchR
#print axioms indices
#print axioms covers
#print axioms min_area
#print axioms max_area
#print axioms pell
#print axioms mid_values
#print axioms leg_recurrences
#print axioms size_recurrences
#print axioms side_values
#print axioms parameters
#print axioms title_counterexample

end TriangleRays
end
