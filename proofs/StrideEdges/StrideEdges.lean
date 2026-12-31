/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Twelve arithmetic subsequence identities of A276472.
  The two traces of the Fibonacci transition are 18 and 123.
-/
module
public import PascalEdges
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace StrideEdges
open PascalEdges

def U (k a b r : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | n+2 => k * U k a b r (n+1) - U k a b r n + r

theorem scale (f : ℕ → ℤ) (k a b r c d : ℤ)
    (recF : ∀ n, f (n+2) + f n = k * f (n+1))
    (start : f 0 = c+d*a) (next : f 1 = c+d*b) (bal : 2*c+d*r = k*c)
    (n : ℕ) : f n = c+d*U k a b r n := by
  induction n using Nat.twoStepInduction with
  | zero => exact start
  | one => exact next
  | more n i j =>
    have z := recF n
    rw [i,j] at z
    rw [U]
    linarith only [z,bal]

theorem hop3 (m : ℕ) :
    E (m+3) = 5*E m+8*O m ∧ O (m+3) = 8*E m+13*O m := by
  simp only [evenStep,oddStep]
  constructor <;> omega

theorem hop5 (m : ℕ) :
    E (m+5) = 34*E m+55*O m ∧ O (m+5) = 55*E m+89*O m := by
  simp only [evenStep,oddStep]
  constructor <;> omega

def line (x y : ℤ) (m : ℕ) : ℤ := x*E m+y*O m

theorem third (x y a b r c d : ℤ)
    (start : y = c+d*a) (next : 8*x+13*y = c+d*b) (bal : 2*c+d*r = 18*c)
    (n : ℕ) : line x y (3*n) = c+d*U 18 a b r n := by
  apply scale (fun j => line x y (3*j)) _ _ _ _ _ _ _ _ _ bal n
  · intro j
    dsimp [line]
    rw [show 3*(j+2)=3*j+3+3 by omega,show 3*(j+1)=3*j+3 by omega,
      (hop3 (3*j+3)).1,(hop3 (3*j+3)).2,(hop3 (3*j)).1,(hop3 (3*j)).2]
    push_cast
    ring
  · simpa [line,E,O] using start
  · change line x y (0+3) = _
    unfold line
    rw [(hop3 0).1,(hop3 0).2]
    simp [E,O]
    linarith only [next]

theorem fifth (n : ℕ) : line 7 11 (5*n) = 11*U 123 1 124 0 n := by
  have h : ∀ j, line 7 11 (5*(j+2)) + line 7 11 (5*j) = 123*line 7 11 (5*(j+1)) := by
    intro j
    unfold line
    rw [show 5*(j+2)=5*j+5+5 by omega,show 5*(j+1)=5*j+5 by omega,
      (hop5 (5*j+5)).1,(hop5 (5*j+5)).2,(hop5 (5*j)).1,(hop5 (5*j)).2]
    push_cast
    ring
  have z : line 7 11 (0+5) = 0+11*124 := by
    rw [line,(hop5 0).1,(hop5 0).2]
    norm_num [E,O]
  simpa using scale (fun j => line 7 11 (5*j)) 123 1 124 0 0 11 h
    (by norm_num [line,E,O]) z (by norm_num) n

variable {T : ℕ → ℕ → ℕ} (h : Triangle T)
include h

theorem thirdLeft (m : ℕ) :
    (T (3*m+3) 1 : ℤ) = 4*U 18 1 19 0 m ∧
    (T (3*m+3) 1 : ℤ) = 4+8*U 18 0 9 8 m ∧
    (T (3*m+4) 3 : ℤ) = 8*U 18 1 10 (-8) m := by
  have x : (T (3*m+3) 1 : ℤ) = line 3 4 (3*m) := by
    rw [(edges h (3*m+1)).1,evenStep,oddStep,line]
    push_cast
    ring
  rw [(depthThree h (3*m+1)).1, Nat.cast_add, x]
  refine ⟨?_,?_,?_⟩
  · simpa using third 3 4 1 19 0 0 4 (by norm_num) (by norm_num) (by norm_num) m
  · exact third 3 4 0 9 8 4 8 (by norm_num) (by norm_num) (by norm_num) m
  · push_cast
    linarith only [third 3 4 1 10 (-8) (-4) 8 (by norm_num) (by norm_num) (by norm_num) m]

theorem thirdRight (m : ℕ) :
    (T (3*m+2) (3*m+2) : ℤ) = 2+32*U 18 0 1 1 m ∧
    (T (3*m+3) (3*m+1) : ℤ) = 4+32*U 18 0 1 1 m ∧
    (T (3*m+2) (3*m+2) : ℤ) = 2*U 18 1 17 0 m := by
  have x : (T (3*m+2) (3*m+2) : ℤ) = line 1 2 (3*m) := by
    rw [(edges h (3*m)).2.2.2,line]
    push_cast
    ring
  rw [(depthThree h (3*m)).2,Nat.cast_add,x]
  have v := third 1 2 0 1 1 2 32 (by norm_num) (by norm_num) (by norm_num) m
  refine ⟨v,?_,?_⟩
  · push_cast
    linarith only [v]
  · simpa using third 1 2 1 17 0 0 2 (by norm_num) (by norm_num) (by norm_num) m

theorem second (m : ℕ) :
    (T (3*m+2) 2 : ℤ) = 2+16*U 18 0 1 2 m ∧
    (T (3*m+2) 2 : ℤ) = 2*U 18 1 9 0 m := by
  have x : (T (3*m+2) 2 : ℤ) = line (-1) 2 (3*m) := by
    have v := congrArg (Nat.cast : ℕ → ℤ) (edges h (3*m)).2.1
    unfold line
    push_cast at v
    linarith only [v]
  rw [x]
  refine ⟨third (-1) 2 0 1 2 2 16 (by norm_num) (by norm_num) (by norm_num) m,?_⟩
  simpa using third (-1) 2 1 9 0 0 2 (by norm_num) (by norm_num) (by norm_num) m

theorem oddRight (m : ℕ) : T (2*m+1) (2*m+1) = Nat.fib (4*m+1) := by
  have v (j : ℕ) : T (j+1) (j+1) = O j := by
    cases j with
    | zero => simp [h.top,O]
    | succ j => exact (edges h j).2.2.2.trans (oddStep j).symm
  rw [v,O,show 2*(2*m)+1=4*m+1 by omega]

theorem fifthLeft (m : ℕ) : (T (5*m+4) 1 : ℤ) = 11*U 123 1 124 0 m := by
  rw [← fifth,(edges h (5*m+2)).1,line]
  simp only [evenStep,oddStep]
  push_cast
  ring

theorem gapFour (m : ℕ) :
    T (m+9) 3 = T (m+5) 3 + 15*Nat.fib (2*m+9) := by
  rw [(depthThree h (m+6)).1,(depthThree h (m+2)).1,
    (edges h (m+6)).1,(edges h (m+2)).1,
    show 2*m+9=2*(m+4)+1 by omega,← O,
    (hop3 (m+3)).1,(hop3 (m+3)).2]
  simp only [evenStep,oddStep]
  omega

theorem gapFive (m : ℕ) :
    T (m+9) 3 + 11*E (m+4) = T (m+4) 3 + 22*O (m+4) := by
  rw [(depthThree h (m+6)).1,(depthThree h (m+1)).1,
    (edges h (m+6)).1,(edges h (m+1)).1,
    (hop5 (m+1)).1,(hop5 (m+1)).2,
    (hop3 (m+1)).1,(hop3 (m+1)).2]
  omega

#print axioms scale
#print axioms thirdLeft
#print axioms thirdRight
#print axioms second
#print axioms oddRight
#print axioms fifthLeft
#print axioms gapFour
#print axioms gapFive

end StrideEdges
end
