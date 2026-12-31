/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The alternate-row predictions in A276472. Doubling the index and
  using Cassini's identity gives one quadratic description of the borders.
-/
module
public import PascalEdges

@[expose] public section
noncomputable section
namespace AlternateEdges
open PascalEdges

theorem cassini (m : ℕ) : O m ^ 2 = E m ^ 2 + E m * O m + 1 := by
  induction m with
  | zero => simp [E,O]
  | succ m ih =>
    rw [oddStep,evenStep]
    nlinarith only [ih]

theorem doubling (m : ℕ) :
    E (2*m) + E m ^ 2 = 2*E m*O m ∧ O (2*m) = E m ^ 2 + O m ^ 2 := by
  induction m with
  | zero => simp [E,O]
  | succ m ih =>
    obtain ⟨a,b⟩ := ih
    rw [show 2*(m+1)=2*m+1+1 by omega]
    simp only [evenStep, oddStep]
    constructor <;> nlinarith only [a,b]

theorem thirdProduct (m : ℕ) : 3 ∣ E m * (E m + O m) := by
  induction m with
  | zero => simp [E]
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    rw [evenStep,oddStep]
    exact ⟨2*t+O m*(E m+O m),by nlinarith only [ht]⟩

variable {T : ℕ → ℕ → ℕ} (h : Triangle T)
include h

theorem evenRows (m : ℕ) :
    T (2*m+2) 1 = 1+5*(E m*O m) ∧ T (2*m+2) 2 = 2+5*E m^2 := by
  obtain ⟨a,b,_,_⟩ := edges h (2*m)
  obtain ⟨u,v⟩ := doubling m
  constructor <;> nlinarith only [cassini m,a,b,u,v]

theorem oddRows (m : ℕ) :
    T (2*m+3) 1 = 4+5*(E m*(E m+2*O m)) ∧
    T (2*m+3) 2 = 3+5*(E m*(E m+O m)) ∧
    T (2*m+3) (2*m+2) = 3*(1+E m*O m)+4*(E m*(E m+O m)) := by
  obtain ⟨a,b,c,_⟩ := edges h (2*m+1)
  obtain ⟨u,v⟩ := doubling m
  simp only [evenStep,oddStep] at a b c
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [cassini m,a,b,c,u,v]

theorem thirdColumn (m : ℕ) :
    T (2*m+3) 3 = 5*(1+E m*O m) ∧
    T (2*m+4) 3 = 3+5*(O m*(E m+O m)) := by
  constructor
  · rw [(depthThree h (2*m)).1,(evenRows h m).1]
    omega
  · rw [(depthThree h (2*m+1)).1,(oddRows h m).1]
    nlinarith only [cassini m]

theorem oddLinks (m : ℕ) :
    T (2*m+3) (2*m+2) = 3 * (E (2*m+2) / 3) ∧
    T (2*m+3) 2 = 3 * ((2*O (2*m+1) - E (2*m+1))/3) ∧
    T (2*m+3) (2*m+2) + T (2*m+3) 2 = 3*O (2*m+1) ∧
    T (2*m+3) (2*m+2)/3 = T (2*m+3) 3/5 + 4*(E m*(E m+O m)/3) := by
  obtain ⟨_,a,b,_⟩ := edges h (2*m+1)
  obtain ⟨_,u,v⟩ := oddRows h m
  obtain ⟨t,ht⟩ := thirdProduct m
  have c := (thirdColumn h m).1
  have d := evenStep (2*m+1)
  change E (2*m+2) = E (2*m+1) + O (2*m+1) at d
  change T (2*m+3) 2 + E (2*m+1) = 2*O (2*m+1) at a
  change T (2*m+3) (2*m+2) = E (2*m+1) + O (2*m+1) at b
  omega

#print axioms cassini
#print axioms doubling
#print axioms thirdProduct
#print axioms evenRows
#print axioms oddRows
#print axioms thirdColumn
#print axioms oddLinks
end AlternateEdges
end
