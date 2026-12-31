/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The odd-side question of OEIS A298907 under the weaker assumption
  of rational area. Input: Brahmagupta's area identity, cleared of 16.
  A sum of squares detects the parity of the perimeter.
-/
module
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace CyclicArea
variable {a b c d : ℤ} {A : ℚ}

def disc (a b c d : ℤ) :=
  let p := a+b+c+d
  (p-2*a)*(p-2*b)*(p-2*c)*(p-2*d)

lemma square (z : ℤ) : z^2%4=z%2 := by
  have e : z%2=0 ∨ z%2=1 := by omega
  have h : z^2=4*(z/2*(z/2)+z/2*(z%2))+(z%2)^2 := by
    have v : z=2*(z/2)+z%2 := by omega
    linear_combination (z+2*(z/2)+z%2)*v
  rcases e with u|u <;> rw [u] at h <;> norm_num at h <;> omega

lemma lift {z : ℤ} {q : ℚ} (e : (z:ℚ)=q^2) : ∃ k : ℤ, q=k := by
  have h : IsSquare (z:ℚ) := ⟨q,by rw [e,sq]⟩
  obtain ⟨u,rfl⟩ := Rat.isSquare_intCast_iff.mp h
  rw [Int.cast_mul,←sq] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e.symm with a|a
  · exact ⟨u,a⟩
  · exact ⟨-u,by rw [Int.cast_neg,a]⟩

lemma key (a b c d : ℤ) : 4 ∣ disc a b c d + ((a+b+c+d)^2)^2 := by
  let p:=a+b+c+d
  refine ⟨p^2*(a*b+c*d+(a+b)*(c+d))-2*p*(a*b*(c+d)+(a+b)*c*d)+4*a*b*c*d,?_⟩
  unfold disc p
  ring

theorem perimeter (h : (disc a b c d:ℚ)=(4*A)^2) : (a+b+c+d)%2=0 := by
  obtain ⟨u,e⟩ := lift h
  rw [e] at h
  have y : disc a b c d = u^2 := by exact_mod_cast h
  have t := key a b c d
  rw [y] at t
  have r := square u
  have s := square ((a+b+c+d)^2)
  have v := square (a+b+c+d)
  omega

theorem integral (h : (disc a b c d:ℚ)=(4*A)^2) : ∃ k : ℤ, A=k := by
  obtain ⟨s,es⟩ := Int.dvd_of_emod_eq_zero (perimeter h)
  have e : disc a b c d = 16*((s-a)*(s-b)*(s-c)*(s-d)) := by
    unfold disc
    dsimp
    rw [es]
    ring
  rw [e,Int.cast_mul,Int.cast_ofNat] at h
  apply lift (z:=(s-a)*(s-b)*(s-c)*(s-d))
  linear_combination h / 16

def oddCount (a b c d : ℤ) := a%2+b%2+c%2+d%2

theorem wojnar (h : (disc a b c d:ℚ)=(4*A)^2) :
    oddCount a b c d=0 ∨ oddCount a b c d=2 ∨ oddCount a b c d=4 := by
  have := perimeter h
  unfold oddCount
  omega

#print axioms key
#print axioms perimeter
#print axioms integral
#print axioms wojnar
end CyclicArea
end
