/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A273263 and A274533. Read the divisors from the right so that
  the last j+1 divisors determine the column at distance j.
-/
module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace TableEdge
open Finset

def row (n : ℕ) (L : List ℕ) : Prop :=
  L.Pairwise (· > ·) ∧ ∀ d, d∈L ↔ d∣n

def entry (g : ℤ → ℤ) (L : List ℕ) : ℕ → ℕ → ℤ
  | 0,j => (L[j]?.getD 0 : ℕ)
  | i+1,j => g (entry g L i (j-1) - entry g L i j)

def col (g : ℤ → ℤ) (L : List ℕ) (j : ℕ) :=
  ∑ i ∈ range (j+1), entry g L i j

def signed := col id
def magnitude := col (fun z => |z|)

lemma leading {n : ℕ} {L : List ℕ} (h : 1<n) (r : row n L) :
    ∃ y l, L=n::y::l ∧ 2*y≤n := by
  have t := (r.2 n).mpr dvd_rfl
  have u := (r.2 1).mpr (one_dvd _)
  obtain ⟨z,l,rfl⟩ := List.exists_cons_of_ne_nil (show L≠[] from fun e => by simp [e] at t)
  have p := (List.pairwise_cons.mp r.1).1
  have e : n=z := by
    rcases List.mem_cons.mp t with v|v
    · exact v
    · have d := Nat.le_of_dvd (by omega : 0<n) ((r.2 z).mp (by simp))
      exact False.elim ((not_lt.mpr d) (p n v))
  subst z
  obtain ⟨y,l,rfl⟩ := List.exists_cons_of_ne_nil (show l≠[] from fun e => by simp [e] at u;omega)
  have f : y<n := p y (by simp)
  obtain ⟨k,e⟩ := (r.2 y).mp (by simp)
  have g : 2≤k := by
    by_contra! hk
    have v := Nat.mul_le_mul_left y (show k≤1 by omega)
    omega
  exact ⟨y,l,rfl,by rw [mul_comm];exact (Nat.mul_le_mul_left y g).trans_eq e.symm⟩

theorem lastTwo {n : ℕ} {L : List ℕ} (h : 1<n) (r : row n L) :
    signed L 0=n ∧ signed L 1=n ∧ magnitude L 0=n ∧ magnitude L 1=n := by
  obtain ⟨y,l,rfl,t⟩ := leading h r
  simp [signed,magnitude,col,sum_range_succ,entry,abs_of_nonneg (show 0≤(n:ℤ)-y by omega)]

theorem third {n y x : ℕ} {l : List ℕ} (h : 1<n) (r : row n (n::y::x::l)) :
    signed (n::y::x::l) 2=(n:ℤ)-y+x ∧ magnitude (n::y::x::l) 2=(n:ℤ)-y+x ∧
      (n:ℤ)-y+x<n := by
  obtain ⟨u,v,e,t⟩ := leading h r
  simp only [List.cons.injEq] at e
  have z := (List.pairwise_cons.mp (List.pairwise_cons.mp r.1).2).1 x (by simp)
  simp [signed,magnitude,col,sum_range_succ,entry,abs_of_nonneg (show 0≤(n:ℤ)-y by omega),
    abs_of_nonneg (show 0≤(y:ℤ)-x by omega),
    abs_of_nonneg (show 0≤(n:ℤ)-y-(y-x) by omega)]
  omega

theorem splitRow {p : ℕ} (hp : p.Prime) (t : 2<p) :
    row (2*p) [2*p,p,2,1] := by
  constructor
  · simp [List.pairwise_cons]; omega
  intro d
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact dvd_rfl
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
    · exact one_dvd _
  · intro h
    by_cases a : p∣d
    · obtain ⟨k,rfl⟩ := a
      rw [mul_comm 2,Nat.mul_dvd_mul_iff_left hp.pos] at h
      have w := (Nat.dvd_prime Nat.prime_two).mp h
      rcases w with rfl|rfl
      · simp
      · exact Or.inl (mul_comm _ _)
    · have z := (hp.coprime_iff_not_dvd.mpr a).symm.dvd_of_dvd_mul_right h
      have := (Nat.dvd_prime Nat.prime_two).mp z
      omega

theorem fourth {p : ℕ} (hp : p.Prime) (t : 7≤p) :
    let L := [2*p,p,2,1]
    row (2*p) L ∧ signed L 3=4 ∧ magnitude L 3=2*(p:ℤ)-6 ∧ signed L 3<magnitude L 3 := by
  refine ⟨splitRow hp (by omega),?_⟩
  simp [signed,magnitude,col,sum_range_succ,entry]
  simp only [abs_eq_max_neg]
  omega

#print axioms lastTwo
#print axioms third
#print axioms fourth

end TableEdge
end
