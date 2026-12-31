/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A309252. R. G. Wilson v (2019), conjecture of Robert Israel (2025).
  Two initial segments modulo three are the entire history needed.
-/
module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace SwitchPoints
variable {a : ℕ → ℕ} {n p q : ℕ}

def Seen (a : ℕ → ℕ) (n x : ℕ) := ∃ i, 1≤i ∧ i≤n ∧ a i=x

def Allowed (a : ℕ → ℕ) (n x : ℕ) :=
  0<x ∧ ¬Seen a n x ∧ ¬Seen a n (a n-x+(x-a n))

structure Rule (a : ℕ → ℕ) : Prop where
  one : a 1=1
  two : a 2=2
  good (n : ℕ) : 2≤n → Allowed a n (a (n+1))
  least (n x : ℕ) : 2≤n → Allowed a n x → a (n+1)≤x

def mark (k : ℕ) := 7*2^k
def Boundary (n : ℕ) := ∃ k, n+3=mark k

lemma doubleMark (k : ℕ) : mark (k+1)=2*mark k := by
  rw [mark,mark,pow_succ];ring

structure State (a : ℕ → ℕ) (n p q : ℕ) : Prop where
  index : 2≤n
  now : a n=p
  pair : p%3+q%3=3
  size : p+q+3=3*n
  clock : ∃ k, q+6=mark k ∧ n+3≤q+6 ∧ q+6<2*(n+3)
  seen (t : ℕ) : Seen a n t ↔ 0<t ∧ ((t≤p ∧ t%3=p%3) ∨ (t≤q ∧ t%3=q%3))

lemma initial (g : Rule a) : State a 2 2 1 := by
  refine ⟨by omega,g.two,by omega,by omega,⟨0,by simp [mark]⟩,?_⟩
  intro t
  constructor
  · rintro ⟨i,h,l,rfl⟩
    rcases show i=1 ∨ i=2 by omega with e|e
    · rw [e,g.one];omega
    · rw [e,g.two];omega
  · intro h
    by_cases e : t=1
    · exact ⟨1,by omega,by omega,by rw [e,g.one]⟩
    · exact ⟨2,by omega,by omega,by rw [g.two];omega⟩

variable (s : State a n p q)
include s

lemma top : p≤2*q+6 := by
  have := s.size
  obtain ⟨_,_,_,_⟩:=s.clock
  omega

lemma allowed (x : ℕ) : Allowed a n x ↔ 0<x ∧
    ¬(0<x ∧ (x≤p ∧ x%3=p%3 ∨ x≤q ∧ x%3=q%3)) ∧
    ¬(0<p-x+(x-p) ∧ ((p-x+(x-p)≤p ∧ (p-x+(x-p))%3=p%3) ∨
      (p-x+(x-p)≤q ∧ (p-x+(x-p))%3=q%3))) := by
  rw [Allowed,s.now,s.seen,s.seen]

lemma forward : Allowed a n (p+3) := by
  rw [allowed s]
  have := s.pair
  omega

lemma turn (h : p=2*q+6) : Allowed a n (q+3) := by
  rw [allowed s]
  have := s.pair
  omega

/-- Any shorter move must change residue class. Its length and endpoint
are two unused numbers in the opposite class, each at least q+3. -/
lemma short {x : ℕ} (l : x<p+3) (h : Allowed a n x) :
    p=2*q+6 ∧ x=q+3 := by
  have := s.pair
  have := top s
  rw [allowed s] at h
  have u : x<p := by omega
  rw [Nat.sub_eq_zero_of_le u.le,add_zero] at h
  have eq:=Nat.add_mod (p-x) x 3
  rw [Nat.sub_add_cancel u.le] at eq
  have nz : x%3≠0 := by
    intro e
    rw [e,add_zero,Nat.mod_mod] at eq
    omega
  have v : x%3=q%3 := by omega
  have w : (p-x)%3=q%3 := by omega
  omega

theorem next (g : Rule a) :
    a (n+1)=if p=2*q+6 then q+3 else p+3 := by
  have i := s.index
  have h := g.good n i
  split
  · rename_i t
    have := g.least _ _ i (turn s t)
    exact (short s (by omega) h).2
  · have := g.least _ _ i (forward s)
    by_contra! v
    have := short s (by omega) h
    omega

omit s in
lemma addSeen (t : ℕ) : Seen a (n+1) t ↔ Seen a n t ∨ a (n+1)=t := by
  constructor
  · rintro ⟨i,hi,l,e⟩
    by_cases u : i≤n
    · exact Or.inl ⟨i,hi,u,e⟩
    · right; rwa [show n+1=i by omega]
  · rintro (⟨i,hi,l,e⟩|e)
    · exact ⟨i,hi,by omega,e⟩
    · exact ⟨n+1,by omega,by omega,e⟩

lemma advance (g : Rule a) : ∃ q', State a (n+1) (a (n+1)) q' := by
  have i:=s.index
  have v:=s.pair
  have b:=s.size
  obtain ⟨k,e,l,r⟩:=s.clock
  have t := next s g
  split at t
  · refine ⟨p,by omega,rfl,by omega,by omega,⟨k+1,by rw [doubleMark];omega,by omega,by omega⟩,?_⟩
    intro y
    rw [addSeen,s.seen,t]
    omega
  · refine ⟨q,by omega,rfl,by omega,by omega,⟨k,e,by omega,by omega⟩,?_⟩
    intro y
    rw [addSeen,s.seen,t]
    omega

omit s
theorem invariant (g : Rule a) (hn : 2≤n) : ∃ q, State a n (a n) q := by
  induction n,hn using Nat.le_induction with
  | base => rw [g.two];exact ⟨1,initial g⟩
  | succ n _ ih => obtain ⟨q,s⟩:=ih;exact advance s g

lemma sep {i j : ℕ} (h : i<j) : 2*mark i≤mark j := by
  rw [←doubleMark,mark,mark]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)

include s
theorem exactTurn : Boundary n ↔ p=2*q+6 := by
  obtain ⟨k,e,l,r⟩:=s.clock
  have:=s.size
  constructor
  · rintro ⟨j,t⟩
    rcases lt_trichotomy k j with u|u|u
    · have := sep u;omega
    · rw [u] at e;omega
    · have := sep u;omega
  · exact fun _ => ⟨k,by omega⟩

theorem small : p<n ↔ ∃ j, n+2=mark j := by
  obtain ⟨k,e,l,r⟩:=s.clock
  have:=s.size
  have:=s.index
  constructor
  · intro t
    obtain _|k:=k
    · rw [show mark 0=7 by simp [mark]] at e;omega
    rw [doubleMark] at e
    exact ⟨k,by omega⟩
  · rintro ⟨j,t⟩
    rcases lt_trichotomy (j+1) k with u|u|u
    · have f:=sep u;rw [doubleMark] at f;omega
    · rw [←u,doubleMark] at e;omega
    · have f:=sep u;rw [doubleMark] at f;omega

omit s
theorem Israel (g : Rule a) (hn : 1≤n) :
    a (n+1)≠a n+3 ↔ n=1 ∨ Boundary n := by
  by_cases h : n=1
  · subst n;rw [show 1+1=2 by omega,g.two,g.one];omega
  obtain ⟨q,s⟩:=invariant g (by omega : 2≤n)
  rw [exactTurn s,next s g]
  split <;> omega

theorem estimates (g : Rule a) (hn : 1≤n) :
    a n%3≠0 ∧ (2*n≤a n ↔ Boundary n) ∧ (a n<n ↔ ∃ j, n+2=mark j) := by
  by_cases h : n=1
  · subst n;rw [g.one]
    have h7 (j : ℕ) : 7≤mark j := by
      have : 0<2^j := by positivity
      rw [mark];omega
    refine ⟨by omega,⟨by omega,?_⟩,⟨by omega,?_⟩⟩ <;>
      rintro ⟨j,t⟩ <;> have := h7 j <;> omega
  obtain ⟨q,s⟩:=invariant g (by omega : 2≤n)
  have:=s.pair
  have:=s.size
  have:=top s
  rw [exactTurn s]
  exact ⟨by omega,by omega,small s⟩

#print axioms invariant
#print axioms Israel
#print axioms estimates
theorem closedForm (g : Rule a) (hn : 2≤n) (k : ℕ)
    (l : n+3≤mark k) (r : mark k<2*(n+3)) : a n+mark k=3*n+3 := by
  obtain ⟨q,s⟩:=invariant g hn
  obtain ⟨j,e,_,_⟩:=s.clock
  have:=s.size
  rcases lt_trichotomy j k with u|u|u
  · have := sep u;omega
  · rw [u] at e;omega
  · have := sep u;omega

theorem coverage (g : Rule a) (x : ℕ) : Seen a (x+3) x ↔ x%3≠0 := by
  obtain ⟨q,s⟩:=invariant g (show 2≤x+3 by omega)
  obtain ⟨_,_,_,_⟩:=s.clock
  have:=s.size
  have:=s.pair
  rw [s.seen]
  omega

#print axioms closedForm
#print axioms coverage

end SwitchPoints
end
