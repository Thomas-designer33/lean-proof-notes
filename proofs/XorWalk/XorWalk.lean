/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The greedy XOR walk. Rémy Sigrist, A340447 and A340446.
  The second half of every dyadic prefix is a translate of the first.
  We use only minimality and cancellation, with no sampled orbit.
-/
module
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.NumberTheory.Bertrand
public import Init.Data.Nat.Bitwise.Lemmas
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section
noncomputable section
open Function
namespace XorWalk

lemma cancelL (x y : ℕ) : x ^^^ (x ^^^ y)=y := by
  rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

lemma cancelR (x y : ℕ) : (x ^^^ y) ^^^ y=x := by
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

lemma commL (x y z : ℕ) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [←Nat.xor_assoc,Nat.xor_comm x y,Nat.xor_assoc]

def Seen (a : ℕ → ℕ) (m x : ℕ) := ∃ i < m, a i = x
def step (a : ℕ → ℕ) (i : ℕ) := a i ^^^ a (i+1)
def Closed (a : ℕ → ℕ) (m : ℕ) := ∀ ⦃x y⦄, Seen a m x → Seen a m y → Seen a m (x ^^^ y)

structure Greedy (S : ℕ → Prop) (a : ℕ → ℕ) : Prop where
  start : a 0=0
  inj : Injective a
  legal (n : ℕ) : S (step a n)
  first (n d : ℕ) : S d → ¬ Seen a (n+1) (a n ^^^ d) → step a n ≤ d

variable {S : ℕ → Prop} {a : ℕ → ℕ} {m n x y : ℕ}

lemma Seen.up (h : Seen a m x) (le : m≤n) : Seen a n x := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,by omega,e⟩

lemma advance (a : ℕ → ℕ) (i : ℕ) : a i ^^^ step a i = a (i+1) :=
  cancelL ..

lemma fresh (g : Greedy S a) (n : ℕ) : ¬Seen a n (a n) := by
  rintro ⟨i,h,e⟩
  exact h.ne (g.inj e)

lemma separate (g : Greedy S a) (c : Closed a m) (h : Seen a m x) :
    ¬Seen a m (a m ^^^ x) := by
  intro t
  have u := c t h
  rw [cancelR] at u
  exact fresh g _ u

lemma cancel (x y z : ℕ) (h : x ^^^ y = x ^^^ z) : y=z := by
  simpa only [cancelL] using congrArg (x ^^^ ·) h

theorem translate (g : Greedy S a) (c : Closed a m) (i : ℕ) (hi : i<m) :
    a (m+i)=a m ^^^ a i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [g.start]
    | succ i =>
      have old (j : ℕ) (h : j ≤ i) := ih j (by omega) (by omega)
      have l : step a (m+i) ≤ step a i := by
        apply g.first _ _ (g.legal _)
        rw [old i le_rfl,Nat.xor_assoc,advance]
        rintro ⟨j,hj,e⟩
        by_cases u : j<m
        · exact separate g c ⟨i+1,hi,rfl⟩ ⟨j,u,e⟩
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
        rw [old k (by omega)] at e
        have := g.inj (cancel _ _ _ e)
        omega
      have r : step a i ≤ step a (m+i) := by
        apply g.first _ _ (g.legal _)
        rintro ⟨j,hj,e⟩
        apply fresh g (m+i+1)
        refine ⟨m+j,by omega,?_⟩
        rw [old j (by omega),e,← Nat.xor_assoc,← old i le_rfl,advance]
      rw [← Nat.add_assoc,← advance a (m+i),le_antisymm l r,old i le_rfl,
        Nat.xor_assoc,advance]

lemma halves (g : Greedy S a) (c : Closed a m) :
    Seen a (m+m) x ↔ Seen a m x ∨ ∃ y, Seen a m y ∧ x=a m ^^^ y := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases u : i<m
    · exact Or.inl ⟨i,u,rfl⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
    exact Or.inr ⟨a j,⟨j,by omega,rfl⟩,translate g c j (by omega)⟩
  · rintro (h|⟨_,⟨i,hi,rfl⟩,rfl⟩)
    · exact h.up (by omega)
    · exact ⟨m+i,by omega,translate g c i hi⟩

theorem block (g : Greedy S a) (k : ℕ) : Closed a (2^k) := by
  induction k with
  | zero =>
    intro x y hx hy
    simp [Seen,g.start] at hx hy
    simp [Seen,g.start,←hx,←hy]
  | succ k ih =>
    rw [pow_succ,mul_two]
    intro x y hx hy
    rw [halves g ih] at hx hy ⊢
    rcases hx with h|⟨u,h,rfl⟩ <;> rcases hy with t|⟨v,t,rfl⟩
    · exact Or.inl (ih h t)
    · exact Or.inr ⟨_,ih h t,commL ..⟩
    · exact Or.inr ⟨_,ih h t,Nat.xor_assoc ..⟩
    · rw [Nat.xor_assoc,commL u,cancelL]
      exact Or.inl (ih h t)

def exitStep (a : ℕ → ℕ) (k : ℕ) := step a (2^k-1)

lemma exitMin (g : Greedy S a) (k d : ℕ) (hd : S d) (h : ¬Seen a (2^k) d) :
    exitStep a k ≤ d := by
  have t : 0<(2:ℕ)^k := Nat.two_pow_pos _
  apply g.first _ _ hd
  rw [Nat.sub_add_cancel t]
  intro u
  have b := block g k ⟨2^k-1,by omega,rfl⟩ u
  rw [cancelL] at b
  exact h b

lemma inner (g : Greedy S a) (k : ℕ) : Seen a (2^(k+1)) (exitStep a k) := by
  have t : 0<(2:ℕ)^k := Nat.two_pow_pos _
  apply block g (k+1) (x:=a (2^k-1)) (y:=a (2^k-1+1))
  · exact ⟨_,by rw [pow_succ];omega,rfl⟩
  · exact ⟨_,by rw [pow_succ];omega,rfl⟩

lemma outer (g : Greedy S a) (k : ℕ) : ¬ Seen a (2^k) (exitStep a k) := by
  intro h
  have t : 0<(2:ℕ)^k := Nat.two_pow_pos _
  have b := block g k ⟨2^k-1,by omega,rfl⟩ h
  rw [exitStep,advance,Nat.sub_add_cancel t] at b
  exact fresh g _ b

lemma increasing (g : Greedy S a) : StrictMono (exitStep a) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have u := outer g (k+1)
  have v := exitMin g k (exitStep a (k+1)) (g.legal _) fun h =>
    u (h.up (Nat.pow_le_pow_right (by omega) (by omega)))
  exact lt_of_le_of_ne v fun e => u (e ▸ inner g k)

theorem contains (g : Greedy S a) (hd : S x) : ∃ i, a i=x := by
  have h : Seen a (2^(x+1)) x := by
    by_contra h
    have u := exitMin g (x+1) x hd h
    have v : x+1 ≤ exitStep a (x+1) := (increasing g).id_le (x+1)
    omega
  exact ⟨h.choose,h.choose_spec.2⟩

theorem closedRange (g : Greedy S a) (hx : ∃ i, a i=x) (hy : ∃ i, a i=y) :
    ∃ i, a i=x ^^^ y := by
  obtain ⟨i,rfl⟩:=hx
  obtain ⟨j,rfl⟩:=hy
  have h : i+j<2^(i+j) := Nat.lt_two_pow_self
  have v := block g (i+j) ⟨i,by omega,rfl⟩ ⟨j,by omega,rfl⟩
  exact ⟨v.choose,v.choose_spec.2⟩

def Hit (a : ℕ → ℕ) (x : ℕ) := ∃ i, a i=x

lemma halve {x k : ℕ} (lo : 2^k ≤ x) (hi : x < 2^k*2) :
    x/2^k=1 := by
  have t : 0<(2:ℕ)^k := Nat.two_pow_pos _
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul t).mpr (by rwa [mul_comm])))
    ((Nat.le_div_iff_mul_le t).mpr (by simpa))

theorem bands (g : Greedy S a)
    (b : ∀ k : ℕ, ∃ x, Hit a x ∧ 2^k ≤ x ∧ x < 2^k*2) : Bijective a := by
  refine ⟨g.inj,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · exact ⟨0,g.start.trans z.symm⟩
    obtain ⟨y,hy,yl,yu⟩ := b n.log2
    have l := Nat.log2_self_le z
    have r : n < 2^n.log2*2 := by rw [←pow_succ];exact Nat.lt_log2_self
    have s : n ^^^ y < 2^n.log2 := by
      have h : (n ^^^ y) / 2^n.log2=0 := by
        rw [Nat.xor_div_two_pow,
          halve l r,halve yl yu,Nat.xor_self]
      exact (Nat.div_eq_zero_iff.mp h).resolve_left (Nat.two_pow_pos _).ne'
    have h := closedRange g (ih _ (lt_of_lt_of_le s l)) hy
    rwa [cancelR] at h

def fib (x : ℕ) := ∃ j, x=Nat.fib j

theorem fibonacci (g : Greedy fib a) : Bijective a := by
  apply bands g
  intro k
  have ex : ∃ j, 2^k ≤ Nat.fib (j+1) := by
    refine ⟨2^k+4,le_trans (Nat.le_add_right _ 5) (Nat.le_fib_self (Nat.le_add_left 5 (2^k)))⟩
  have lo := Nat.find_spec ex
  refine ⟨Nat.fib (Nat.find ex+1),contains g ⟨_,rfl⟩,lo,?_⟩
  have t : 0<(2:ℕ)^k := Nat.two_pow_pos _
  cases e : Nat.find ex with
  | zero => simp;omega
  | succ j =>
    have h := Nat.find_min ex (m:=j) (by omega)
    rw [Nat.fib_add_two]
    have u : Nat.fib j≤Nat.fib (j+1) := Nat.fib_le_fib_succ
    omega

theorem primes (g : Greedy Nat.Prime a) : Bijective a := by
  apply bands g
  intro k
  by_cases z : k=0
  · have u : Hit a 1 := closedRange g (contains g Nat.prime_two) (contains g Nat.prime_three)
    exact ⟨1,u,by simp [z],by simp [z]⟩
  have v : 2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (n:=2) (by omega) (by omega : 1 ≤ k)
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^k-1) (by omega)
  exact ⟨p,contains g hp,by omega,by omega⟩

def cube (x : ℕ) := ∃ r : ℕ, 0<r ∧ x=r^3
def Ladder (a : ℕ → ℕ) (x : ℕ) := ∀ j : ℕ, Hit a (x*2^(3*j))

lemma Ladder.up (h : Ladder a x) : Ladder a (x*8) := by
  intro j
  rw [Nat.mul_assoc,show (8:ℕ)=2^3 by rfl,←pow_add,show 3+3*j=3*(j+1) by omega]
  exact h (j+1)

lemma mix (g : Greedy cube a) (l : Ladder a x) (r : Ladder a y) :
    Ladder a (x ^^^ y) := by
  intro j
  rw [←Nat.shiftLeft_eq,Nat.shiftLeft_xor_distrib,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  exact closedRange g (l j) (r j)

lemma cubes (g : Greedy cube a) (r : ℕ) (hr : 0<r) : Ladder a (r^3) := by
  intro j
  apply contains g
  refine ⟨r*2^j,by positivity,?_⟩
  rw [mul_pow,←pow_mul,Nat.mul_comm j 3]

/-- XOR identities for a basis modulo shifting left by three bits. -/
theorem cubeBasis (g : Greedy cube a) : Ladder a 1 ∧ Ladder a 2 ∧ Ladder a 4 := by
  have o : Ladder a 1 := cubes g 1 (by omega)
  have u : Ladder a 18 := mix g (mix g (cubes g 3 (by omega)) o.up) o
  have v : Ladder a 52 := mix g (mix g (mix g (cubes g 5 (by omega)) o) o.up) o.up.up
  have w : Ladder a 2196 := mix g (cubes g 13 (by omega)) o
  have d : Ladder a 2178 := mix g (mix g (mix g (mix g (mix g (cubes g 19 (by omega))
    o.up.up.up.up) o.up.up.up) o.up.up) o.up) o
  have h : Ladder a 1024 := mix g (mix g (mix g w v) v.up) v.up.up
  exact ⟨o,mix g (mix g (mix g h u.up.up) u.up) u,mix g (mix g w d) u⟩

theorem cubic (g : Greedy cube a) : Bijective a := by
  obtain ⟨o,t,f⟩ := cubeBasis g
  have u (k : ℕ) : Ladder a (2^k) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      obtain _|_|_|k := k
      · exact o
      · exact t
      · exact f
      · rw [pow_add (2:ℕ) k 3]
        exact (ih k (by omega)).up
  apply bands g
  intro k
  have h : Hit a (2^k) := by simpa using u k 0
  exact ⟨_,h,le_rfl,by have t' : 0<(2:ℕ)^k := Nat.two_pow_pos _;omega⟩

#print axioms translate
#print axioms block
#print axioms contains
#print axioms closedRange
#print axioms bands
#print axioms fibonacci
#print axioms primes
#print axioms cubeBasis
#print axioms cubic

end XorWalk
end
