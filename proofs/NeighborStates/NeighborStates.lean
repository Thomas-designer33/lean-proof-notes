/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Positive adjacent coefficients. Exact minimum number of states.
  Hoang Xuan Thanh, Volume II, Chapter 3, Single forms (d),
  and the size question in Chapter 12, item 3.
-/
module
public import MixedScales
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace Neighbors
open Mixed

variable {s k : ℕ} {P : ℕ → Prop}

/-- A left-to-right digit machine including the empty word and leading zeros. -/
def Realizes (s : ℕ) (P : ℕ → Prop) (k : ℕ) : Prop :=
  ∃ (q : Fin k) (δ : Fin k → Fin s → Fin k) (out : Fin k → Bool),
    (∀ d : Fin s, d.val=0 → δ q d=q) ∧
    ∀ w : List (Fin s), out (w.foldl δ q)=true ↔ P (value w)

theorem append_digit (w : List (Fin s)) (d : Fin s) :
    value (w++[d])=s*value w+d.val := by
  simp [value,List.foldl_append]

theorem spell (hs : 1<s) (n : ℕ) : ∃ w : List (Fin s), value w=n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · exact ⟨[],z.symm⟩
    obtain ⟨w,hw⟩ := ih (n/s) (Nat.div_lt_self (by omega) hs)
    refine ⟨w++[⟨n%s,Nat.mod_lt n (by omega)⟩],?_⟩
    rw [append_digit,hw,Nat.add_comm]
    exact Nat.mod_add_div n s

/-- One more digit, or the empty continuation, can already distinguish
    any two labels. This is enough for both bounds on the minimum. -/
theorem exact_size (hs : 1<s) (label : ℕ → Fin k) (onto : Function.Surjective label)
    (output : ∀ {n m}, label n=label m → (P n ↔ P m))
    (stable : ∀ {n m}, label n=label m → ∀ d : Fin s,
      label (s*n+d.val)=label (s*m+d.val))
    (apart : ∀ {n m}, (P n ↔ P m) →
      (∀ d : Fin s, P (s*n+d.val) ↔ P (s*m+d.val)) → label n=label m) :
    IsLeast {j | Realizes s P j} k := by
  classical
  obtain ⟨rep,hr⟩ := onto.hasRightInverse
  constructor
  · let δ := fun (i : Fin k) (d : Fin s) => label (s*rep i+d.val)
    have step (n : ℕ) (d : Fin s) : δ (label n) d=label (s*n+d.val) :=
      stable (hr (label n)) d
    refine ⟨label 0,δ,fun i => decide (P (rep i)),?_,?_⟩
    · intro d hd
      rw [step,hd,Nat.mul_zero]
    · intro w
      have read (ds : List (Fin s)) (n : ℕ) :
          ds.foldl δ (label n)=label (ds.foldl (fun x d => s*x+d.val) n) := by
        induction ds generalizing n with
        | nil => rfl
        | cons d ds ih =>
          rw [List.foldl_cons,List.foldl_cons,step,ih]
      simp only [read,decide_eq_true_eq]
      exact output (hr (label (value w)))
  · rintro j ⟨q,δ,out,_,ok⟩
    choose word hw using spell hs
    let w := fun i => word (rep i)
    have hit (i : Fin k) : label (value (w i))=i := by
      rw [show value (w i)=rep i from hw _]
      exact hr i
    have inj : Function.Injective (fun i => (w i).foldl δ q) := by
      intro i l eql
      change (w i).foldl δ q=(w l).foldl δ q at eql
      have eq : label (value (w i))=label (value (w l)) := by
        apply apart
        · rw [← ok,← ok,eql]
        · intro d
          rw [← append_digit,← append_digit,← ok,← ok,
              List.foldl_append,List.foldl_append,eql]
      exact (hit i).symm.trans (eq.trans (hit l))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

def rule (p q : ℕ) : Form := ⟨p,q,1⟩

structure Law (a : Stream) (p q : ℕ) : Prop where
  left : 0<p
  right : 0<q
  run : Run {rule p q} a

variable {p q n m u v i j t : ℕ} {a : Stream}

theorem Law.witness (h : Law a p q) (hn : 0<n) (bad : ¬In a n) :
    ∃ i, p*a i+q*a (i+1)=n := by
  obtain ⟨f,mem,hit⟩ := h.run.witness hn bad
  rw [Finset.mem_singleton.mp mem] at hit
  exact hit

theorem Law.miss (h : Law a p q) (i : ℕ) : ¬In a (p*a i+q*a (i+1)) :=
  h.run.reject (f:=rule p q) (Finset.mem_singleton_self _) ⟨h.left,h.right,Nat.one_pos⟩ ⟨i,rfl⟩

theorem Law.separate (h : Law a p q) (lt : i<j) :
    p*a i+q*a (i+1)+2≤p*a j+q*a (j+1) := by
  have := Nat.mul_lt_mul_of_pos_left (h.run.inc lt) h.left
  have := Nat.mul_lt_mul_of_pos_left (h.run.inc (show i+1<j+1 by omega)) h.right
  omega

theorem Law.after (h : Law a p q) (bad : ¬In a n) : In a (n+1) := by
  by_cases z : n=0
  · exact ⟨0,by rw [z,h.run.start]⟩
  by_contra no
  obtain ⟨i,hi⟩ := h.witness (by omega) bad
  obtain ⟨j,hj⟩ := h.witness (by omega) no
  rcases lt_trichotomy i j with lt|rfl|lt
  · have := h.separate lt
    omega
  · omega
  · have := h.separate lt
    omega

theorem Law.before (h : Law a p q) (hn : 0<n) (bad : ¬In a n) : In a (n-1) := by
  by_contra no
  exact bad (by simpa [Nat.sub_add_cancel hn] using h.after no)

theorem Law.skip (h : Law a p q) (bad : ¬In a (a i+1)) : a (i+1)=a i+2 := by
  obtain ⟨j,hj⟩ := h.after bad
  have lt : i<j := h.run.inc.lt_iff_lt.mp (by omega)
  have upper : a (i+1)≤a j := h.run.inc.monotone lt
  have lower : a i<a (i+1) := h.run.inc (Nat.lt_succ_self i)
  have ne : a (i+1)≠a i+1 := fun e => bad ⟨_,e⟩
  omega

theorem Law.block (h : Law a p q) (hn : 0<n) :
    ¬In a n ↔ ∃ x, In a x ∧
      ((In a (x+1) ∧ (p+q)*x+q=n) ∨ (¬In a (x+1) ∧ (p+q)*x+2*q=n)) := by
  constructor
  · intro bad
    obtain ⟨i,hi⟩ := h.witness hn bad
    refine ⟨a i,⟨i,rfl⟩,?_⟩
    by_cases next : In a (a i+1)
    · obtain ⟨j,hj,hj'⟩ := h.run.next (u:=a i) ⟨i,rfl⟩ next
      rw [h.run.inc.injective hj] at hj'
      rw [hj'] at hi
      exact Or.inl ⟨next,by rw [← hi]; ring⟩
    · rw [h.skip next] at hi
      exact Or.inr ⟨next,by rw [← hi]; ring⟩
  · rintro ⟨x,mem,⟨next,rfl⟩|⟨bad,rfl⟩⟩
    · obtain ⟨i,hi,hi'⟩ := h.run.next mem next
      have := h.miss i
      rwa [hi,hi',show p*x+q*(x+1)=(p+q)*x+q by ring] at this
    · obtain ⟨i,rfl⟩ := mem
      have := h.miss i
      rwa [h.skip bad,show p*a i+q*(a i+2)=(p+q)*a i+2*q by ring] at this

/-- An offset in (0,2s) can reach only its own block or the next one. -/
theorem offset (hu : 0<u) (hb : u<2*s) (ht : t≤s)
    (eq : s*m+u=s*n+t) : (m=n ∧ u=t) ∨ (m+1=n ∧ u=s+t) := by
  have l : m≤n := by
    by_contra! gt
    have v := Nat.mul_le_mul_left s (show n+1≤m from gt)
    rw [Nat.mul_add,Nat.mul_one] at v
    omega
  have r : n≤m+1 := by
    by_contra! gt
    have v := Nat.mul_le_mul_left s (show m+2≤n from gt)
    rw [Nat.mul_add,Nat.mul_comm s 2] at v
    omega
  by_cases same : m=n
  · subst n
    exact Or.inl ⟨rfl,by omega⟩
  · have e : n=m+1 := by omega
    rw [e,Nat.mul_add,Nat.mul_one] at eq
    exact Or.inr ⟨e.symm,by omega⟩

/-- The origin has its own label only off the diagonal. -/
def origin (p q n : ℕ) := n=0 ∧ p≠q

theorem Law.digit (h : Law a p q) (n : ℕ) (ht : t≤p+q) :
    ¬In a ((p+q)*n+t) ↔
      (t=0 ∧ origin p q n) ∨ (t=q ∧ In a n ∧ In a (n+1)) ∨
      (t=2*q ∧ In a n ∧ ¬In a (n+1)) ∨
      (p+q+t=2*q ∧ ¬In a n ∧ ¬origin p q n) := by
  have hp := h.left
  have hq := h.right
  by_cases z : (p+q)*n+t=0
  · have zn : n=0 := by
      by_contra nz
      have := Nat.mul_pos (show 0<p+q by omega) (show 0<n by omega)
      omega
    subst n
    refine iff_of_true (by rw [z]; exact h.run.no_zero) ?_
    have zt : t=0 := by simpa using z
    by_cases e : p=q
    · exact Or.inr (.inr (.inr ⟨by omega,h.run.no_zero,fun g => g.2 e⟩))
    · exact Or.inl ⟨zt,rfl,e⟩
  rw [h.block (by omega)]
  constructor
  · rintro ⟨x,mem,⟨next,eq⟩|⟨bad,eq⟩⟩
    · rcases offset hq (by omega) ht eq with ⟨rfl,rfl⟩ | ⟨_,e⟩
      · exact Or.inr (.inl ⟨rfl,mem,next⟩)
      · omega
    · rcases offset (by omega) (by omega) ht eq with ⟨rfl,rfl⟩ | ⟨rfl,e⟩
      · exact Or.inr (.inr (.inl ⟨rfl,mem,bad⟩))
      · exact Or.inr (.inr (.inr ⟨e.symm,bad,fun a => Nat.succ_ne_zero _ a.1⟩))
  · rintro (⟨rfl,rfl,_⟩|⟨rfl,mem,next⟩|⟨rfl,mem,bad⟩|⟨e,bad,nz⟩)
    · simp at z
    · exact ⟨n,mem,.inl ⟨next,rfl⟩⟩
    · exact ⟨n,mem,.inr ⟨bad,rfl⟩⟩
    · have pos : 0<n := by
        by_contra! nn
        simp only [origin] at nz
        rw [show n=0 by omega,Nat.mul_zero,Nat.zero_add] at z
        omega
      exact ⟨n-1,h.before pos bad,.inr ⟨by rwa [Nat.sub_add_cancel pos],by
        rw [← e,← Nat.add_assoc,← Nat.mul_succ,show (n-1).succ=n by omega]⟩⟩

/-- The three ordinary labels encode 11, 10, 01. Label 3 records a
    separate initial state precisely when the coefficients differ. -/
def count (p q : ℕ) := if p=q then 3 else 4

open Classical in
noncomputable def code (a : Stream) (p q n : ℕ) : Fin (count p q) :=
  ⟨if In a n then (if In a (n+1) then 0 else 1) else
      (if origin p q n then 3 else 2),by
    unfold count origin
    split_ifs <;> omega⟩

theorem Law.same (h : Law a p q) :
    code a p q n=code a p q m ↔
    (In a n ↔ In a m) ∧ (In a (n+1) ↔ In a (m+1)) ∧
    (origin p q n ↔ origin p q m) := by
  have nz (x : ℕ) (mem : In a x) : ¬origin p q x :=
    fun e => h.run.no_zero (e.1 ▸ mem)
  rw [Fin.ext_iff]
  simp only [code]
  constructor
  · intro eq
    by_cases a₁ : In a n
    · by_cases a₂ : In a m
      · simp only [ite_eq_left a₁,ite_eq_left a₂] at eq
        refine ⟨iff_of_true a₁ a₂,?_,iff_of_false (nz _ a₁) (nz _ a₂)⟩
        split_ifs at eq <;> simp_all
      · simp only [ite_eq_left a₁,ite_eq_right a₂] at eq
        split_ifs at eq <;> omega
    · by_cases a₂ : In a m
      · simp only [ite_eq_right a₁,ite_eq_left a₂] at eq
        split_ifs at eq <;> omega
      · simp only [ite_eq_right a₁,ite_eq_right a₂] at eq
        refine ⟨iff_of_false a₁ a₂,iff_of_true (h.after a₁) (h.after a₂),?_⟩
        split_ifs at eq <;> simp_all
  · rintro ⟨e,f,g⟩
    by_cases mem : In a n
    · simp only [ite_eq_left mem,ite_eq_left (e.mp mem)]
      by_cases z : In a (n+1)
      · rw [ite_eq_left z,ite_eq_left (f.mp z)]
      · rw [ite_eq_right z,ite_eq_right (f.not.mp z)]
    · simp only [ite_eq_right mem,ite_eq_right (e.not.mp mem)]
      by_cases z : origin p q n
      · rw [ite_eq_left z,ite_eq_left (g.mp z)]
      · rw [ite_eq_right z,ite_eq_right (g.not.mp z)]


theorem Law.stable (h : Law a p q) (e : code a p q n=code a p q m) (d : Fin (p+q)) :
    code a p q ((p+q)*n+d.val)=code a p q ((p+q)*m+d.val) := by
  obtain ⟨curr,next,zero⟩ := h.same.mp e
  have keep (t : ℕ) (ht : t≤p+q) :
      In a ((p+q)*n+t) ↔ In a ((p+q)*m+t) := by
    rw [← not_iff_not,h.digit _ ht,h.digit _ ht,curr,next,zero]
  have root (x : ℕ) : origin p q ((p+q)*x+d.val) ↔ origin p q x ∧ d.val=0 := by
    have hp := h.left
    simp only [origin,Nat.add_eq_zero_iff,Nat.mul_eq_zero]
    omega
  exact h.same.mpr ⟨keep _ d.isLt.le,by rw [Nat.add_assoc,Nat.add_assoc]; exact keep _ d.isLt,
    by rw [root,root,zero]⟩

theorem Law.apart (h : Law a p q) (curr : In a n ↔ In a m)
    (same : ∀ d : Fin (p+q), In a ((p+q)*n+d.val) ↔ In a ((p+q)*m+d.val)) :
    code a p q n=code a p q m := by
  have hp := h.left
  have hq := h.right
  have read (d : ℕ) (hd : d<p+q) :
      ¬In a ((p+q)*n+d) ↔ ¬In a ((p+q)*m+d) := (same ⟨d,hd⟩).not
  refine h.same.mpr ⟨curr,?_,?_⟩
  · by_cases mem : In a n
    · have rel := read q (by omega)
      rw [h.digit _ (by omega),h.digit _ (by omega)] at rel
      simpa only [show q≠0 by omega,show q≠2*q by omega,show p+q+q≠2*q by omega,
        mem,curr.mp mem,false_and,false_or,true_and,or_false] using rel
    · exact iff_of_true (h.after mem) (h.after (curr.not.mp mem))
  · rcases lt_trichotomy p q with lt|rfl|lt
    · by_cases mem : In a n
      · have free (x : ℕ) (hx : In a x) : ¬origin p q x :=
          fun g => h.run.no_zero (g.1 ▸ hx)
        exact iff_of_false (free _ mem) (free _ (curr.mp mem))
      have rel := read (q-p) (by omega)
      rw [h.digit _ (by omega),h.digit _ (by omega)] at rel
      simpa only [show q-p≠0 by omega,show q-p≠q by omega,show q-p≠2*q by omega,
        show p+q+(q-p)=2*q by omega,mem,curr.not.mp mem,false_and,false_or,
        not_false_eq_true,true_and,not_iff_not] using rel
    · simp [origin]
    · have rel := read 0 (by omega)
      rw [h.digit _ (by omega),h.digit _ (by omega)] at rel
      simpa only [show 0≠q by omega,show 0≠2*q by omega,show p+q+0≠2*q by omega,
        false_and,false_or,true_and,or_false] using rel

theorem Law.initial (h : Law a p q) (pos : 0<n) (lt : n<p+2*q) : In a n := by
  by_contra bad
  obtain ⟨i,hi⟩ := h.witness pos bad
  have A := Nat.mul_le_mul_left p (show 1≤a i by have := h.run.low i; omega)
  have B := Nat.mul_le_mul_left q (show 2≤a (i+1) by have := h.run.low (i+1); omega)
  rw [Nat.mul_one] at A
  rw [Nat.mul_comm q 2] at B
  omega

theorem Law.onto (h : Law a p q) : Function.Surjective (code a p q) := by
  have hp := h.left
  have hq := h.right
  have one : In a 1 := ⟨0,h.run.start⟩
  have two : In a (1+1) := h.initial (by omega) (by omega)
  let b := p+2*q
  have big : 3≤b := by unfold b; omega
  have hole : ¬In a b := by
    have := (h.block (show 0<b by omega)).mpr
    exact this ⟨1,one,.inl ⟨two,by unfold b; omega⟩⟩
  have before := h.before (by omega) hole
  intro i
  have lt := i.isLt
  have four : count p q ≤ 4 := by unfold count; split <;> omega
  by_cases z : i.val=0
  · exact ⟨1,Fin.ext (by simp [code,one,two,z])⟩
  by_cases u : i.val=1
  · exact ⟨b-1,Fin.ext (by simp [code,before,Nat.sub_add_cancel (show 1≤b by omega),hole,u])⟩
  by_cases v : i.val=2
  · exact ⟨b,Fin.ext (by simp [code,hole,origin,show b≠0 by omega,v])⟩
  have ne : p≠q := by
    intro e
    have three : count p q=3 := ite_eq_left e
    omega
  exact ⟨0,Fin.ext (by simp [code,h.run.no_zero,origin,ne,show i.val=3 by omega])⟩

theorem Law.minimum (h : Law a p q) :
    IsLeast {k | Realizes (p+q) (In a) k} (count p q) :=
  exact_size (by have := h.left; have := h.right; omega)
    (code a p q) h.onto (fun e => (h.same.mp e).1) h.stable h.apart

theorem minimum_states (p q : ℕ) (hp : 0<p) (hq : 0<q) :
    IsLeast {k | Realizes (p+q) (In (build {rule p q})) k} (if p=q then 3 else 4) :=
  Law.minimum ⟨hp,hq,infinite _⟩

#print axioms minimum_states
end Neighbors
