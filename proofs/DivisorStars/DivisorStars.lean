/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Antti Karttunen's comparison of A286518 with A318670.
  Retain the singleton subsets missed by the deletion map. They give
  a quantitative improvement and the precise equality criterion.
-/
module
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section
open Finset Relation
open scoped Classical
namespace DivisorStars

def base (n : ℕ) := (Icc 2 n).filter (· ∣ n)
def proper (n : ℕ) := (base n).erase n
def valid (n : ℕ) := (base n).powerset.filter fun s => s.lcm id=n
def starters (n : ℕ) := (valid n).filter fun s => ∑ x ∈ s, x ≤ n

def Edge (s : Finset ℕ) (x y : ℕ) :=
  x∈s ∧ y∈s ∧ x≠y ∧ ¬Nat.Coprime x y

def Connected (s : Finset ℕ) :=
  s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, ReflTransGen (Edge s) x y

def linked (n : ℕ) := (valid n).filter Connected

variable {n x : ℕ} {s : Finset ℕ}

lemma member : x∈base n ↔ 2≤x ∧ x≤n ∧ x∣n := by
  simp only [base,mem_filter,mem_Icc,and_assoc]

/-- Restricting to divisors loses no finite sets of lcm n. -/
lemma valid_iff (hn : 1<n) : s∈valid n ↔ (∀ x ∈ s, 1<x) ∧ s.lcm id=n := by
  simp only [valid,mem_filter,mem_powerset]
  constructor
  · exact fun ⟨u,v⟩ => ⟨fun x hx => (member.mp (u hx)).1,v⟩
  · rintro ⟨u,v⟩
    refine ⟨?_,v⟩
    intro x hx
    have d : x∣n := by rw [←v];exact dvd_lcm (f:=id) hx
    exact member.mpr ⟨u x hx,Nat.le_of_dvd (by omega) d,d⟩

lemma nonempty (hn : 1<n) (h : s∈valid n) : s.Nonempty := by
  by_contra! e
  have t:=((valid_iff hn).mp h).2
  rw [e,lcm_empty] at t
  omega

lemma star (hn : 1<n) (u : s ⊆ proper n) : insert n s ∈ linked n := by
  have sub : insert n s ⊆ base n := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact member.mpr ⟨hn,le_rfl,dvd_rfl⟩
    · exact (mem_erase.mp (u h)).2
  have top : n∈insert n s := mem_insert_self _ _
  have v : insert n s∈valid n := mem_filter.mpr ⟨mem_powerset.mpr sub,
    Nat.dvd_antisymm (lcm_dvd fun _ e => (member.mp (sub e)).2.2)
      (dvd_lcm (f:=id) top)⟩
  refine mem_filter.mpr ⟨v,⟨n,top⟩,?_⟩
  intro x hx y hy
  apply ReflTransGen.trans (b:=n)
  · by_cases e : x=n
    · rw [e]
    obtain ⟨l,_,d⟩:=member.mp (sub hx)
    exact .single ⟨hx,top,e,by rw [Nat.Coprime,Nat.gcd_eq_left d];omega⟩
  · by_cases e : n=y
    · rw [e]
    obtain ⟨l,_,d⟩:=member.mp (sub hy)
    exact .single ⟨top,hy,e,by rw [Nat.Coprime,Nat.gcd_eq_right d];omega⟩

theorem stars (hn : 1<n) : 2^ #(proper n)≤ #(linked n) := by
  let f (s : Finset ℕ) := insert n s
  have inv (s : Finset ℕ) (h : s∈(proper n).powerset) : (f s).erase n=s := by
    apply erase_insert
    exact fun u => (mem_erase.mp ((mem_powerset.mp h) u)).1 rfl
  have inj : Set.InjOn f ↑(proper n).powerset := by
    intro s hs t ht e
    rw [←inv s hs,e,inv t ht]
  have sub : (proper n).powerset.image f ⊆ linked n := by
    intro s hs
    obtain ⟨t,ht,rfl⟩:=mem_image.mp hs
    exact star hn (mem_powerset.mp ht)
  rw [←card_powerset,←card_image_of_injOn inj]
  exact card_le_card sub

lemma eraseTop (hn : 1<n) (h : s∈starters n) (t : n∈s) : s={n} := by
  obtain ⟨v,p⟩:=mem_filter.mp h
  have u:=((valid_iff hn).mp v).1
  have eq:=sum_erase_add s (fun i => i) t
  apply Subset.antisymm _ (singleton_subset_iff.mpr t)
  intro x hx
  rw [mem_singleton]
  by_contra e
  have l := single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨e,hx⟩ : x∈s.erase n)
  have := u x hx
  omega

def restore (n : ℕ) (s : Finset ℕ) := if s=∅ then {n} else s

lemma decode (hn : 1<n) (h : s∈starters n) : restore n (s.erase n)=s := by
  by_cases u : n∈s
  · rw [eraseTop hn h u];simp [restore]
  rw [erase_eq_of_notMem u,restore,ite_eq_right (nonempty hn (mem_filter.mp h).1).ne_empty]

theorem saved (hn : 1<n) : #(starters n)+ #(proper n)≤2^ #(proper n) := by
  let f (s : Finset ℕ):=s.erase n
  let r (x : ℕ):=({x} : Finset ℕ)
  have inj : Set.InjOn f ↑(starters n) := by
    intro s hs t ht e
    rw [←decode hn hs,←decode hn ht]
    exact congrArg (restore n) e
  have jr : Function.Injective r := by intro x y h;simpa [r] using h
  have dis : Disjoint ((starters n).image f) ((proper n).image r) := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨t,h,e⟩:=mem_image.mp hs
    obtain ⟨x,u,rfl⟩:=mem_image.mp ht
    have l : t={x} := by
      rw [←decode hn h,show t.erase n=r x from e]
      simp [restore,r]
    have z:=((valid_iff hn).mp (mem_filter.mp h).1).2
    rw [l] at z
    exact (mem_erase.mp u).1 (by simpa using z)
  have sub : (starters n).image f ∪ (proper n).image r ⊆ (proper n).powerset := by
    intro s hs
    rw [mem_powerset]
    rcases mem_union.mp hs with t|t
    · obtain ⟨t,u,rfl⟩:=mem_image.mp t
      have h := mem_powerset.mp (mem_filter.mp (mem_filter.mp u).1).1
      intro x hx
      obtain ⟨e,w⟩:=mem_erase.mp hx
      exact mem_erase.mpr ⟨e,h w⟩
    · obtain ⟨x,h,rfl⟩:=mem_image.mp t
      exact singleton_subset_iff.mpr h
  have t:=card_le_card sub
  rwa [card_union_of_disjoint dis,card_image_of_injOn inj,card_image_of_injective _ jr,
       card_powerset] at t

theorem Karttunen (hn : 1<n) : #(starters n)+ #(proper n)≤ #(linked n) :=
  (saved hn).trans (stars hn)

theorem equality (hn : 1<n) : #(starters n)= #(linked n) ↔ n.Prime := by
  constructor
  · intro e
    have u:=Karttunen hn
    have t : proper n=∅ := card_eq_zero.mp (by omega)
    rw [Nat.prime_def_lt']
    refine ⟨hn,?_⟩
    intro m l v d
    have h : m∈proper n:=mem_erase.mpr ⟨v.ne,member.mpr ⟨l,v.le,d⟩⟩
    rw [t] at h
    exact notMem_empty m h
  · intro p
    have sub : linked n ⊆ starters n := by
      intro s hs
      have h:=(mem_filter.mp hs).1
      have u:=mem_powerset.mp (mem_filter.mp h).1
      have t : s ⊆ {n} := by
        intro x hx
        obtain ⟨l,_,d⟩:=member.mp (u hx)
        exact mem_singleton.mpr (((Nat.prime_def.mp p).2 x d).resolve_left (by omega))
      obtain ⟨x,hx⟩:=nonempty hn h
      have v : x=n := mem_singleton.mp (t hx)
      have w : s={n} := Subset.antisymm t (singleton_subset_iff.mpr (v ▸ hx))
      exact mem_filter.mpr ⟨h,by rw [w];simp⟩
    have := Karttunen hn
    exact le_antisymm (by omega) (card_le_card sub)

#print axioms valid_iff
#print axioms saved
#print axioms stars
#print axioms Karttunen
#print axioms equality
end DivisorStars
end
