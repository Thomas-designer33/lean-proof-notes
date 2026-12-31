/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Ridouane Oudra's divisor-sum conjecture for OEIS A257008.
  https://oeis.org/A257008, sequence by Barry R. Smith.
  Positive reduced coefficient triples, with no primitivity restriction.
-/
module
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Zagier
open Finset
abbrev Triple := ℕ × ℕ × ℕ
abbrev Pack := Σ _ : ℕ, ℕ × ℕ
variable {n k h g a b c : ℕ}

def reduced (n : ℕ) : Set Triple :=
  {t | 0<t.1 ∧ 0<t.2.2 ∧ t.1+t.2.2<t.2.1 ∧
    t.2.1^2=n^2+4+4*t.1*t.2.2}

def pool (n : ℕ) : Finset Pack :=
  (range (n+1)).sigma fun k => (k*(n-k)+1).divisorsAntidiagonal

theorem mem : (⟨k,h,g⟩ : Pack) ∈ pool n ↔ k≤n ∧ h*g=k*(n-k)+1 := by
  simp [pool,Nat.mem_divisorsAntidiagonal]

theorem size (n : ℕ) :
    (pool n).card = ∑ k ∈ range (n+1), (k*(n-k)+1).divisors.card := by
  rw [pool,card_sigma]
  exact sum_congr rfl fun k _ => by rw [← Nat.map_div_left_divisors,card_map]

def turn (n : ℕ) (x : Pack) : Pack := ⟨n-x.1,x.2.2,x.2.1⟩
abbrev good (n : ℕ) (x : Pack) := n-x.1<x.2.1
def side (n : ℕ) := (pool n).filter (good n)

theorem cross (pos : 0<n) (le : k≤n) (eq : h*g=k*(n-k)+1) :
    k<g ↔ ¬ n-k<h := by
  constructor
  · intro u v
    have t := Nat.mul_le_mul v u
    have e : (n-k)+k=n := by omega
    nlinarith
  · intro u
    by_contra! v
    have t := Nat.mul_le_mul (Nat.le_of_not_gt u) v
    nlinarith

theorem reverse_mem {x : Pack} (hx : x ∈ pool n) : turn n x ∈ pool n := by
  rcases x with ⟨i,r,s⟩
  rw [mem] at hx
  simp only [turn,mem]
  exact ⟨by omega,by rw [Nat.sub_sub_self hx.1,mul_comm s,hx.2,mul_comm i]⟩

theorem twice {x : Pack} (hx : x ∈ pool n) : turn n (turn n x)=x := by
  rcases x with ⟨i,r,s⟩
  simp only [turn,Nat.sub_sub_self (mem.mp hx).1]

theorem switch (pos : 0<n) {x : Pack} (hx : x ∈ pool n) :
    good n (turn n x) ↔ ¬ good n x := by
  rcases x with ⟨i,r,s⟩
  obtain ⟨le,eq⟩ := mem.mp hx
  simp only [good,turn,Nat.sub_sub_self le]
  exact cross pos le eq

theorem half (pos : 0<n) : 2*(side n).card=(pool n).card := by
  have e : (side n).card = ((pool n).filter fun x => ¬good n x).card := by
    refine card_bij' (fun x _ => turn n x) (fun x _ => turn n x) ?_ ?_
      (fun x hx => twice (mem_filter.mp hx).1) (fun x hx => twice (mem_filter.mp hx).1)
    · intro x hx
      obtain ⟨m,u⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨reverse_mem m,fun h => (switch pos m).mp h u⟩
    · intro x hx
      obtain ⟨m,u⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨reverse_mem m,(switch pos m).mpr u⟩
  rw [two_mul]
  exact (congrArg ((side n).card + ·) e).trans (card_filter_add_card_filter_not (good n))

def encode (n : ℕ) (x : Pack) : Triple :=
  let k := x.1
  let h := x.2.1
  let g := x.2.2
  let c := h+k-(n-k+g)
  (h,h+g+c,c)

def decode (n : ℕ) (t : Triple) : Pack :=
  ⟨(t.2.1+n-2*t.1)/2,t.1,t.2.1-(t.1+t.2.2)⟩

theorem bridge {l : ℕ} (e : h+k=l+g+c) :
    (h+g+c)^2+4*k*l=(k+l)^2+4*h*g+4*h*c := by
  have h₁ := congrArg (fun t => t*h) e
  have h₂ := congrArg (fun t => t*l) e
  have h₃ := congrArg (fun t => t*(k+g+c)) e
  nlinarith only [h₁,h₂,h₃]

theorem forwards (pos : 0<n) {x : Pack} (hx : x ∈ side n) :
    encode n x ∈ reduced n ∧ decode n (encode n x)=x := by
  rcases x with ⟨k,h,g⟩
  obtain ⟨hh,gt⟩ := mem_filter.mp hx
  obtain ⟨le,eq⟩ := mem.mp hh
  change n-k<h at gt
  have gk : g≤k := le_of_not_gt fun u => (cross pos le eq).mp u gt
  have gp : 0<g := by by_contra! z; rw [show g=0 by omega,mul_zero] at eq; omega
  let c := h+k-(n-k+g)
  have e : h+k=n-k+g+c := by dsimp [c]; omega
  have cp : 0<c := by omega
  change (h,h+g+c,c) ∈ reduced n ∧ decode n (h,h+g+c,c) = _
  refine ⟨⟨by omega,cp,by dsimp only; omega,?_⟩,?_⟩
  · have j := bridge e
    rw [Nat.add_sub_of_le le] at j
    dsimp only
    nlinarith only [j,eq]
  · simp only [decode]
    rw [show (h+g+c+n-2*h)/2=k by omega,show h+g+c-(h+c)=g by omega]

theorem bounds (aa : 0<a) (big : a+c<b) (d : b^2=n^2+4+4*a*c) :
    2*a≤b+n ∧ b≤n+2*a := by
  have v : 4*a*b ≥ 4*a*(a+c+1) := Nat.mul_le_mul_left _ big
  constructor
  · by_contra! e
    have u := Nat.mul_le_mul (show b+n+1≤2*a by omega) (show b+n+1≤2*a by omega)
    nlinarith [Nat.mul_le_mul_left n e, Nat.mul_le_mul_left b e]
  · by_contra! e
    have u := Nat.mul_le_mul (show n+2*a+1≤b by omega) (show n+2*a+1≤b by omega)
    nlinarith [Nat.mul_le_mul_left n e, Nat.mul_le_mul_left (2*a) e]


theorem backwards (pos : 0<n) {t : Triple} (ht : t ∈ reduced n) :
    decode n t ∈ side n ∧ encode n (decode n t)=t := by
  rcases t with ⟨a,b,c⟩
  obtain ⟨aa,cc,big,d⟩ := ht
  dsimp only at aa cc big d
  obtain ⟨u,v⟩ := bounds aa big d
  have par : Even (b+n) := by
    rw [Nat.even_add,← Nat.even_pow' (show 2≠0 by omega),← Nat.even_pow' (m:=n)
      (show 2≠0 by omega),d,Nat.even_iff,Nat.even_iff]
    rw [mul_assoc 4]
    omega
  let k := (b+n-2*a)/2
  let g := b-(a+c)
  have e : b+n=2*a+2*k := by
    rw [Nat.even_iff] at par
    dsimp [k]; omega
  have le : k≤n := by omega
  have t₁ : a+k=n-k+g+c := by dsimp [g]; omega
  have t₂ : a+g+c=b := by dsimp [g]; omega
  have eq : a*g=k*(n-k)+1 := by
    have j := bridge t₁
    rw [t₂,Nat.add_sub_of_le le] at j
    nlinarith only [j,d]
  have gt : n-k<a := by
    by_contra h
    have := (cross pos le eq).mpr h
    omega
  change (⟨k,a,g⟩ : Pack) ∈ side n ∧ encode n ⟨k,a,g⟩=_
  refine ⟨mem_filter.mpr ⟨mem.mpr ⟨le,eq⟩,gt⟩,?_⟩
  simp only [encode,show a+k-(n-k+g)=c by omega,t₂]

theorem all_forms (pos : 0<n) :
    reduced n = ↑((side n).image (encode n)) := by
  ext t
  rw [coe_image]
  constructor
  · intro ht
    exact ⟨_,(backwards pos ht).1,(backwards pos ht).2⟩
  · rintro ⟨x,hx,rfl⟩
    exact (forwards pos hx).1

theorem A257008 (n : ℕ) (pos : 0<n) :
    (reduced n).Finite ∧ 2*(reduced n).ncard =
      ∑ k ∈ range (n+1), (k*(n-k)+1).divisors.card := by
  have inj : Set.InjOn (encode n) ↑(side n) := by
    intro x hx y hy e
    rw [← (forwards pos hx).2,← (forwards pos hy).2,e]
  rw [all_forms pos,Set.ncard_coe_finset,card_image_of_injOn inj,half pos,size]
  exact ⟨Finset.finite_toSet _,rfl⟩

#print axioms half
#print axioms forwards
#print axioms backwards
#print axioms A257008
end Zagier

