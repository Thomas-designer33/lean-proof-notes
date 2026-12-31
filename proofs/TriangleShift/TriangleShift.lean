/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Michel Marcus's observation in OEIS A386849 (22 Sep 2025).
  The second index is OEIS A082183, whose domain starts at 2.
-/
module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace TriangleShift

def T (k : ℕ) := k*(k+1)/2
def accepts (n t : ℕ) := 0<t ∧ (∃ k, t=T k) ∧ ∃ s : ℕ, n^2+8*t=s^2
def adds (n k : ℕ) := 0<k ∧ ∃ m, T n + T k = T m
def first (p : ℕ → Prop) (k : ℕ) := p k ∧ ∀ j, p j → k ≤ j

lemma two (k : ℕ) : 2*T k=k*(k+1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd k with ⟨j,h⟩|⟨j,h⟩
  · exact dvd_mul_of_dvd_left ⟨j,by omega⟩ _
  · exact dvd_mul_of_dvd_right ⟨j+1,by omega⟩ _

lemma next (k : ℕ) : T (k+1)=T k+k+1 := by
  nlinarith [two k,two (k+1)]

lemma mono : StrictMono T := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [next];omega

lemma pos (k : ℕ) : 0<T k ↔ 0<k := by
  change T 0 < T k ↔ _
  exact mono.lt_iff_lt

lemma key (k : ℕ) : 8*T k+1=(2*k+1)^2 := by
  nlinarith [two k]

lemma under {n t : ℕ} (h : accepts n t) : ∃ k, 0<k ∧ t=T k ∧ ∃ s, n^2+8*T k=s^2 := by
  obtain ⟨hp,⟨k,rfl⟩,e⟩ := h
  exact ⟨k,(pos k).mp hp,rfl,e⟩

theorem odd (n t : ℕ) : accepts (2*n+1) t ↔ ∃ k, adds n k ∧ t=T k := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl,s,hs⟩ := under h
    refine ⟨k,⟨hk,?_⟩,rfl⟩
    rcases Nat.even_or_odd s with ⟨m,rfl⟩|⟨m,rfl⟩
    · ring_nf at hs
      omega
    · exact ⟨m,by nlinarith [key n,key m]⟩
  rintro ⟨k,⟨hk,m,hm⟩,rfl⟩
  exact ⟨(pos k).mpr hk,⟨k,rfl⟩,2*m+1,by nlinarith [key n,key m]⟩

lemma existsAdds (n : ℕ) (hn : 2≤n) : ∃ k, adds n k := by
  have g := mono.monotone hn
  rw [show T 2 = 3 by rfl] at g
  refine ⟨T n-1,by omega,T n,?_⟩
  have e := next (T n-1)
  rw [Nat.sub_add_cancel (by omega)] at e
  omega

open Classical in
def small (n : ℕ) (hn : 2 ≤ n) := Nat.find (existsAdds n hn)

lemma minimal (n : ℕ) (hn : 2 ≤ n) : first (adds n) (small n hn) := by
  classical
  exact ⟨Nat.find_spec (existsAdds n hn),fun _ h => Nat.find_min' (existsAdds n hn) h⟩

theorem marcus (n : ℕ) (hn : 0<n) :
    first (accepts (2*n+3)) (T (small (n+1) (by omega))) := by
  rw [show 2*n+3=2*(n+1)+1 by omega]
  have h := minimal (n+1) (by omega)
  refine ⟨(odd _ _).mpr ⟨_,h.1,rfl⟩,?_⟩
  intro t ht
  obtain ⟨k,hk,rfl⟩ := (odd _ _).mp ht
  exact mono.monotone (h.2 _ hk)

theorem noThree (t : ℕ) : ¬ accepts 3 t := by
  intro ht
  obtain ⟨k,⟨hk,m,e⟩,_⟩ := (odd 1 t).mp ht
  rw [show T 1 = 1 by rfl] at e
  have l : k < m := mono.lt_iff_lt.mp (by omega)
  have u := mono.monotone l
  rw [Nat.succ_eq_add_one,next] at u
  omega

/-- On the even side, use q² = T(q²) - T(q²-1). -/
theorem candidate (q : ℕ) (hq : 2 ≤ q) : accepts (2*q) (T (q^2-1)) := by
  have h : 1<q^2 := by nlinarith
  refine ⟨(pos _).mpr (by omega),⟨_,rfl⟩,2*q^2,?_⟩
  have e := two (q^2-1)
  rw [Nat.sub_add_cancel (by omega)] at e
  nlinarith [congrArg (fun r : ℕ => r*q^2) (Nat.sub_add_cancel (by omega : 1≤q^2))]

def gap (q d : ℕ) := 1<d ∧ d<2*q-1 ∧ d ∣ 4*q^2-1

lemma leftFactor (q k s : ℕ) (hq : 2≤q) (hk : 0<k) (he : (2*q)^2+8*T k=s^2) :
    ∃ u v, 0<u ∧ u<2*q-1 ∧ u*v+1=4*q^2 ∧ v=u+4*k+2 := by
  have h : 2*k+1<s := by
    by_contra! hn
    nlinarith [Nat.pow_le_pow_left hn 2,key k]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h.le
  have eq : u*(u+4*k+2)+1=4*q^2 := by
    rw [hu] at he
    nlinarith [key k]
  refine ⟨u,u+4*k+2,by omega,?_,eq,rfl⟩
  by_contra! hg
  have h' : 2*q ≤ u+1 := by omega
  nlinarith [Nat.pow_le_pow_left h' 2, Nat.mul_pos (show 0<u by omega) hk]

lemma rightFactor (q : ℕ) (hq : 2≤q) (hg : ∃ u, gap q u) :
    ∃ t, accepts (2*q) t ∧ t<T (q^2-1) := by
  obtain ⟨u,hu,hl,v,hv⟩ := hg
  have he : u*v+1=4*q^2 := by have : 1 ≤ 4*q^2 := by nlinarith
                              omega
  have hlt : u+2<v := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left u h,Nat.pow_lt_pow_left (show u+1<2*q by omega) (by omega : 2≠0)]
  obtain ⟨a,ha⟩ : Odd u := by
    rcases Nat.even_or_odd u with ⟨a,h⟩|h
    · rw [h] at he
      ring_nf at he
      omega
    exact h
  obtain ⟨b,hb⟩ : Odd v := by
    rcases Nat.even_or_odd v with ⟨b,h⟩|h
    · rw [h] at he
      ring_nf at he
      omega
    exact h
  have hk : ∃ k : ℕ, v=u+4*k+2 := by
    rw [ha,hb] at he
    ring_nf at he
    exact ⟨(b-a)/2,by omega⟩
  obtain ⟨k,rfl⟩ := hk
  have ks : k<q^2-1 := by
    have : (1+1)*(1+1+4*k+2) ≤ u*(u+4*k+2) := Nat.mul_le_mul hu (by omega)
    omega
  refine ⟨T k,⟨(pos k).mpr (by omega),⟨_,rfl⟩,u+2*k+1,?_⟩,mono ks⟩
  nlinarith [key k]

theorem tight (q : ℕ) (hq : 2≤q) :
    first (accepts (2*q)) (T (q^2-1)) ↔ ¬∃ u, gap q u := by
  constructor
  · rintro ⟨_,min⟩ hg
    obtain ⟨t,ht,e⟩ := rightFactor q hq hg
    exact e.not_ge (min _ ht)
  intro h
  refine ⟨candidate q hq,?_⟩
  intro t ht
  obtain ⟨k,hk,rfl,s,hs⟩ := under ht
  obtain ⟨u,v,hu,hl,he,rfl⟩ := leftFactor q k s hq hk hs
  have hone : u=1 := by
    by_contra hn
    exact h ⟨u,by omega,hl,u+4*k+2,by omega⟩
  rw [hone,one_mul] at he
  exact mono.monotone (by omega)
lemma factors (q : ℕ) (hq : 2≤q) : 4*q^2-1 = (2*q-1)*(2*q+1) := by
  have h := Nat.sub_add_cancel (show 1≤2*q by omega)
  have g : (2*q-1)*(2*q+1)+1=4*q^2 := by
    nlinarith [congrArg (fun t : ℕ => t*(2*q+1)) h]
  omega

lemma smaller {m : ℕ} (hm : 1<m) (hp : ¬Nat.Prime m) : ∃ p, 1<p ∧ 2*p≤m ∧ p∣m := by
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd hm.ne'
  refine ⟨p,pp.one_lt,?_,pd⟩
  obtain ⟨v,hv⟩ := pd
  have h : 2≤v := by
    by_contra! h
    have h1 : v=1 := by
      have : v ≠ 0 := by rintro rfl; rw [mul_zero] at hv;omega
      omega
    rw [h1,mul_one] at hv
    exact hp (hv ▸ pp)
  nlinarith [Nat.mul_le_mul_left p h]

theorem twins (q : ℕ) (hq : 2≤q) :
    first (accepts (2*q)) (T (q^2-1)) ↔ Nat.Prime (2*q-1) ∧ Nat.Prime (2*q+1) := by
  rw [tight q hq]
  constructor
  · intro h
    constructor
    · by_contra hp
      obtain ⟨p,hp1,hp2,hd⟩ := smaller (by omega : 1<2*q-1) hp
      exact h ⟨p,hp1,by omega,by rw [factors q hq];exact dvd_mul_of_dvd_left hd _⟩
    · by_contra hp
      obtain ⟨p,hp1,hp2,hd⟩ := smaller (by omega : 1<2*q+1) hp
      exact h ⟨p,hp1,by omega,by rw [factors q hq];exact dvd_mul_of_dvd_right hd _⟩
  rintro ⟨hl,hr⟩ ⟨u,hu,lt,h⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hu.ne'
  have le := Nat.le_of_dvd (by omega : 0<u) hd
  rw [factors q hq] at h
  rcases hp.dvd_mul.mp (hd.trans h) with x|x
  · have := (Nat.prime_dvd_prime_iff_eq hp hl).mp x;omega
  · have := (Nat.prime_dvd_prime_iff_eq hp hr).mp x;omega

theorem size (q : ℕ) (hq : 2≤q) :
    32*T (q^2-1)+4*(2*q)^2=(2*q)^4 := by
  have h : 1≤q^2 := by nlinarith
  have e := two (q^2-1)
  rw [Nat.sub_add_cancel h] at e
  nlinarith [congrArg (fun t : ℕ => t*q^2) (Nat.sub_add_cancel h)]

#print axioms odd
#print axioms marcus
#print axioms noThree
#print axioms candidate
#print axioms tight
#print axioms twins
#print axioms size

end TriangleShift
end
