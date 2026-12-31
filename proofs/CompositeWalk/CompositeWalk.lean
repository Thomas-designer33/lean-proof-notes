/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A251756. Greedy walks for any family of prime pairs visit
  every positive multiple of an allowed pair product.
-/
module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace CompositeWalk
open Filter Finset
abbrev Rule := ℕ → ℕ → Prop

def valid (B : Rule) (p q : ℕ) := p.Prime ∧ q.Prime ∧ B p q
def hits (B : Rule) (x : ℕ) := ∃ p q, valid B p q ∧ p*q∣x
def link (B : Rule) (x y : ℕ) := ∃ p q, valid B p q ∧ p*q∣x ∧ p*q∣y

structure Greedy (B : Rule) (f : ℕ → ℕ) : Prop where
  start : f 0=0
  least : ∀ n, IsLeast {k | link B (f n) k ∧ ∀ i, i≤n → f i≠k} (f (n+1))

variable {B : Rule} {f : ℕ → ℕ}

lemma posPair {p q : ℕ} (v : valid B p q) : 0<p*q := Nat.mul_pos v.1.pos v.2.1.pos

lemma fresh (h : Greedy B f) {i j : ℕ} (t : i<j) : f i≠f j := by
  cases j with
  | zero => omega
  | succ j => exact (h.least j).1.2 i (by omega)

theorem injective (h : Greedy B f) : Function.Injective f := by
  intro i j e
  by_contra n
  rcases lt_or_gt_of_ne n with a|a
  · exact fresh h a e
  · exact fresh h a e.symm

lemma large (h : Greedy B f) (m : ℕ) : ∃ r, ∀ n, r≤n → m<f n :=
  eventually_atTop.1 ((injective h).nat_tendsto_atTop.eventually (eventually_gt_atTop m))

lemma positive (h : Greedy B f) (n : ℕ) : 0<f (n+1) := by
  have t := fresh h (show 0<n+1 by omega)
  rw [h.start] at t
  omega

lemma supported (h : Greedy B f) (n : ℕ) : hits B (f (n+1)) := by
  obtain ⟨p,q,v,_,s⟩ := (h.least n).1.1
  exact ⟨p,q,v,s⟩

lemma missing (h : Greedy B f) {m : ℕ} (hm : 0<m) (v : hits B m)
    (skip : ∀ n, f n≠m) : ∃ C : ℕ, 0<C ∧ ∀ n, 0<f n → ¬ C∣f n := by
  obtain ⟨p,q,w,d⟩ := v
  obtain ⟨r,t⟩ := large h m
  let S := ∑ i ∈ range r, f i
  refine ⟨(S+1)*m,Nat.mul_pos (by omega) hm,?_⟩
  intro n l y
  have b : f (n+1)≤m :=
    (h.least n).2 ⟨⟨p,q,w,dvd_trans d (dvd_trans (dvd_mul_left m _) y),d⟩,fun i _ => skip i⟩
  have u : n<r := by
    by_contra! a
    exact (t _ (by omega : r≤n+1)).not_ge b
  have e : f n≤S := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.mpr u)
  have g := Nat.le_of_dvd l y
  have j := Nat.mul_le_mul_left (S+1) hm
  omega

lemma cap (h : Greedy B f) {C : ℕ} (c : 0<C) (miss : ∀ n, 0<f n → ¬ C∣f n)
    (n p q : ℕ) (w : valid B p q) (d : p*q∣f n) : f (n+1)≤p*q*C := by
  refine (h.least n).2 ⟨⟨p,q,w,d,dvd_mul_right _ _⟩,?_⟩
  intro i _ e
  apply miss i
  · rw [e]
    exact Nat.mul_pos (posPair w) c
  · rw [e]
    exact dvd_mul_left _ _

lemma primeBound (h : Greedy B f) {C : ℕ} (c : 0<C) (miss : ∀ n, 0<f n → ¬ C∣f n)
    (n p : ℕ) (hp : p.Prime) (a : p∣f (n+1)) : p≤f 1+C := by
  induction n with
  | zero => exact (Nat.le_of_dvd (positive h 0) a).trans (Nat.le_add_right (f 1) C)
  | succ n ih =>
    obtain ⟨r,s,w,d,⟨j,e⟩⟩ := (h.least (n+1)).1.1
    have v := cap h c miss (n+1) r s w d
    have l := positive h (n+1)
    rw [e] at a v l
    rcases hp.dvd_mul.mp a with x|x
    · exact ih (dvd_trans x d)
    · have y := Nat.le_of_dvd (Nat.pos_of_mul_pos_left l) x
      have z := Nat.le_of_mul_le_mul_left v (posPair w)
      omega

theorem covers (h : Greedy B f) {m : ℕ} (hm : 0<m) (v : hits B m) : ∃ n, f n=m := by
  by_contra! skip
  obtain ⟨C,c,miss⟩ := missing h hm v skip
  let L := f 1+C
  obtain ⟨r,t⟩ := large h (L*L*C)
  obtain ⟨p,q,w,d⟩ := supported h r
  have u : p≤L := primeBound h c miss r p w.1 (dvd_trans (dvd_mul_right p q) d)
  have z : q≤L := primeBound h c miss r q w.2.1 (dvd_trans (dvd_mul_left q p) d)
  have e := (cap h c miss (r+1) p q w d).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul u z))
  exact (t _ (by omega : r≤r+1+1)).not_ge e

def anyPair : Rule := fun _ _ => True

theorem composite {m : ℕ} (hm : 0<m) : hits anyPair m ↔ 1<m ∧ ¬m.Prime := by
  constructor
  · rintro ⟨p,q,w,d⟩
    have u := Nat.le_of_dvd hm d
    have v := w.1.two_le
    have y := w.2.1.two_le
    have z : p<m := by nlinarith
    exact ⟨by omega,fun t => Nat.prime_def_lt'.mp t |>.2 p v z (dvd_trans (dvd_mul_right _ _) d)⟩
  · rintro ⟨u,v⟩
    obtain ⟨p,hp,⟨k,e⟩⟩ := Nat.exists_prime_and_dvd u.ne'
    have z : k≠1 := by
      intro y
      rw [y,mul_one] at e
      exact v (e ▸ hp)
    obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd z
    exact ⟨p,q,⟨hp,hq,trivial⟩,by rw [e];exact Nat.mul_dvd_mul_left _ d⟩

theorem permutation (h : Greedy anyPair f) (m : ℕ) :
    (∃! n, f (n+1)=m) ↔ 1<m ∧ ¬m.Prime := by
  constructor
  · rintro ⟨n,rfl,_⟩
    exact (composite (positive h n)).mp (supported h n)
  · intro v
    have a : 0<m := by omega
    obtain ⟨n,e⟩ := covers h a ((composite a).mpr v)
    cases n with
    | zero => rw [h.start] at e;omega
    | succ n =>
      exact ⟨n,e,fun j u => Nat.succ.inj (injective h (u.trans e.symm))⟩

noncomputable section
def options (B : Rule) (s : ℕ × Finset ℕ) := {k | link B s.1 k ∧ k∉s.2}

def path (B : Rule) : ℕ → ℕ × Finset ℕ
  | 0 => (0,{0})
  | n+1 =>
    let s := path B n
    let k := sInf (options B s)
    (k,insert k s.2)

def walk (B : Rule) (n : ℕ) := (path B n).1

lemma history (B : Rule) (n k : ℕ) : k∈(path B n).2 ↔ ∃ i, i≤n ∧ walk B i=k := by
  induction n with
  | zero => simp [path,walk,eq_comm]
  | succ n ih =>
    change k∈insert (walk B (n+1)) (path B n).2 ↔ _
    rw [mem_insert,ih]
    constructor
    · rintro (e|⟨i,t,e⟩)
      · exact ⟨_,le_rfl,e.symm⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,t,e⟩
      rcases t.eq_or_lt with a|a
      · subst i;exact Or.inl e.symm
      · exact Or.inr ⟨i,by omega,e⟩

lemma nonempty {s : ℕ × Finset ℕ} (h : hits B s.1) : (options B s).Nonempty := by
  obtain ⟨p,q,w,d⟩ := h
  let M := ∑ i ∈ s.2, i
  let k := p*q*(M+1)
  refine ⟨k,⟨p,q,w,d,dvd_mul_right _ _⟩,?_⟩
  intro y
  have e : k≤M := single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) y
  have v : M+1≤k := Nat.le_mul_of_pos_left _ (posPair w)
  omega

theorem construct (h : hits B 0) : Greedy B (walk B) := by
  have u (n : ℕ) : hits B (path B n).1 := by
    induction n with
    | zero => exact h
    | succ n ih =>
      obtain ⟨p,q,v,_,t⟩ := (Nat.sInf_mem (nonempty ih)).1
      exact ⟨p,q,v,t⟩
  refine ⟨rfl,?_⟩
  intro n
  have e := Nat.sInf_mem (nonempty (u n))
  constructor
  · refine ⟨e.1,?_⟩
    intro i t a
    exact e.2 ((history _ _ _).mpr ⟨i,t,a⟩)
  · intro k v
    apply Nat.sInf_le (s := options B (path B n))
    refine ⟨v.1,?_⟩
    intro y
    obtain ⟨i,t,a⟩ := (history B n k).mp y
    exact v.2 i t a

theorem unique (h : Greedy B f) {g : ℕ → ℕ} (u : Greedy B g) : f=g := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [h.start,u.start]
    | succ n =>
      have e : {k | link B (f n) k ∧ ∀ i, i≤n → f i≠k} =
               {k | link B (g n) k ∧ ∀ i, i≤n → g i≠k} := by
        ext k
        simp only [Set.mem_ofPred_eq,ih n (by omega)]
        apply and_congr_right
        intro _
        exact forall_congr' fun i => imp_congr_right fun t => by rw [ih i (by omega)]
      have y := h.least n
      rw [e] at y
      exact y.unique (u.least n)

theorem adamsWatters (m : ℕ) :
    (∃! n, walk anyPair (n+1)=m) ↔ 1<m ∧ ¬m.Prime :=
  permutation (construct ⟨2,2,⟨Nat.prime_two,Nat.prime_two,trivial⟩,dvd_zero _⟩) m

#print axioms injective
#print axioms covers
#print axioms composite
#print axioms permutation
#print axioms construct
#print axioms unique
#print axioms adamsWatters
end

theorem linkIff (x y : ℕ) : link anyPair x y ↔
    ∃ d : ℕ, 1<d ∧ ¬d.Prime ∧ d∣x ∧ d∣y := by
  constructor
  · rintro ⟨p,q,w,d,e⟩
    have z := (composite (posPair w)).mp ⟨p,q,w,dvd_rfl⟩
    exact ⟨p*q,z.1,z.2,d,e⟩
  · rintro ⟨d,a,b,u,v⟩
    obtain ⟨p,q,w,h⟩ := (composite (by omega : 0<d)).mpr ⟨a,b⟩
    exact ⟨p,q,w,dvd_trans h u,dvd_trans h v⟩

#print axioms linkIff

end CompositeWalk
end
