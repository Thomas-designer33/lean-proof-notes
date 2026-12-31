/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A268696. Reading the next value from half the occurrence count
  forces a wave moving out from the middle of each record block.
  Counts record only the values strictly before the current index.
-/
module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace HalfVisits
open Finset
abbrev Counts := ℕ → ℕ

def bump (f : Counts) (x : ℕ) : Counts := fun j => if j=x then f j+1 else f j

def run : ℕ → ℕ × Counts
  | 0 => (1,fun _ => 0)
  | n+1 => let (x,f) := run n
           ((f x+1)/2,bump f x)

def val (n : ℕ) := (run n).1
def hits (n : ℕ) := (run n).2
def a (n : ℕ) := val (n-1)
def Here (n x : ℕ) (f : Counts) := val n=x ∧ hits n=f

theorem count (n j : ℕ) : hits n j = ∑ i ∈ range n, if j=val i then 1 else 0 := by
  induction n with
  | zero => simp [hits,run]
  | succ n ih =>
    change bump (hits n) (val n) j=_
    rw [bump,ih,sum_range_succ]
    by_cases e : j=val n <;> simp [e]

theorem recurrence (n : ℕ) :
    a (n+2) = (∑ i ∈ range (n+1), if a (n+1)=a (i+1) then 1 else 0)/2 := by
  simp only [a,Nat.add_sub_cancel]
  change (hits n (val n)+1)/2=_
  rw [count,sum_range_succ,ite_eq_left rfl]

lemma Here.move {n x y : ℕ} {f : Counts} (h : Here n x f) (e : (f x+1)/2=y) :
    Here (n+1) y (bump f x) := by
  change (hits n (val n)+1)/2=y ∧ bump (hits n) (val n)=bump f x
  rw [h.1,h.2,e]
  exact ⟨rfl,rfl⟩

/-- Visit profile just before the first occurrence of k, for k at least three. -/
def freq (k : ℕ) : Counts := fun j =>
  if j=0 then k else if j=1 then 2*k else if j+1=k then 2
  else 2*(k-j) - if k≤2*j then 1 else 0

lemma fzero (k : ℕ) : freq k 0 = k := by simp [freq]
lemma fone (k : ℕ) : freq k 1 = 2*k := by simp [freq]
lemma unseen {k j : ℕ} (h : 2≤k) (e : k≤j) : freq k j=0 := by
  simp only [freq,ite_eq_right (by omega : j≠0),ite_eq_right (by omega : j≠1),
    ite_eq_right (by omega : j+1≠k),Nat.sub_eq_zero_of_le e,mul_zero,Nat.zero_sub]

lemma edge {k j : ℕ} (h : 3≤k) (e : j+1=k) : freq k j=2 := by
  simp [freq,e,show j≠0 by omega,show j≠1 by omega]

lemma inner {k j : ℕ} (l : 2≤j) (u : j+1<k) :
    freq k j=2*(k-j) - if k≤2*j then 1 else 0 := by
  simp [freq,show j≠0 by omega,show j≠1 by omega,u.ne]

def start (k : ℕ) := bump (bump (freq k) k) 0
def mid (k s : ℕ) : Counts := fun j =>
  if s<j ∧ j<k-s then freq (k+1) j else start k j

lemma started {k j : ℕ} (p : 0<j) (l : j<k) : start k j=freq k j := by
  simp [start,bump,p.ne',l.ne]

lemma sides {k s : ℕ} (p : 2≤s) (h : 2*s<k) :
    mid k s (k-s)=2*s-1 ∧ mid k s s=2*(k-s) ∧
    mid k (s-1) (k-s) = 2*s+1 ∧ mid k (s-1) s=2*(k-s)+2 := by
  have l := inner (k:=k) p (by omega : s+1<k)
  have r := inner (k:=k) (by omega : 2≤k-s) (by omega)
  have l' := inner (k:=k+1) p (by omega)
  have r' := inner (k:=k+1) (by omega : 2≤k-s) (by omega)
  rw [ite_eq_right (by omega : ¬ k≤2*s)] at l
  rw [ite_eq_left (by omega : k≤2*(k-s))] at r
  rw [ite_eq_right (by omega : ¬ k+1≤2*s)] at l'
  rw [ite_eq_left (by omega : k+1≤2*(k-s))] at r'
  unfold mid
  rw [ite_eq_right (by omega : ¬(s<k-s ∧ k-s<k-s)),ite_eq_right (by omega : ¬(s<s ∧ s<k-s)),
    started (by omega : 0<k-s) (by omega),started (by omega : 0<s) (by omega),
    ite_eq_left (by omega : s-1<k-s ∧ k-s<k-(s-1)),ite_eq_left (by omega : s-1<s ∧ s<k-(s-1))]
  omega

lemma nextMid {k s : ℕ} (p : 2≤s) (h : 2*s<k) :
    bump (bump (bump (bump (mid k s) (k-s)) s) (k-s)) s=mid k (s-1) := by
  obtain ⟨r,l,r',l'⟩ := sides p h
  funext j
  by_cases a : j=k-s
  · subst j
    simp only [bump,ite_true,ite_eq_right (by omega : k-s≠s)]
    omega
  by_cases b : j=s
  · subst j
    simp only [bump,ite_true,ite_eq_right (by omega : s≠k-s)]
    omega
  have e : (s<j ∧ j<k-s) ↔ (s-1<j ∧ j<k-(s-1)) := by omega
  simp [bump,a,b,mid,e]

def Interior (k n t : ℕ) := ∀ i : ℕ, n≤i → i<t → 0<val i ∧ val i<k

lemma empty (n k : ℕ) : Interior k n n := fun _ a b => (b.not_ge a).elim

lemma chain {k n i t : ℕ} (u : Interior k n i) (v : Interior k i t) : Interior k n t := by
  intro j a b
  exact (lt_or_ge j i).elim (u j a) (fun e => v j e b)

lemma cons {n k t x : ℕ} {f : Counts} (c : Here n x f) (p : 0<x) (q : x<k)
    (u : Interior k (n+1) t) : Interior k n t := by
  intro i l h
  rcases l.eq_or_lt with e|e
  · rw [← e,c.1];exact ⟨p,q⟩
  · exact u i e h

lemma stepPair {n k s : ℕ} (p : 2≤s) (h : 2*s<k)
    (c : Here n (k-s) (mid k s)) :
    Here (n+4) (k-(s-1)) (mid k (s-1)) ∧ Interior k n (n+4) := by
  obtain ⟨r,l,_⟩ := sides p h
  have v := c.move (y:=s) (by omega)
  have w := v.move (y:=k-s) (by rw [bump,ite_eq_right (by omega : s≠k-s)];omega)
  have x := w.move (y:=s) (by simp only [bump,ite_eq_right (by omega : k-s≠s),ite_true];omega)
  have y := x.move (y:=k-(s-1)) (by
    simp only [bump,ite_eq_right (by omega : s≠k-s),ite_true];omega)
  rw [nextMid p h] at y
  refine ⟨y,?_⟩
  exact cons c (by omega) (by omega) (cons v (by omega) (by omega)
    (cons w (by omega) (by omega) (cons x (by omega) (by omega) (empty _ _))))

theorem sweep {n k s : ℕ} (p : 1≤s) (h : 2*s<k) (c : Here n (k-s) (mid k s)) :
    Here (n+4*(s-1)) (k-1) (mid k 1) ∧ Interior k n (n+4*(s-1)) := by
  induction s, p using Nat.le_induction generalizing n with
  | base => exact ⟨c,empty n k⟩
  | succ s p ih =>
    obtain ⟨u,v⟩ := stepPair (by omega : 2≤s+1) h c
    obtain ⟨w,r⟩ := ih (by omega) u
    rw [show n+4*(s+1-1)=n+4+4*(s-1) by omega]
    exact ⟨w,chain v r⟩

lemma afterZero {k n : ℕ} (h : 3≤k) (c : Here n k (freq k)) :
    val (n+1)=0 ∧ Here (n+2) ((k+1)/2) (start k) := by
  have u := c.move (y:=0) (by rw [unseen (by omega : 2≤k) le_rfl])
  exact ⟨u.1,u.move (by rw [bump,ite_eq_right (by omega : 0≠k),fzero])⟩

lemma evenMid {k m : ℕ} (h : 3≤k) (e : k=2*m) :
    bump (bump (bump (start k) m) m) m=mid k (m-1) := by
  funext j
  by_cases a : j=m
  · subst j
    have d := inner (k:=k) (by omega : 2≤m) (by omega)
    have v := inner (k:=k+1) (by omega : 2≤m) (by omega)
    rw [ite_eq_left (by omega : k≤2*m)] at d
    rw [ite_eq_right (by omega : ¬ k+1≤2*m)] at v
    simp only [bump,ite_true,mid,started (by omega : 0<m) (by omega : m<k)]
    rw [ite_eq_left (by omega : m-1<m ∧ m<k-(m-1))]
    omega
  · simp [bump,a,mid,show ¬(m-1<j ∧ j<k-(m-1)) by omega]

def pause (k : ℕ) := if k%2=0 then 3 else 0

lemma openWave {k n : ℕ} (h : 3≤k) (c : Here n ((k+1)/2) (start k)) :
    Here (n+pause k) (k-(k-1)/2) (mid k ((k-1)/2)) ∧ Interior k n (n+pause k) := by
  by_cases b : k%2=0
  · let m := k/2
    have e : k=2*m := by unfold m;omega
    rw [pause,ite_eq_left b,show (k-1)/2=m-1 by omega,show k-(m-1)=m+1 by omega]
    rw [show (k+1)/2=m by omega] at c
    have d := inner (k:=k) (by omega : 2≤m) (by omega)
    rw [ite_eq_left (by omega : k≤2*m)] at d
    have u : start k m=2*m-1 := by rw [started (by omega) (by omega)];omega
    have x := c.move (y:=m) (by omega)
    have y := x.move (y:=m) (by simp only [bump,ite_true];omega)
    have z := y.move (y:=m+1) (by simp only [bump,ite_true];omega)
    rw [evenMid h e] at z
    refine ⟨z,cons c (by omega) (by omega) (cons x (by omega) (by omega)
      (cons y (by omega) (by omega) (empty _ _)))⟩
  · have v : mid k ((k-1)/2)=start k := by
      funext j
      exact ite_eq_right (by omega : ¬((k-1)/2<j ∧ j<k-(k-1)/2))
    rw [pause,ite_eq_right b,add_zero,v,show k-(k-1)/2=(k+1)/2 by omega]
    exact ⟨c,empty _ _⟩

lemma closeMid {k : ℕ} (h : 3≤k) :
    bump (bump (bump (bump (mid k 1) (k-1)) 1) k) 1=freq (k+1) := by
  funext j
  by_cases a : j=1
  · subst j
    simp [bump,mid,start,fone,show 1≠k-1 by omega,show 1≠k by omega]
    omega
  by_cases b : j=k-1
  · subst j
    have x := edge h (by omega : k-1+1=k)
    have y := inner (k:=k+1) (by omega : 2≤k-1) (by omega)
    rw [ite_eq_left (by omega : k+1≤2*(k-1))] at y
    simp [bump,mid,start,a,show k-1≠0 by omega,show k-1≠k by omega]
    omega
  by_cases c : j=k
  · subst j
    have e := edge (by omega : 3≤k+1) (rfl : k+1=k+1)
    simp [bump,mid,start,a,b,show k≠0 by omega,show ¬k<k-1 by omega,unseen (by omega : 2≤k) le_rfl,e]
  by_cases z : j=0
  · simp [z,bump,mid,start,show 0≠k by omega,show 0≠k-1 by omega,fzero]
  by_cases l : j<k
  · simp [bump,a,b,c,mid,show 1<j by omega,show j<k-1 by omega]
  · simp [bump,a,b,c,z,mid,start,show ¬j<k-1 by omega,unseen (by omega : 2≤k) (by omega : k≤j),
      unseen (by omega : 2≤k+1) (by omega : k+1≤j)]

lemma ending {n k : ℕ} (h : 3≤k) (c : Here n (k-1) (mid k 1)) :
    Here (n+4) (k+1) (freq (k+1)) ∧ Interior k n (n+2) ∧ val (n+2)=k ∧ val (n+3)=1 := by
  have d : mid k 1 (k-1)=2 := by
    simp [mid,started (by omega : 0<k-1) (by omega : k-1<k),edge h (by omega : k-1+1=k)]
  have b : mid k 1 1=2*k := by
    simp [mid,started (by omega : 0<1) (by omega : 1<k),fone]
  have u : mid k 1 k=1 := by
    simp [mid,show ¬k<k-1 by omega,start,bump,show k≠0 by omega,unseen (by omega : 2≤k) le_rfl]
  have v := c.move (y:=1) (by omega)
  have w := v.move (y:=k) (by simp [bump,show 1≠k-1 by omega];omega)
  have x := w.move (y:=1) (by simp [bump,show k≠1 by omega,show k≠k-1 by omega,u])
  have y := x.move (y:=k+1) (by simp [bump,show 1≠k by omega,show 1≠k-1 by omega];omega)
  rw [closeMid h] at y
  exact ⟨y,cons c (by omega) (by omega) (cons v (by omega) (by omega) (empty _ _)),w.1,x.1⟩

def pos (k : ℕ) := k*k+3-k/2

lemma position (k : ℕ) (p : 3≤k) :
    pos (k+1) = pos k + 2 + pause k + 4*((k-1)/2-1)+4 := by
  unfold pos pause
  rw [show (k+1)*(k+1)=k*k+2*k+1 by ring]
  have u : k≤k*k := by nlinarith
  by_cases h : k%2=0
  · rw [ite_eq_left h];omega
  · rw [ite_eq_right h];omega

theorem block {k : ℕ} (h : 3≤k) (c : Here (pos k) k (freq k)) :
    Here (pos (k+1)) (k+1) (freq (k+1)) ∧ val (pos k+1)=0 ∧
    Interior k (pos k+2) (pos (k+1)-2) ∧ val (pos (k+1)-2)=k ∧ val (pos (k+1)-1)=1 := by
  obtain ⟨z,b⟩ := afterZero h c
  obtain ⟨d,f⟩ := openWave h b
  obtain ⟨u,v⟩ := sweep (by omega : 1≤(k-1)/2) (by omega : 2*((k-1)/2)<k) d
  obtain ⟨e,w,r,l⟩ := ending h u
  rw [position k h]
  exact ⟨e,z,chain f (chain v w),r,l⟩

lemma seed : Here 6 2 (freq 2) := by
  refine ⟨rfl,?_⟩
  have u : hits 6=bump (bump (bump (bump (bump (bump (fun _ => 0) 1) 0) 0) 1) 1) 1 := rfl
  rw [u]
  funext j
  by_cases z : j=0
  · subst j;rfl
  by_cases o : j=1
  · subst j;rfl
  simp [bump,z,o,unseen (by omega : 2≤2) (by omega : 2≤j)]

lemma base : Here (pos 3) 3 (freq 3) := by
  have x := seed.move (y:=0) (by rfl)
  have y := x.move (y:=1) (by rfl)
  have z := y.move (y:=2) (by rfl)
  have u := z.move (y:=1) (by rfl)
  have v := u.move (y:=3) (by rfl)
  have b : bump (bump (bump (bump (bump (freq 2) 2) 0) 1) 2) 1=freq 3 := by
    funext j
    by_cases z : j=0
    · subst j;rfl
    by_cases o : j=1
    · subst j;rfl
    by_cases t : j=2
    · subst j;rfl
    simp [bump,z,o,t,unseen (by omega : 2≤2) (by omega : 2≤j),
      unseen (by omega : 2≤3) (by omega : 3≤j)]
  rw [b] at v
  exact v

theorem record {k : ℕ} (h : 2≤k) : Here (pos k) k (freq k) := by
  rcases h.eq_or_lt with e|e
  · subst k;exact seed
  have t : 3≤k := e
  clear h e
  induction k, t using Nat.le_induction with
  | base => exact base
  | succ k p ih => exact (block p ih).1

#print axioms recurrence
#print axioms block
#print axioms record

lemma earlier {i n : ℕ} (h : i<n) : 0<hits n (val i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change 0<bump (hits n) (val n) (val i)
    by_cases e : val i=val n
    · simp [bump,e]
    · rw [bump,ite_eq_right e]
      exact ih (by have t : i≠n := fun g => e (congrArg val g);omega)

lemma earliest {i n : ℕ} (d : val i=val n) (p : hits n (val n)=0) : n≤i := by
  by_contra! u
  have v := earlier u
  rw [d,p] at v
  omega

def firstTime (k : ℕ) := if k=0 then 1 else if k=1 then 0 else pos k

theorem first (k : ℕ) : val (firstTime k)=k ∧ hits (firstTime k) k=0 := by
  by_cases z : k=0
  · subst k;exact ⟨rfl,rfl⟩
  by_cases o : k=1
  · subst k;exact ⟨rfl,rfl⟩
  have p : 2≤k := by omega
  rw [firstTime,ite_eq_right z,ite_eq_right o,(record p).2,unseen p le_rfl]
  exact ⟨(record p).1,rfl⟩

theorem floorIndex {n k : ℕ} (e : val n=k) (h : 2≤k) : pos k≤n := by
  obtain ⟨x,y⟩ := first k
  have g := earliest (e.trans x.symm) (by rw [x,y])
  rwa [firstTime,ite_eq_right (by omega : k≠0),ite_eq_right (by omega : k≠1)] at g

theorem zeroPoint (n : ℕ) : val (n+1)=0 ↔ n=firstTime (val n) := by
  change (hits n (val n)+1)/2=0 ↔ _
  obtain ⟨x,y⟩ := first (val n)
  constructor
  · intro e
    exact le_antisymm (earliest x (by omega)) (earliest x.symm (by rw [x,y]))
  · intro h
    rw [← h] at y
    omega

theorem zeros (n : ℕ) : a n=0 ↔ n=2 ∨ n=3 ∨ ∃ k : ℕ, 2≤k ∧ n=pos k+2 := by
  constructor
  · intro d
    have p : 2≤n := by
      by_contra! e
      have v : val 0=1 := rfl
      rw [a,show n-1=0 by omega,v] at d
      omega
    rw [a,show n-1=n-2+1 by omega,zeroPoint] at d
    unfold firstTime at d
    by_cases z : val (n-2)=0
    · rw [ite_eq_left z] at d;omega
    rw [ite_eq_right z] at d
    by_cases u : val (n-2)=1
    · rw [ite_eq_left u] at d;omega
    rw [ite_eq_right u] at d
    exact Or.inr (Or.inr ⟨val (n-2),by omega,by omega⟩)
  · rintro (rfl|rfl|⟨k,h,rfl⟩)
    · rfl
    · rfl
    · change val (pos k+1)=0
      rw [zeroPoint,(record h).1,firstTime,ite_eq_right (by omega : k≠0),ite_eq_right (by omega : k≠1)]

lemma returnLate {n k : ℕ} (p : 3≤k) (x : val n=k) (l : pos k<n) : k*k≤n+1 := by
  obtain ⟨_,z,u,_⟩ := block p (record (by omega))
  have b : pos (k+1)-2≤n := by
    by_contra! g
    have d : pos k+2≤n := by
      by_contra! ne
      rw [show n=pos k+1 by omega,z] at x
      omega
    have v := (u n d g).2
    omega
  unfold pos at b
  rw [show (k+1)*(k+1)=k*k+2*k+1 by ring] at b
  omega

theorem exceptions (n : ℕ) (p : 0<n) :
    Nat.sqrt n<a n ↔ ∃ k : ℕ, 10≤k ∧ n=pos k+1 := by
  rw [Nat.sqrt_lt]
  constructor
  · intro v
    let k := a n
    have e : val (n-1)=k := rfl
    change n<k*k at v
    have u : 2≤k := by
      by_contra! g
      have j := Nat.mul_le_mul (show k≤1 by omega) (show k≤1 by omega)
      omega
    have l := floorIndex e u
    have t : 10≤k := by unfold pos at l;omega
    refine ⟨k,t,?_⟩
    by_contra ne
    have r := returnLate (by omega : 3≤k) e (by omega)
    omega
  · rintro ⟨k,h,rfl⟩
    rw [a,Nat.add_sub_cancel,(record (by omega : 2≤k)).1,pos]
    have j := Nat.le_mul_self k
    omega

theorem ceiling (n : ℕ) : a n≤Nat.sqrt (n-1)+1 := by
  let k := a n
  change k≤Nat.sqrt (n-1)+1
  by_cases b : k<2
  · omega
  have l := floorIndex (n:=n-1) (k:=k) rfl (by omega)
  have r : (k-1)*(k-1)≤n-1 := by
    unfold pos at l
    have e : (k-1)*(k-1)+2*k=k*k+1 := by
      have u : k-1+1=k := by omega
      nlinarith
    omega
  have v := Nat.le_sqrt.mpr r
  omega

theorem sloane (j : ℕ) : pos (11+j)+1=(j*j+j/2)+21*j+120 := by
  unfold pos
  rw [show (11+j)*(11+j)=j*j+22*j+121 by ring]
  omega

#print axioms first
#print axioms zeros
#print axioms exceptions
#print axioms ceiling
#print axioms sloane

theorem firstRecord {k : ℕ} (p : 2≤k) :
    a (pos k+1)=k ∧ ∀ i : ℕ, 0<i → i<pos k+1 → a i<k := by
  refine ⟨(record p).1,?_⟩
  intro i h l
  by_contra! u
  unfold a at u
  have v := earlier (show i-1<pos k by omega)
  rw [(record p).2,unseen p u] at v
  omega

theorem exceptionalValue {k : ℕ} (p : 10≤k) :
    a (pos k+1)=k ∧ Nat.sqrt (pos k+1)+1=k ∧ Nat.sqrt (pos k)+1=k := by
  have h := (firstRecord (by omega : 2≤k)).1
  have e := (exceptions (pos k+1) (by omega)).mpr ⟨k,p,rfl⟩
  have v := ceiling (pos k+1)
  rw [Nat.add_sub_cancel] at v
  have u := Nat.sqrt_le_sqrt (show pos k ≤ pos k+1 by omega)
  exact ⟨h,by omega,by omega⟩

#print axioms firstRecord
#print axioms exceptionalValue

end HalfVisits
end
