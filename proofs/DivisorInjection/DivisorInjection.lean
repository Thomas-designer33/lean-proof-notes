/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A direct answer to Barry R. Smith's question of January 18, 2016.
  https://math.stackexchange.com/questions/1617539
  https://oeis.org/A257010 and https://oeis.org/A257007
  We count divisors themselves, without passing to quadratic forms.
-/
module
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace DivisorInjection
open Finset
abbrev Pair := Σ _ : ℕ, ℕ
variable {n s d e k g : ℕ}

def N (n s : ℕ) := s*(n+s)+1
def M (n k : ℕ) := k*(n-k)-1
def congruent (n s : ℕ) := (N n s).divisors.filter (fun d => s ∣ d-1)
def small (n k : ℕ) := (M n k).divisors.filter (· < k)
def right (n : ℕ) : Finset Pair :=
  (Ico 1 n).sigma fun s => ((congruent n s).erase 1).erase (N n s)
def left (n : ℕ) : Finset Pair := (Ico 1 n).sigma (small n)

theorem right_count (n : ℕ) : (right n).card =
    ∑ s ∈ Ico 1 n, ((congruent n s).card-2) := by
  rw [right,card_sigma]
  refine sum_congr rfl fun s hs => ?_
  have sp := (mem_Ico.mp hs).1
  have a : 1 ∈ congruent n s := by simp [congruent,N]
  have b : N n s ∈ (congruent n s).erase 1 := by
    have hp : 0<s*(n+s) := Nat.mul_pos sp (by omega)
    simp [congruent,N,hp.ne']
  rw [card_erase_of_mem b,card_erase_of_mem a]
  omega

theorem middle (hd : d ∈ ((congruent n s).erase 1).erase (N n s)) :
    s<d ∧ s<N n s/d ∧ d*(N n s/d)=s*(n+s)+1 ∧ s ∣ d-1 := by
  simp only [mem_erase,congruent,mem_filter,Nat.mem_divisors] at hd
  obtain ⟨hn,ho,⟨hdv,hp⟩,hsd⟩ := hd
  have dp := Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hp)
  have dl := Nat.le_of_dvd (by omega) hdv
  let e := N n s/d
  have eq : d*e = N n s := Nat.mul_div_cancel' hdv
  have ep : 1<e := by
    by_contra! z
    have := Nat.mul_le_mul_left d z
    rw [mul_one,eq] at this
    omega
  refine ⟨by have := Nat.le_of_dvd (by omega : 0<d-1) hsd; omega,?_,eq,hsd⟩
  obtain ⟨r,hr⟩ := hsd
  have E : s*(r*e)+e = s*(n+s)+1 := by
    rw [← mul_assoc,← hr]
    have w : d = d-1+1 := by omega
    rw [w] at eq
    simpa only [add_mul,one_mul,N] using eq
  have lt : r*e < n+s := Nat.lt_of_mul_lt_mul_left (by omega : s*(r*e)<s*(n+s))
  have u := Nat.mul_le_mul_left s lt
  change s<e
  rw [Nat.mul_succ] at u
  omega

theorem large (hs : 1≤s) (hd : s<d) (he : s<e) (eq : d*e = s*(n+s)+1) :
    d<n+s := by
  by_contra! v
  have h := Nat.mul_le_mul v he
  nlinarith

theorem M_pos (hn : 3≤n) (hk : 1≤k) (kn : k<n) : 1<k*(n-k) := by
  have hl : 1≤n-k := by omega
  have w : k+(n-k)=n := by omega
  nlinarith [Nat.mul_le_mul_left (n-k) hk]

theorem left_mem (hn : 3≤n) : (⟨k,g⟩ : Pair) ∈ left n ↔
    1≤k ∧ k<n ∧ g<k ∧ g ∣ M n k := by
  simp only [left,small,mem_sigma,mem_Ico,mem_filter,Nat.mem_divisors]
  constructor
  · tauto
  · rintro ⟨hk,kn,gk,hg⟩
    have := M_pos hn hk kn
    exact ⟨⟨hk,kn⟩,⟨hg,by unfold M; omega⟩,gk⟩

def send (n : ℕ) (x : Pair) : Pair :=
  let k := n+x.1-x.2
  ⟨k,k+x.1-N n x.1/x.2⟩

def recover (n : ℕ) (x : Pair) : Pair :=
  let d := M n x.1/x.2
  ⟨d-(n-x.1),d⟩

/-- The transformed factorization. -/
theorem product (hn : 3≤n) (hs : 1≤s) (hd : s<d) (he : s<e)
    (eq : d*e = s*(n+s)+1) (h : k+d=n+s) :
    k<n ∧ 1≤k ∧ k+s-e<k ∧ d*(k+s-e) = M n k := by
  have hk : 1≤k := by have := large hs hd he eq; omega
  have kn : k<n := by omega
  have hl : n-k+s=d := by omega
  have hp := M_pos hn hk kn
  have w : k*(n-k)+d*e = d*(k+s)+1 := by
    rw [eq]
    nlinarith only [congrArg (· * s) h,congrArg (· * k) hl]
  have le : e ≤ k+s := by
    by_contra! z
    have := Nat.mul_le_mul_left d (le_of_lt z)
    omega
  refine ⟨kn,hk,by omega,?_⟩
  rw [Nat.mul_sub]
  unfold M
  omega

abbrev outside (n : ℕ) (x : Pair) :=
  (x.1=n-1 ∧ x.2=n-2) ∨ (3≤x.1 ∧ x.1+2≤n ∧ x.2=1)

theorem avoid (hn : 3≤n) (hs : 1≤s) (hd : s<d) (cong : s ∣ d-1)
    (hk : k+d=n+s) (eq : d*g=M n k) : ¬ outside n ⟨k,g⟩ := by
  change ¬ ((k=n-1 ∧ g=n-2) ∨ (3≤k ∧ k+2≤n ∧ g=1))
  unfold M at eq
  rintro (⟨h,u⟩ | ⟨a,b,rfl⟩)
  · rw [show n-k=1 by omega,mul_one] at eq
    have l := Nat.mul_le_mul_right g (show 2≤d by omega)
    omega
  · rw [mul_one] at eq
    have u := Nat.mul_le_mul_right (n-k) a
    have v : s ∣ (n-k)-1 := by
      rw [show (n-k)-1=d-1-s by omega]
      exact Nat.dvd_sub cong (dvd_refl _)
    have t := Nat.le_of_dvd (by omega : 0<(n-k)-1) v
    omega

theorem image_rule (hn : 3≤n) {x : Pair} (hx : x ∈ right n) :
    send n x ∈ left n ∧ recover n (send n x)=x ∧ ¬outside n (send n x) := by
  rcases x with ⟨s,d⟩
  obtain ⟨i,m⟩ := mem_sigma.mp hx
  have hs := (mem_Ico.mp i).1
  obtain ⟨hd,he,eq,cong⟩ := middle m
  let k := n+s-d
  let g := k+s-N n s/d
  have hk : k+d=n+s := Nat.sub_add_cancel (large hs hd he eq).le
  obtain ⟨kn,kp,gl,t⟩ := product hn hs hd he eq hk
  have p := M_pos hn kp kn
  have gp : 0<g := by
    change d*g=M n k at t
    unfold M at t
    by_contra! z
    rw [show g=0 by omega,mul_zero] at t
    omega
  change (⟨k,g⟩ : Pair) ∈ left n ∧ recover n ⟨k,g⟩ = _ ∧ ¬outside n ⟨k,g⟩
  refine ⟨(left_mem hn).mpr ⟨kp,kn,gl,⟨d,by rw [mul_comm]; exact t.symm⟩⟩,
    ?_,avoid hn hs hd cong hk t⟩
  have w : M n k/g=d := by rw [← t]; exact Nat.mul_div_cancel d gp
  simp only [recover,w,show d-(n-k)=s by omega]

theorem omitted (hn : 3≤n) :
    1+(n-4) ≤ ((left n).filter (outside n)).card := by
  let u : Pair := ⟨n-1,n-2⟩
  let T := (left n).filter (outside n)
  have hu : u ∈ T := by
    refine mem_filter.mpr ⟨(left_mem hn).mpr ⟨by omega,by omega,by omega,?_⟩,.inl ⟨rfl,rfl⟩⟩
    rw [M,show n-(n-1)=1 by omega,mul_one,show n-1-1=n-2 by omega]
  have t : (Ico 3 (n-1)).card ≤ (T.erase u).card := by
    refine card_le_card_of_injOn (fun i => ⟨i,1⟩) ?_ ?_
    · intro i hi
      obtain ⟨a,b⟩ := mem_Ico.mp hi
      have ne : (⟨i,1⟩ : Pair) ≠ u := fun e =>
        (ne_of_lt b) (congrArg Sigma.fst e)
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨(left_mem hn).mpr
        ⟨by omega,by omega,by omega,one_dvd _⟩,.inr ⟨a,by dsimp; omega,rfl⟩⟩⟩
    · exact fun _ _ _ _ e => congrArg Sigma.fst e
  rw [Nat.card_Ico,card_erase_of_mem hu] at t
  have l := card_pos.mpr ⟨_,hu⟩
  change 1+(n-4) ≤ T.card
  omega

/-- The congruence sum misses at least the terminal pair and one further
    divisor 1 for every index between 3 and n-2. -/
theorem gap (n : ℕ) (hn : 3≤n) :
    (∑ s ∈ Ico 1 n, ((congruent n s).card-2)) + (1+(n-4)) ≤
      ∑ k ∈ Ico 1 n, (small n k).card := by
  have t : (right n).card ≤ ((left n).filter fun x => ¬outside n x).card := by
    refine card_le_card_of_injOn (send n) ?_ ?_
    · intro x hx
      obtain ⟨m,_,u⟩ := image_rule hn hx
      exact mem_filter.mpr ⟨m,u⟩
    · intro x hx y hy e
      rw [← (image_rule hn hx).2.1,← (image_rule hn hy).2.1,e]
  have w := card_filter_add_card_filter_not (outside n) (s:=left n)
  have l := omitted hn
  rw [right_count] at t
  have z : (left n).card = ∑ k ∈ Ico 1 n, (small n k).card := by rw [left,card_sigma]
  omega

theorem Smith (n : ℕ) (hn : 3≤n) :
    (∑ s ∈ Ico 1 n, ((congruent n s).card-2)) < ∑ k ∈ Ico 1 n, (small n k).card := by
  have := gap n hn
  omega

#print axioms image_rule
#print axioms omitted
#print axioms gap
#print axioms Smith
end DivisorInjection

