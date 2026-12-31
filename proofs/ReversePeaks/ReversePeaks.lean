/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A272727 and A272728. Count agreements with the reversal of each
  prefix. The first large value forces a descending run of exact length.
  The proof works with pairs of reflected indices throughout.
-/
module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace ReversePeaks
open Finset

def same (f : ℕ → ℕ) (n i : ℕ) : ℕ := if f i=f (n-1-i) then 1 else 0
def total (f : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, same f n i

def orig (n : ℕ) : ℕ := total (fun i => if _h : i<n then orig i else 0) n
termination_by n

theorem original (n : ℕ) : orig n = total orig n := by
  rw [orig,total,total]
  apply sum_congr rfl
  intro i hi
  have u := mem_range.mp hi
  rw [same,same,dite_eq_left u,dite_eq_left (by omega : n-1-i<n)]

lemma paired (f : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ range (2*n), f j = ∑ i ∈ range n, (f (2*i)+f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ _ (2*n),ih,
      sum_range_succ,add_assoc]

theorem odd (n : ℕ) : 0<orig (2*n+1) := by
  have e : same orig (2*n+1) n=1 := by rw [same,show 2*n+1-1-n=n by omega,ite_eq_left rfl]
  rw [original,total]
  have u : same orig (2*n+1) n ≤ ∑ i ∈ range (2*n+1), same orig (2*n+1) i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  omega

theorem evenZero (n : ℕ) : orig (2*n)=0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [original,total,paired]
    apply sum_eq_zero
    intro i hi
    have h := mem_range.mp hi
    have p := odd i
    have q := odd (n-1-i)
    rw [same,same,show 2*n-1-2*i=2*(n-1-i)+1 by omega,
      show 2*n-1-(2*i+1)=2*(n-1-i) by omega,ih i h,ih _ (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),zero_add]

def b (i : ℕ) := orig (2*i+1)
def height (n : ℕ) := b n - (n+1)
def matchesAt (n : ℕ) := (range n).filter fun i => b i=b (n-1-i)

theorem reduceOdd (n : ℕ) : b n=n+1+#(matchesAt n) := by
  rw [b,original,total,sum_range_succ,paired]
  have h (i : ℕ) (hi : i∈range n) :
      same orig (2*n+1) (2*i)+same orig (2*n+1) (2*i+1) =
        1+if b i=b (n-1-i) then 1 else 0 := by
    have p := mem_range.mp hi
    rw [same,same,show 2*n+1-1-2*i=2*(n-i) by omega,evenZero,evenZero,ite_eq_left rfl,
      show 2*n+1-1-(2*i+1)=2*(n-1-i)+1 by omega]
    rfl
  have e : same orig (2*n+1) (2*n)=1 := by
    rw [same,show 2*n+1-1-2*n=2*0 by omega,evenZero,evenZero,ite_eq_left rfl]
  rw [sum_congr rfl h,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_one,e,
    matchesAt,card_filter]
  omega

theorem rise (n : ℕ) : height n = #(matchesAt n) := by
  rw [height,reduceOdd];omega

theorem decomposition (n : ℕ) : b n=n+1+height n := by rw [rise,reduceOdd]

#print axioms original
#print axioms evenZero
#print axioms reduceOdd

def Wave (k t : ℕ) := (∀ i<t, height i<k) ∧ ∀ d≤k, height (t+d)=k-d

lemma tight {k t n : ℕ} (w : Wave k t) (p : n<2*t+k+1) {x y : ℕ}
    (s : x+y+1=n) (e : b x=b y) : y<x+k := by
  by_contra! h
  have v := w.1 x (by omega)
  rw [decomposition x,decomposition y] at e
  omega

theorem before {k t : ℕ} (w : Wave k t) (n : ℕ) (p : n<2*t+k+1) : height n<k+1 := by
  rw [rise]
  let lo := (n+1-k)/2
  have u : matchesAt n ⊆ Ico lo (lo+k) := by
    intro x hx
    obtain ⟨r,e⟩ := mem_filter.mp hx
    have l := mem_range.mp r
    have a := tight w p (by omega : x+(n-1-x)+1=n) e
    have v := tight w p (by omega : (n-1-x)+x+1=n) e.symm
    rw [mem_Ico]
    unfold lo
    omega
  have e := card_le_card u
  rw [Nat.card_Ico] at e
  omega

lemma inRun {k t : ℕ} (w : Wave k t) {x : ℕ} (l : t≤x) (u : x≤t+k) :
    b x=t+k+1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [decomposition,w.2 d (by omega)]
  omega

lemma inside {k t d x y : ℕ} (w : Wave k t) (hd : d≤k+1)
    (s : x+y+1=2*t+k+1+d) (e : b x=b y) : t+d≤x := by
  by_contra! h
  have v := decomposition y
  by_cases a : x<t
  · have g := w.1 x a
    have u := decomposition x
    omega
  · have q := inRun w (by omega : t≤x) (by omega)
    omega

lemma exactInterval {k t : ℕ} (w : Wave k t) (d : ℕ) (hd : d≤k+1) :
    matchesAt (2*t+k+1+d)=Ico (t+d) (t+k+1) := by
  ext x
  let n := 2*t+k+1+d
  rw [matchesAt,mem_filter,mem_range,mem_Ico]
  constructor
  · rintro ⟨l,e⟩
    have u := inside w hd (by unfold n;omega : x+(n-1-x)+1=2*t+k+1+d) e
    have v := inside w hd (by unfold n;omega : n-1-x+x+1=2*t+k+1+d) e.symm
    unfold n at *
    omega
  · rintro ⟨l,u⟩
    exact ⟨by omega,(inRun w (by omega) (by omega)).trans (inRun w (by omega) (by omega)).symm⟩

theorem next {k t : ℕ} (w : Wave k t) : Wave (k+1) (2*t+k+1) := by
  refine ⟨before w,?_⟩
  intro d h
  rw [rise,exactInterval w d h,Nat.card_Ico]
  omega

def peak : ℕ → ℕ
  | 0 => 0
  | k+1 => 2*peak k+k+1

theorem wave (k : ℕ) : Wave k (peak k) := by
  induction k with
  | zero =>
    rw [peak]
    refine ⟨fun _ h => (Nat.not_lt_zero _ h).elim,?_⟩
    intro d h
    rw [show d=0 by omega,rise]
    simp [matchesAt]
  | succ k ih => exact next ih

theorem closed (k : ℕ) : peak k+k+2=2^(k+1) := by
  induction k with
  | zero => rw [peak];norm_num
  | succ k ih =>
    rw [peak,pow_succ _ (k+1),← ih]
    omega

def H (n : ℕ) := orig (2*n-1)-n
theorem index (n : ℕ) : H (n+1)=height n := by
  rw [H,show 2*(n+1)-1=2*n+1 by omega]
  rfl

theorem descending (k d : ℕ) (h : d≤k) :
    H (2^(k+1)-(k+1)+d)=k-d := by
  have u := closed k
  rw [show (2:ℕ)^(k+1)-(k+1)+d=peak k+d+1 by omega,index]
  exact (wave k).2 _ h

theorem first (k : ℕ) (p : 0<k) :
    H (2^k-k)=k-1 ∧ ∀ n, 0<n → n<2^k-k → H n<k-1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have e := closed j
  rw [show (2:ℕ)^(j+1)-(j+1)=peak j+1 by omega,index,show j.succ-1=j by omega]
  constructor
  · exact (wave j).2 0 (Nat.zero_le _)
  · intro n pos lo
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [index]
    exact (wave j).1 i (by omega)

#print axioms wave
#print axioms closed
#print axioms descending
#print axioms first

end ReversePeaks
end
