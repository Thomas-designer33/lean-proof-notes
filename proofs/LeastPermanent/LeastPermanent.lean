/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The lower permanent of a Hessenberg--Toeplitz array.
  Stefano Spezia, OEIS A403329. Recurrence conjectured by Fatih Sik.
  https://oeis.org/A403329
-/
module
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace LeastPerm
open Finset Matrix
abbrev Seq := ℕ → ℕ
variable {m n s : ℕ} {f g w p : Seq}

def array (s : ℕ) (f g : Seq) (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j =>
    if i.val=0 then g j.val else
    if i.val=j.val+1 then s else if i.val≤j.val then f (j.val-i.val) else 0

def P (s : ℕ) (f : Seq) (n : ℕ) := (array s f f n).permanent

@[simp] theorem start (s : ℕ) (f : Seq) : P s f 0=1 :=
  Matrix.permanent_isEmpty

def cut (A : Matrix (Fin (n+1)) (Fin (n+1)) ℕ) (k : Fin (n+1)) :=
  A.submatrix (fun i : Fin n => Equiv.swap 0 k i.succ) Fin.succ

theorem column (A : Matrix (Fin (n+1)) (Fin (n+1)) ℕ) :
    A.permanent = ∑ k, A k 0 * (cut A k).permanent := by
  rw [Matrix.permanent, univ_perm_fin_succ, ← univ_product_univ]
  simp only [sum_map, Equiv.toEmbedding_apply, sum_product, Matrix.permanent,
    Finset.mul_sum, Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, cut, Matrix.submatrix_apply]

theorem cutTop (s : ℕ) (f g : Seq) (n : ℕ) :
    cut (array s f g (n+1)) 0 = array s f f n := by
  ext i j
  simp only [cut,submatrix_apply,Equiv.swap_self,Equiv.refl_apply,array,of_apply,
    Fin.val_succ,Nat.succ_ne_zero,ite_false,Nat.add_right_cancel_iff,
    Nat.add_le_add_iff_right,Nat.add_sub_add_right]
  by_cases h : i.val=0
  · simp [h]
  · rw [ite_eq_right h]

theorem cutNext (s : ℕ) (f g : Seq) (n : ℕ) :
    cut (array s f g (n+2)) (Fin.succ 0) =
      array s f (fun i => g (i+1)) (n+1) := by
  ext i j
  by_cases h : i=0
  · subst i
    simp [cut,array]
  have hn : i.val≠0 := fun e => h (Fin.ext e)
  simp only [cut,submatrix_apply,Equiv.swap_apply_def,Fin.succ_ne_zero,Fin.succ_inj,h,
    ite_false,array,of_apply,Fin.val_succ,Nat.succ_ne_zero,Nat.add_right_cancel_iff,
    Nat.add_le_add_iff_right,Nat.add_sub_add_right,hn]

theorem split (s : ℕ) (f g : Seq) (n : ℕ) :
    (array s f g (n+2)).permanent = g 0 * P s f (n+1) +
      s * (array s f (fun i => g (i+1)) (n+1)).permanent := by
  rw [column,Fin.sum_univ_succ,Fin.sum_univ_succ,cutTop,cutNext]
  have low (j : Fin n) : array s f g (n+2) j.succ.succ 0=0 := by simp [array]
  simp only [low,zero_mul,sum_const_zero,add_zero]
  simp [P,array]

def W (s : ℕ) (g : Seq) (i : ℕ) := s^i * g i

theorem first (s : ℕ) (f g : Seq) (n : ℕ) :
    (array s f g (n+1)).permanent =
      ∑ i ∈ range (n+1), W s g i * P s f (n-i) := by
  induction n generalizing g with
  | zero => simp [Matrix.permanent_unique,array,W]
  | succ n ih =>
    rw [split,ih,sum_range_succ' (fun i => W s g i * P s f (n+1-i))]
    rw [add_comm,Finset.mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      simp only [W,Nat.add_sub_add_right,pow_succ]
      ring
    · simp [W]

def Renewal (w p : Seq) : Prop :=
  p 0=1 ∧ ∀ n, p (n+1)=∑ i ∈ range (n+1), w i*p (n-i)

theorem renew (s : ℕ) (f : Seq) : Renewal (W s f) (P s f) :=
  ⟨start s f, first s f f⟩

variable {v q : Seq}

theorem Renewal.grows (h : Renewal w p) (one : 1≤w 0) : Monotone p := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [h.2 n, sum_range_succ',Nat.sub_zero]
  exact le_add_left (Nat.le_mul_of_pos_left (p n) one)

theorem partials (h : ∀ k≤n, ∑ i ∈ range k, w i ≤ ∑ i ∈ range k, v i)
    (g : Seq) (decr : Antitone g) :
    ∑ i ∈ range n, w i * g i ≤ ∑ i ∈ range n, v i * g i := by
  have aux (k : ℕ) (e : k≤n) :
      (∑ i ∈ range k, w i * g i) + (∑ i ∈ range k, v i) * g k ≤
      (∑ i ∈ range k, v i * g i) + (∑ i ∈ range k, w i) * g k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have b := ih (by omega)
      have c := h (k+1) e
      have d := decr (show k≤k+1 by omega)
      simp only [sum_range_succ] at c ⊢
      nlinarith only [b,c,d,
        mul_nonneg (sub_nonneg.mpr (show (↑(∑ i ∈ range k, w i) : ℤ)+w k ≤
          (↑(∑ i ∈ range k, v i) : ℤ)+v k by exact_mod_cast c))
          (sub_nonneg.mpr (show (↑(g (k+1)):ℤ)≤g k by exact_mod_cast d))]
  have b := aux n le_rfl
  have c := Nat.mul_le_mul_right (g n) (h n le_rfl)
  omega

theorem compare (hp : Renewal w p) (hq : Renewal v q) (one : 1≤w 0)
    (h : ∀ k≤n, ∑ i ∈ range k, w i ≤ ∑ i ∈ range k, v i) :
    p n ≤ q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [hp.1,hq.1]
    | succ n =>
      rw [hp.2,hq.2]
      refine (partials h (fun i => p (n-i)) (fun i j le => hp.grows one (by omega))).trans ?_
      refine sum_le_sum fun i _ => Nat.mul_le_mul_left _ (ih _ (by omega) ?_)
      exact fun k le => h _ (by omega)

theorem minimumSum (t : Finset ℕ) (pos : ∀ u ∈ t, 0<u) :
    ∑ i ∈ range t.card, (i+1) ≤ ∑ u ∈ t, u := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl | h
    · simp
    let r := t.max' h
    have hr : r ∈ t := t.max'_mem h
    have lt : t.card ≤ r := by
      have sub : t ⊆ Icc 1 r := fun u hu => mem_Icc.mpr ⟨pos u hu,t.le_max' u hu⟩
      simpa using card_le_card sub
    have step := ih (t.erase r) (erase_ssubset hr)
      (fun u hu => pos u (mem_of_mem_erase hu))
    have c : t.card=(t.erase r).card+1 := (card_erase_add_one hr).symm
    rw [c,sum_range_succ,← sum_erase_add _ _ hr]
    exact Nat.add_le_add step (by omega)


structure Labels (n s : ℕ) (f : Seq) : Prop where
  sp : 0<s
  sb : s≤n+1
  pos : ∀ i<n, 0<f i
  bnd : ∀ i<n, f i ≤ n+1
  dif : ∀ i<n, s ≠ f i
  inj : ∀ i<n, ∀ j<n, f i=f j → i=j

def up (i : ℕ) := i+2
def Q := P 1 up

theorem admissible (n : ℕ) : Labels n 1 up :=
  ⟨by omega,by omega,fun i _ => by unfold up; omega,fun i hi => by unfold up; omega,
   fun i _ => by unfold up; omega,fun i _ j _ h => by unfold up at h; omega⟩

theorem Labels.lower (h : Labels n s f) (k : ℕ) (le : k≤n) :
    1+(∑ i ∈ range k, up i) ≤ s+∑ i ∈ range k, f i := by
  let t := (range k).image f
  have inj : Set.InjOn f ↑(range k) := by
    intro i hi j hj eq
    exact h.inj _ (lt_of_lt_of_le (mem_range.mp hi) le) _
      (lt_of_lt_of_le (mem_range.mp hj) le) eq
  have ct : t.card=k := (card_image_of_injOn inj).trans (card_range _)
  have ns : s∉t := by
    intro mem
    obtain ⟨i,hi,eq⟩ := mem_image.mp mem
    exact h.dif i ((mem_range.mp hi).trans_le le) eq.symm
  have step := minimumSum (insert s t) (by
    intro u hu
    rcases mem_insert.mp hu with rfl|b
    · exact h.sp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp b
    exact h.pos i ((mem_range.mp hi).trans_le le))
  rw [card_insert_of_notMem ns,ct,sum_range_succ',sum_insert ns,add_comm] at step
  unfold t at step
  rw [sum_image inj] at step
  exact step

theorem Labels.major (h : Labels n s f) (d : 2 ≤ f 0) (k : ℕ) (le : k≤n) :
    ∑ i ∈ range k, up i ≤ ∑ i ∈ range k, W s f i := by
  match k with
  | 0 => simp
  | 1 => simpa [W,up] using d
  | k+2 =>
    have b := h.lower _ le
    have c : (∑ i ∈ range (k+2), f i) + (s-1) ≤
        ∑ i ∈ range (k+2), W s f i := by
      rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']
      simp only [W,pow_zero,pow_one,one_mul,zero_add]
      have a : ∑ i ∈ range k, f (i+1+1) ≤ ∑ i ∈ range k, s^(i+1+1)*f (i+1+1) :=
        sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos h.sp)
      have a' : f 1 + (s-1) ≤ s*f 1 := by
        have := h.pos 1 (by omega)
        have := Nat.mul_le_mul_left (s-1) this
        have E : s-1+1=s := by have := h.sp; omega
        nlinarith
      omega
    omega

theorem Qrenew : Renewal up Q := by
  have e : W 1 up = up := by funext i; simp [W]
  simpa only [e,Q] using renew 1 up

theorem ordinary (h : Labels n s f) (d : 2≤f 0) : Q n ≤ P s f n :=
  compare Qrenew (renew s f) (by unfold up; omega) (h.major d)


theorem Renewal.tail (h : Renewal w p) (n : ℕ) :
    p (n+2)=w 0*p (n+1) + ∑ i ∈ range (n+1), w (i+1)*p (n-i) := by
  rw [h.2 (n+1),sum_range_succ',add_comm]
  simp only [Nat.add_sub_add_right,Nat.sub_zero]

theorem Qrec (n : ℕ) : Q (n+3) + 2*Q (n+1) = 4*Q (n+2) := by
  have e : (∑ i ∈ range (n+2), (i+1)*Q (n+1-i))=2*Q (n+1) := by
    rw [sum_range_succ']
    simp only [Nat.sub_zero,zero_add,one_mul,Nat.add_sub_add_right]
    change (∑ i ∈ range (n+1), up i*Q (n-i)) + Q (n+1) = _
    rw [← Qrenew.2 n,two_mul]
  have u : (∑ i ∈ range (n+2), up (i+1)*Q (n+1-i)) +
      (∑ i ∈ range (n+2), (i+1)*Q (n+1-i)) = 2*Q (n+2) := by
    rw [Qrenew.2 (n+1),← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by unfold up; ring
  rw [Qrenew.tail (n+1),show up 0=2 by rfl]
  norm_num [Nat.add_assoc] at u e ⊢
  omega

def alt (i : ℕ) := if i=0 then 1 else 3
def R := P 2 alt

theorem Rrenew : Renewal (W 2 alt) R := renew _ _

theorem Rrec (n : ℕ) : R (n+2)=3*R (n+1)+4*R n := by
  have e : (∑ i ∈ range (n+1), W 2 alt (i+1)*R (n-i)) =
      2*R (n+1)+4*R n := by
    rw [Rrenew.2 n,sum_range_succ',sum_range_succ']
    have double : (∑ i ∈ range n, W 2 alt (i+1+1)*R (n-(i+1))) =
        2*∑ i ∈ range n, W 2 alt (i+1)*R (n-(i+1)) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp [W,alt,pow_succ]; ring
    rw [double,show W 2 alt 1=6 by rfl,show W 2 alt 0=1 by rfl,Nat.sub_zero]
    omega
  rw [Rrenew.tail,show W 2 alt 0=1 by rfl,e]
  omega

theorem initial : Q 1=2 ∧ Q 2=7 ∧ R 1=1 ∧ R 2=7 := by
  have a := Qrenew.2 0
  have b := Qrenew.tail 0
  have c := Rrenew.2 0
  have d := Rrec 0
  norm_num [Qrenew.1,Rrenew.1,up,W,alt] at a b c d
  omega

theorem edge (k : ℕ) : Q (k+2) ≤ R (k+2) := by
  obtain ⟨u,v,u',v'⟩ := initial
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa only [Nat.zero_add,v,v'] using (le_refl (7:ℕ))
    | succ k =>
      have a := ih k (by omega)
      have b := Qrec k
      have c := Rrec (k+1)
      cases k with
      | zero => norm_num at a b c ⊢; omega
      | succ k =>
        have d := ih k (by omega)
        have e := Qrec k
        simp only [Nat.add_assoc] at a b c d e ⊢
        norm_num at a b c d e ⊢
        omega

theorem exceptional (h : Labels n s f) (d : f 0=1) : R n ≤ P s f n := by
  apply compare Rrenew (renew s f) (by simp [W,alt])
  intro k le
  refine sum_le_sum fun i hi => ?_
  have a := (mem_range.mp hi).trans_le le
  have b := h.dif 0 (by omega)
  have c := h.sp
  cases i with
  | zero => simp [W,alt,d]
  | succ i =>
    have u := h.dif _ a
    have l := h.pos _ a
    have v : f (i+1)≠f 0 := fun e => by have := h.inj _ a 0 (by omega) e; omega
    have e : 2*3≤s*f (i+1) := by
      by_cases ds : s=2
      · rw [ds]; omega
      · exact le_trans (by omega : 2*3≤3*2) (Nat.mul_le_mul (by omega) (by omega))
    simp only [W,alt,Nat.succ_ne_zero,ite_false,pow_succ,mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) i) e


def values (n : ℕ) : Set ℕ := {v | ∃ s f, Labels n s f ∧ P s f n=v}

def least (n : ℕ) := if n=1 then 1 else Q n

theorem minimum (n : ℕ) : IsLeast (values n) (least n) := by
  by_cases h : n=1
  · subst n
    rw [show least 1=1 by rfl]
    constructor
    · refine ⟨2,fun _ => 1,⟨by omega,by omega,fun i _ => by omega,fun i _ => by omega,
        fun i _ => by omega,fun i hi j hj _ => by omega⟩,?_⟩
      rw [(renew _ _).2 0]
      simp [W]
    · rintro _ ⟨s,f,lab,rfl⟩
      rw [(renew _ _).2 0]
      simp [W]
      exact lab.pos 0 (by omega)
  rw [least,ite_eq_right h]
  refine ⟨⟨1,up,admissible n,rfl⟩,?_⟩
  rintro _ ⟨s,f,lab,rfl⟩
  by_cases z : n=0
  · subst n
    rw [Qrenew.1,start]
  have b := lab.pos 0 (by omega)
  by_cases d : f 0=1
  · have u : Q n≤R n := by
      have e : n=n-2+2 := by omega
      exact e.symm ▸ edge (n-2)
    exact u.trans (exceptional lab d)
  exact ordinary lab (by omega)

/-- The actual minimum, including orders zero and one, and its recurrence from order four. -/
theorem A403329 :
    (∀ n, IsLeast (values n) (least n)) ∧
    least 0=1 ∧ least 1=1 ∧ least 2=7 ∧ least 3=24 ∧
    ∀ n, 4≤n → least n + 2*least (n-2) = 4*least (n-1) := by
  refine ⟨minimum,Qrenew.1,rfl,initial.2.1,?_,?_⟩
  · change Q 3=24
    have h := Qrec 0
    norm_num at h
    have e := initial
    omega
  intro n le
  simp only [least,ite_eq_right (show n≠1 by omega),ite_eq_right (show n-2≠1 by omega),
    ite_eq_right (show n-1≠1 by omega)]
  have u := Qrec (n-3)
  rwa [show n-3+3=n by omega,show n-3+1=n-2 by omega,show n-3+2=n-1 by omega] at u

#print axioms first
#print axioms minimum
#print axioms A403329
end LeastPerm

