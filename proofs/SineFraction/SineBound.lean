/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A265826 compared with A059633. A missing part of size 25
  outweighs every possible new part beyond it.
-/
module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace SineBound
open Real Finset

/-- Index i in a weight function corresponds to part size i+1. -/
def conv (w f : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ range n, w i*f (n-1-i)

def seq (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n=0 then 1 else
    ∑ i ∈ (range n).attach, w i.val*seq w (n-1-i.val)
termination_by n
decreasing_by have := mem_range.mp i.property; omega

@[simp] theorem start (w : ℕ → ℕ) : seq w 0=1 := by rw [seq,ite_eq_left rfl]

theorem step (w : ℕ → ℕ) {n : ℕ} (h : 0<n) : seq w n=conv w (seq w) n := by
  rw [seq,ite_eq_right h.ne',conv]
  exact sum_attach (range n) (fun i => w i*seq w (n-1-i))

theorem head (w f : ℕ → ℕ) (n : ℕ) :
    conv w f (n+1)=w 0*f n+conv (fun i => w (i+1)) f n := by
  rw [conv,sum_range_succ',add_comm,conv]
  simp only [Nat.add_sub_cancel,Nat.sub_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show n-(i+1)=n-1-i by omega]

lemma mono {w v f g : ℕ → ℕ} {n : ℕ} (u : ∀ i, i<n → w i≤v i) (h : ∀ i, i<n → f i≤g i) :
    conv w f n ≤ conv v g n := by
  apply sum_le_sum
  intro i hi
  have t := mem_range.mp hi
  exact Nat.mul_le_mul (u i t) (h _ (by omega))

theorem early {w v : ℕ → ℕ} {m : ℕ} (h : ∀ i, i<m → w i=v i) {n : ℕ} (t : n≤m) :
    seq w n=seq v n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · simp [z]
    rw [step w (by omega : 0<n),step v (by omega : 0<n),conv,conv]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [h i (by omega),ih (n-1-i) (by omega) (by omega)]

noncomputable def sine (i : ℕ) := ⌈sin ((i:ℝ)+1)⌉₊
def band (i : ℕ) : ℕ := if i%6<3 then 1 else 0

theorem ceiling (i : ℕ) : (sine i : ℤ)=⌈sin ((i:ℝ)+1)⌉ := by
  have l : -1<sin ((i:ℝ)+1) := by
    refine lt_of_le_of_ne (neg_one_le_sin _) ?_
    intro e
    have c := cos_eq_zero_iff_sin_eq.mpr (Or.inr e.symm)
    have u : sin (2*((i:ℝ)+1))=0 := by rw [sin_two_mul,c,mul_zero]
    obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp u
    have t : k≠0 := by
      intro v
      rw [v,Int.cast_zero,zero_mul] at hk
      linarith [(Nat.cast_nonneg i : (0:ℝ)≤ i)]
    exact (irrational_pi.intCast_mul t) ⟨2*((i:ℚ)+1), by push_cast;exact hk.symm⟩
  rw [sine,← Int.ceil_toNat,Int.toNat_of_nonneg (Int.ceil_nonneg_of_neg_one_lt l)]

lemma cap (i : ℕ) : sine i≤1 := Nat.ceil_le.mpr (by rw [Nat.cast_one];exact sin_le_one _)

theorem window (i : ℕ) (h : i<24) : sine i=band i := by
  let q := i/6
  have u : (q:ℝ)≤3 := by exact_mod_cast (show q≤3 by unfold q;omega)
  have z : (0:ℝ)≤q := Nat.cast_nonneg _
  have a : 6*(q:ℝ)≤ i := by exact_mod_cast (show 6*q≤ i by unfold q;omega)
  have b : (i:ℝ)≤6*q+5 := by exact_mod_cast (show i≤6*q+5 by unfold q;omega)
  have low : 6*(q:ℝ)≤q*(2*π) := by nlinarith [pi_gt_d2]
  have high : (q:ℝ)*(2*π)<6*q+1 := by nlinarith [pi_lt_d4]
  rw [sine,band]
  split
  · rename_i v
    have e : (i:ℝ)≤6*q+2 := by exact_mod_cast (show i≤6*q+2 by unfold q;omega)
    refine le_antisymm (cap i) (Nat.one_le_iff_ne_zero.mpr ?_)
    rw [Ne,Nat.ceil_eq_zero,not_le,← sin_sub_nat_mul_two_pi _ q]
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_d2])
  · rename_i v
    have e : 6*(q:ℝ)+3≤ i := by exact_mod_cast (show 6*q+3≤ i by unfold q;omega)
    rw [Nat.ceil_eq_zero,← sin_sub_nat_mul_two_pi _ (q+1),Nat.cast_add,Nat.cast_one]
    apply sin_nonpos_of_nonpos_of_neg_pi_le <;> nlinarith [pi_gt_d2,pi_lt_d4,
      mul_le_mul_of_nonneg_left pi_lt_d4.le z]

theorem hole : sine 24=0 := by
  rw [sine,Nat.ceil_eq_zero,← sin_sub_nat_mul_two_pi _ 4]
  norm_num only [Nat.cast_ofNat]
  apply sin_nonpos_of_nonpos_of_neg_pi_le <;> linarith [pi_gt_d2,pi_lt_d4]

def B := seq band

lemma both (i : ℕ) : band (i+3)+band i=1 := by
  unfold band
  split_ifs <;> omega

def total (n : ℕ) := conv (fun _ => 1) B n

lemma totalStep (n : ℕ) : total (n+1)=B n+total n := by
  rw [total,head,one_mul]
  rfl

lemma three (n : ℕ) : conv band B (n+3)+conv band B n=total (n+3) := by
  have e : conv (fun i => band (i+3)) B n + conv band B n=total n := by
    rw [total,conv,conv,conv,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← add_mul,both]
  rw [head,head _ _ (n+1),head _ _ n,totalStep,totalStep,totalStep]
  change band 0 * B (n+2) + (band 1 * B (n+1) +
    (band 2 * B n+conv (fun i => band (i+3)) B n)) + conv band B n = _
  rw [show band 0=1 by rfl,show band 1=1 by rfl,show band 2=1 by rfl]
  omega

theorem relation (n : ℕ) : B (n+4)+B (n+1)=total (n+4) := by
  rw [B,step band (by omega : 0<n+4),step band (by omega : 0<n+1)]
  exact three (n+1)

theorem recurrence (n : ℕ) : B (n+5)+B (n+2)=2*B (n+4)+B (n+1) := by
  have h := relation (n+1)
  rw [totalStep] at h
  change B (n+5)+B (n+2)=B (n+4)+total (n+4) at h
  have := relation n
  omega

lemma first : B 0=1 ∧ B 1=1 ∧ B 2=2 ∧ B 3=4 ∧ B 4=7 := by
  have z : B 0=1 := start _
  have t : total 0=0 := by simp [total,conv]
  have a : B 1=1 := by
    rw [B,step band (by omega : 0<1),head _ _ 0,start]
    simp [conv,band]
  have b : B 2=2 := by
    have h : B 2=conv band B 2 := step _ (by omega)
    rw [h,head _ _ 1,head _ _ 0,a,z]
    simp [conv,band]
  have u := three 0
  have v : conv band B 3=B 3 := (step _ (by omega)).symm
  have y : conv band B 0=0 := by simp [conv]
  rw [v,y,totalStep,totalStep,totalStep,t] at u
  have e : B 4+B 1=total 4 := relation 0
  rw [totalStep,totalStep,totalStep,totalStep,t] at e
  exact ⟨z,a,b,by omega,by omega⟩

lemma fib (n : ℕ) : B (n+1)+B n ≤ B (n+2) := by
  have h : B (n+2)=conv band B (n+2) := step _ (by omega)
  rw [h,head,head _ _ n,show band 0=1 by rfl,show band 1=1 by rfl]
  omega

lemma save (n : ℕ) : total n<B (n+1) := by
  induction n with
  | zero =>
    have e : total 0=0 := by simp [total,conv]
    rw [e,first.2.1]
    omega
  | succ n ih =>
    rw [totalStep]
    exact lt_of_lt_of_le (by omega : B n + total n < B (n+1)+B n) (fib n)

lemma gap (n : ℕ) :
    conv (fun i => sine (24+i)) B (n+1)<conv (fun i => band (24+i)) B (n+1) := by
  rw [head,head (fun i => band (24+i)),Nat.add_zero,hole,zero_mul,zero_add,
      show band 24=1 by rfl,one_mul]
  have t : conv (fun i => sine (24+(i+1))) B n≤total n :=
    mono (fun i _ => cap _) (fun _ _ => le_rfl)
  apply lt_of_le_of_lt t
  cases n with
  | zero =>
    have z : total 0=0 := by simp [total,conv]
    rw [z,first.1]
    omega
  | succ n =>
    rw [totalStep,head,show 24+(0+1)=25 by rfl,show band 25=1 by rfl,one_mul]
    have := save n
    omega

lemma splice (m : ℕ) : conv sine B (24+(m+1))<conv band B (24+(m+1)) := by
  rw [conv,conv,sum_range_add]
  conv_rhs => rw [sum_range_add]
  apply Nat.add_lt_add_of_le_of_lt
  · exact sum_le_sum fun i hi => le_of_eq (by rw [window _ (mem_range.mp hi)])
  · simp only [show 24+(m+1)-1=24+m by omega,Nat.add_sub_add_left]
    simpa only [conv,Nat.add_sub_cancel] using gap m

theorem bound (n : ℕ) : seq sine n ≤ B n ∧ (seq sine n=B n ↔ n≤24) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n≤24
    · have y : seq sine n=B n := early window h
      exact ⟨y.le,iff_of_true y h⟩
    have v : 0<n := by omega
    have t : seq sine n < B n := by
      have e : B n=conv band B n := step _ v
      rw [step sine v,e]
      refine lt_of_le_of_lt (mono (fun _ _ => le_rfl) (fun j r => (ih j r).1)) ?_
      rw [show n=24+(n-25+1) by omega]
      exact splice _
    exact ⟨t.le,iff_of_false t.ne h⟩

theorem unique {f : ℕ → ℕ} (a : f 1=1) (b : f 2=2) (c : f 3=4) (d : f 4=7)
    (r : ∀ n, f (n+5)+f (n+2)=2*f (n+4)+f (n+1)) :
    ∀ n, f (n+1)=B (n+1) := by
  suffices ∀ n, f (n+1)=B (n+1) ∧ f (n+2)=B (n+2) ∧
      f (n+3)=B (n+3) ∧ f (n+4)=B (n+4) from fun n => (this n).1
  intro n
  induction n with
  | zero =>
    obtain ⟨_,z,u,v,w⟩ := first
    exact ⟨a.trans z.symm,b.trans u.symm,c.trans v.symm,d.trans w.symm⟩
  | succ n ih =>
    refine ⟨ih.2.1,ih.2.2.1,ih.2.2.2,?_⟩
    change f (n+5)=B (n+5)
    have := r n
    have := recurrence n
    omega

#print axioms step
#print axioms ceiling
#print axioms window
#print axioms first
#print axioms recurrence
#print axioms unique
#print axioms bound

end SineBound
end
