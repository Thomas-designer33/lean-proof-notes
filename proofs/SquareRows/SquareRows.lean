/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Peter Bala's two unit-circle questions on OEIS A115262.
  The original row comes from a product of two geometric sums.
  The reciprocal row uses the general theorem in ReciprocalRows.
-/
module
public import ReciprocalRows
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Squares
open Finset Complex Rim
open scoped ComplexConjugate
noncomputable section
variable {m n p q k i : ℕ} {z : ℂ}

/-- A115262, using the symmetric formula in the entry, indexed from zero. -/
def left (n k : ℕ) : ℝ :=
  (3*(n:ℝ)+3-4*k)*(k+1)*(k+2)/6

def entry (n k : ℕ) := left n (min k (n-k))

theorem symm (n : ℕ) : Sym n (entry n) := by
  intro i hi
  unfold entry
  rw [Nat.sub_sub_self hi,min_comm]

theorem positive (n k : ℕ) : 0<entry n k := by
  have le : 2*(min k (n-k):ℕ)≤n := by omega
  have cast : 2*(↑(min k (n-k)):ℝ)≤n := by exact_mod_cast le
  have pos : 0<3*(n:ℝ)+3-4*(↑(min k (n-k)):ℝ) := by linarith
  unfold entry left
  positivity

theorem delta (lt : k<n) :
    entry n (k+1)-entry n k =
    ((n:ℝ)+1-2*((k:ℝ)+1))*((↑(min (k+1) (n-k)):ℝ)+1) := by
  by_cases l : 2*(k+1)≤n
  · rw [entry,entry,min_eq_left (by omega),min_eq_left (by omega),min_eq_left (by omega)]
    unfold left
    push_cast
    ring
  by_cases r : n≤2*k
  · rw [entry,entry,min_eq_right (by omega),min_eq_right (by omega),min_eq_right (by omega)]
    unfold left
    rw [Nat.cast_sub (by omega : k+1≤n),Nat.cast_sub (by omega : k≤n)]
    push_cast
    ring
  have eq : n=2*k+1 := by omega
  rw [entry,entry,show min (k+1) (n-(k+1))=k by omega,show min k (n-k)=k by omega,eq]
  push_cast
  ring

theorem reciprocal (n : ℕ) (root : row n (fun i => 1/entry n i) z=0) : ‖z‖=1 := by
  refine decreasing ?_ ?_ ?_ root
  · intro i hi
    exact congrArg (fun y : ℝ => 1/y) (symm n i hi)
  · intro i _
    exact one_div_pos.mpr (positive n i)
  · intro i hi
    apply one_div_le_one_div_of_le (positive n i)
    apply sub_nonneg.mp
    rw [delta (by omega)]
    have cast : 2*(i:ℝ)+1≤n := by exact_mod_cast hi
    exact mul_nonneg (by linarith) (by positivity)

def G (m : ℕ) (z : ℂ) : ℂ := ∑ i ∈ range (m+1), z^i
def D (m : ℕ) (z : ℂ) : ℂ := ∑ i ∈ range (m+1), ((m:ℂ)-2*i)*z^i
def energy (m : ℕ) (z : ℂ) : ℝ := ∑ i ∈ range (m+1), normSq (z^i)

theorem geom (m : ℕ) (z : ℂ) : (1-z)*G m z=1-z^(m+1) := by
  unfold G
  linear_combination -mul_geom_sum z (m+1)

theorem centered (m : ℕ) (z : ℂ) :
    (1-z)*D m z=((m:ℂ)+1)*(1+z^(m+1))-(1+z)*G m z := by
  induction m with
  | zero => simp [D,G]
  | succ m ih =>
    have a : G (m+1) z=G m z+z^(m+1) := sum_range_succ _ _
    have d : D (m+1) z=D m z+G m z-((m:ℂ)+1)*z^(m+1) := by
      unfold D G
      rw [sum_range_succ _ (m+1),← Finset.sum_add_distrib]
      push_cast
      have lower :
          (∑ i ∈ range (m+1), ((m:ℂ)+1-2*i)*z^i) =
          ∑ i ∈ range (m+1), (((m:ℂ)-2*i)*z^i+z^i) := by
        apply sum_congr rfl
        intro i _
        ring
      rw [lower]
      ring
    rw [a,d,pow_succ z (m+1)]
    push_cast
    linear_combination ih+geom m z

theorem energy_geom (m : ℕ) (z : ℂ) :
    (1-normSq z)*energy m z=1-normSq (z^(m+1)) := by
  have b := mul_geom_sum (normSq z) (m+1)
  simp only [energy,map_pow]
  linear_combination -b

theorem variance (m : ℕ) (z : ℂ) :
    ∑ i ∈ range (m+1), normSq (((m:ℂ)+1)*z^i-G m z) =
      ((m:ℝ)+1)*(((m:ℝ)+1)*energy m z-normSq (G m z)) := by
  simp only [normSq_sub,normSq_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Complex.re_sum,← Finset.sum_mul]
  rw [sum_const,card_range,nsmul_eq_mul]
  rw [show (∑ i ∈ range (m+1), z^i)=G m z from rfl]
  rw [mul_assoc _ (G m z) (conj (G m z)),mul_conj]
  unfold energy
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,Complex.mul_re]
  push_cast
  ring

theorem energy_strict (pos : 0<m) (lt : ‖z‖<1) :
    0<((m:ℝ)+1)*energy m z-normSq (G m z) := by
  have nz : ((m:ℂ)+1)≠0 := by exact_mod_cast Nat.succ_ne_zero m
  have witness : ∃ i ∈ range (m+1), 0<normSq (((m:ℂ)+1)*z^i-G m z) := by
    by_cases a : ((m:ℂ)+1)=G m z
    · refine ⟨1,mem_range.mpr (by omega),normSq_pos.mpr ?_⟩
      rw [pow_one,← a]
      intro eq
      have e := mul_left_cancel₀ nz (show ((m:ℂ)+1)*z=((m:ℂ)+1)*1 by
        rw [mul_one]; exact sub_eq_zero.mp eq)
      rw [e,norm_one] at lt
      exact lt_irrefl _ lt
    · refine ⟨0,mem_range.mpr (by omega),normSq_pos.mpr ?_⟩
      rw [pow_zero,mul_one]; exact sub_ne_zero.mpr a
  have p := sum_pos' (fun _ _ => normSq_nonneg _) witness
  rw [variance] at p
  exact pos_of_mul_pos_right p (by positivity)

theorem cross (b u v : ℂ) :
    (b*u*conj (b*v)).re=normSq b*(u*conj v).re := by
  rw [map_mul,show b*u*(conj b*conj v)=b*conj b*(u*conj v) by ring,
    mul_conj,re_ofReal_mul]

theorem disk (z : ℂ) : ((1+z)*conj (1-z)).re=1-normSq z := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,normSq_apply]
  ring

theorem relation (m : ℕ) (z : ℂ) :
    normSq (1-z)*(D m z * conj (G m z)).re =
    (1-normSq z)*(((m:ℝ)+1)*energy m z-normSq (G m z)) := by
  rw [← cross,centered,sub_mul,Complex.sub_re]
  have b : ((1+z)*G m z*conj ((1-z)*G m z)).re=normSq (G m z)*(1-normSq z) := by
    rw [mul_comm _ (G m z),mul_comm (1-z),cross,disk]
  rw [b,geom,mul_assoc]
  rw [show (m:ℂ)+1=↑((m:ℝ)+1) by push_cast; rfl,re_ofReal_mul,disk,← energy_geom]
  ring

theorem strictly (pos : 0<m) (lt : ‖z‖<1) : 0<(D m z*conj (G m z)).re := by
  have sm : 0<1-normSq z := by
    rw [normSq_eq_norm_sq]
    exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) lt (by decide))
  apply pos_of_mul_pos_right _ (normSq_nonneg (1-z))
  rw [relation]
  exact mul_pos sm (energy_strict pos lt)

theorem inside (m : ℕ) (lt : ‖z‖<1) : G m z≠0 := by
  intro e
  have h := geom m z
  rw [e,mul_zero] at h
  have p : ‖z^(m+1)‖<1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) lt (by omega)
  rw [← sub_eq_zero.mp h.symm,norm_one] at p
  exact lt_irrefl _ p

theorem combo (p : ℕ) (hq : 0<q) (lt : ‖z‖<1) :
    D p z*G q z+G p z*D q z≠0 := by
  have e : 0≤(D p z*conj (G p z)).re := by
    by_cases zero : p=0
    · simp [zero,D]
    exact (strictly (Nat.pos_of_ne_zero zero) lt).le
  have s := add_pos_of_nonneg_of_pos (mul_nonneg (normSq_nonneg (G q z)) e)
    (mul_pos (normSq_pos.mpr (inside p lt)) (strictly hq lt))
  rw [← cross,← cross,← Complex.add_re,mul_comm (G q z) (G p z),
    mul_comm (G q z) (D p z),← add_mul] at s
  intro bad
  rw [bad,zero_mul,Complex.zero_re] at s
  exact lt_irrefl _ s

/-- Number of pairs in [0,p] × [0,q] on each diagonal of the rectangle. -/
theorem rectangle (p q : ℕ) (le : p≤q) (small : q≤p+1) (f : ℕ → ℂ) :
    (∑ i ∈ range (p+1), ∑ j ∈ range (q+1), f (i+j)) =
    ∑ k ∈ range (p+q+1), ((↑(min k (p+q-k)):ℂ)+1)*f k := by
  have line (i : ℕ) (hi : i≤p) :
      (∑ j ∈ range (q+1), f (i+j)) =
        ∑ k ∈ range (p+q+1), if i≤k ∧ k ≤ i+q then f k else 0 := by
    have e : (range (p+q+1)).filter (fun k => i≤k ∧ k ≤ i+q) = Ico i (i+q+1) := by
      ext k
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    rw [← sum_filter,e,sum_Ico_eq_sum_range,show i+q+1-i=q+1 by omega]
  rw [sum_congr rfl (fun i hi => line i (Nat.le_of_lt_succ (mem_range.mp hi))),sum_comm]
  apply sum_congr rfl
  intro k hk
  have bound := mem_range.mp hk
  have e : (range (p+1)).filter (fun i => i≤k ∧ k ≤ i+q) = Icc (k-q) (min p k) := by
    ext i
    simp only [mem_filter,mem_range,mem_Icc]
    omega
  rw [← sum_filter,e,sum_const,Nat.card_Icc,nsmul_eq_mul,
    show min p k+1-(k-q)=min k (p+q-k)+1 by omega]
  push_cast
  rfl

def weight (s k : ℕ) : ℂ := ((s:ℂ)-2*k)*((↑(min k (s-k)):ℂ)+1)

theorem product (le : p≤q) (small : q≤p+1) (z : ℂ) :
    D p z*G q z+G p z*D q z =
      ∑ k ∈ range (p+q+1), weight (p+q) k*z^k := by
  let f (k : ℕ) := ((↑(p+q):ℂ)-2*k)*z^k
  calc
    _ = ∑ i ∈ range (p+1), ∑ j ∈ range (q+1), f (i+j) := by
      unfold D G
      rw [sum_mul,sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      unfold f
      rw [pow_add]
      push_cast
      ring
    _ = _ := by
      rw [rectangle p q le small f]
      apply sum_congr rfl
      intro k _
      unfold weight f
      ring

theorem endpoints (n : ℕ) : (entry n 0:ℂ)=weight (n+1) 0 ∧
    -(entry n n:ℂ)=weight (n+1) (n+1) := by
  simp only [entry,left,weight,Nat.sub_self,_root_.min_zero,zero_min]
  push_cast
  constructor <;> ring

theorem product_row (n : ℕ) (z : ℂ) :
    (1-z)*row n (entry n) z =
      ∑ k ∈ range (n+1+1), weight (n+1) k*z^k := by
  have step (k : ℕ) (lt : k<n) : (entry n (k+1):ℂ)-(entry n k:ℂ)=weight (n+1) (k+1) := by
    rw [← Complex.ofReal_sub,delta lt,weight,show n+1-(k+1)=n-k by omega]
    simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_natCast,
      Complex.ofReal_one,Complex.ofReal_ofNat,Nat.cast_add,Nat.cast_one]
  have row₁ : row n (entry n) z =
      (∑ k ∈ range n, (entry n (k+1):ℂ)*z^(k+1))+(entry n 0:ℂ) := by
    rw [row,sum_range_succ']; simp
  have row₂ : z*row n (entry n) z =
      (∑ k ∈ range n, (entry n k:ℂ)*z^(k+1))+(entry n n:ℂ)*z^(n+1) := by
    rw [row,mul_sum,sum_range_succ]
    simp only [pow_succ]
    rw [show (∑ k ∈ range n, z*((entry n k:ℂ)*z^k)) =
      ∑ k ∈ range n, (entry n k:ℂ)*(z^k*z) from sum_congr rfl (fun _ _ => by ring)]
    ring
  rw [sub_mul,one_mul,row₂,row₁,sum_range_succ _ (n+1),
    sum_range_succ' (fun k => weight (n+1) k*z^k) n,pow_zero,mul_one,
    ← (endpoints n).1,← (endpoints n).2]
  have middle :
      (∑ k ∈ range n, (entry n (k+1):ℂ)*z^(k+1)) -
      (∑ k ∈ range n, (entry n k:ℂ)*z^(k+1)) =
      ∑ k ∈ range n, weight (n+1) (k+1)*z^(k+1) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    rw [← sub_mul,step k (mem_range.mp hk)]
  linear_combination middle

theorem original (n : ℕ) (root : row n (entry n) z=0) : ‖z‖=1 := by
  apply on_circle (symm n) _ root
  intro w lt bad
  let p := (n+1)/2
  let q := n+1-p
  have le : p≤q := by unfold q p; omega
  have small : q≤p+1 := by unfold q p; omega
  have eq : p+q=n+1 := by unfold q p; omega
  have pos : 0<q := by omega
  apply combo p pos lt
  rw [product le small,eq,← product_row,bad,mul_zero]

theorem A115262 (n : ℕ) (z : ℂ)
    (root : row n (entry n) z=0 ∨ row n (fun i => 1/entry n i) z=0) : ‖z‖=1 :=
  root.elim (original n) (reciprocal n)

def squares (n k : ℕ) : ℝ :=
  ∑ j ∈ range (min k (n-k)+1), ((k:ℝ)+1-j)*((↑(n-k):ℝ)+1-j)

theorem squares_eq (n k : ℕ) (le : k≤n) : squares n k=entry n k := by
  have help (a b : ℕ) (_u : a≤b) :
      (∑ j ∈ range (a+1), ((a:ℝ)+1-j)*((b:ℝ)+1-j))=left (a+b) a := by
    rw [← sum_range_reflect (fun j => ((a:ℝ)+1-j)*((b:ℝ)+1-j)) (a+1)]
    have F (t : ℕ) :
        (∑ j ∈ range (t+1), ((j:ℝ)+1)*((b:ℝ)-a+1+j))=
        ((t:ℝ)+1)*(t+2)*(3*((b:ℝ)-a+1)+2*t)/6 := by
      induction t with
      | zero => simp; ring
      | succ t ih =>
        rw [sum_range_succ,ih]
        push_cast
        ring
    have e := F a
    refine Eq.trans ?_ (e.trans ?_)
    · apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      rw [Nat.add_sub_cancel,Nat.cast_sub (by omega : i≤a)]
      ring
    · unfold left; push_cast; ring
  unfold entry squares
  rcases le_total k (n-k) with h|h
  · rw [min_eq_left h,help _ _ h,Nat.add_sub_of_le le]
  · rw [min_eq_right h]
    have b := help (n-k) k h
    rw [Nat.sub_add_cancel le] at b
    refine Eq.trans ?_ b
    apply sum_congr rfl
    intro i _
    rw [mul_comm]

theorem count_form (n : ℕ) (z : ℂ) (root :
    row n (squares n) z=0 ∨ row n (fun i => 1/squares n i) z=0) : ‖z‖=1 := by
  apply A115262 n z
  have eq (f : ℝ → ℝ) : row n (fun i => f (squares n i)) z=row n (fun i => f (entry n i)) z := by
    apply sum_congr rfl
    intro i hi
    simp only [squares_eq n i (Nat.le_of_lt_succ (mem_range.mp hi))]
  rcases root with x|x
  · exact .inl ((eq id).symm.trans x)
  · exact .inr ((eq (fun y => 1/y)).symm.trans x)

#print axioms count_form
#print axioms reciprocal
#print axioms variance
#print axioms relation
#print axioms product_row
#print axioms original
#print axioms A115262
end
end Squares
