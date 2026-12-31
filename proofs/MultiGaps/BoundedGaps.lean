/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Bounded gaps for greedy sequences avoiding a signed linear expression.
  Problem: Hoang Xuan Thanh, Greedy sequences avoiding linear expressions,
  version 2.1, Chapter 1, bounded gaps conjecture.

  Index zero is a sentinel, a 0 = 0. The coefficient on a new candidate
  is t, followed backwards in time by w 0, ..., w (r-1).
  Signed coefficients are unrestricted except for t ≠ 0 and total ≥ 2.
  Only an infinite sequence is assumed. There is no growth hypothesis.
-/
module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Gaps
open Finset
noncomputable section

abbrev Stream := ℕ → ℕ

structure Form where
  r : ℕ
  t : ℤ
  w : ℕ → ℤ
  active : t ≠ 0
  expanding : 2 ≤ t + ∑ i ∈ range r, w i

namespace Form

def S (c : Form) := c.t + ∑ i ∈ range c.r, c.w i
def m (c : Form) := c.r + 1
def L (c : Form) := 1 + ∑ i ∈ range c.r, (c.w i).natAbs
def K (c : Form) := 8 * c.m * c.L
def D (c : Form) := 4 * c.m * c.K
def H (c : Form) := 4 * c.L * c.D + 4

/-- The expression produced by appending x after a 1, ..., a n. -/
def value (c : Form) (a : Stream) (n x : ℕ) : ℤ :=
  c.t * x + ∑ i ∈ range c.r, c.w i * a (n-i)

/-- An old expression, indexed by the last term of its window. -/
def old (c : Form) (a : Stream) (j : ℕ) := c.value a (j-1) (a j)

def OldHit (c : Form) (a : Stream) (n x : ℕ) :=
  ∃ j, c.m ≤ j ∧ j ≤ n ∧ c.old a j = (x:ℤ)

def Allowed (c : Form) (a : Stream) (n x : ℕ) :=
  a n < x ∧ ¬ c.OldHit a n x ∧ c.value a n x ≠ (x:ℤ) ∧
    ∀ j, 1 ≤ j → j ≤ n → c.value a n x ≠ (a j:ℤ)

/-- Exactly the three avoidance rules and the least admissible extension. -/
structure Greedy (c : Form) (a : Stream) : Prop where
  start : ∀ i, i ≤ c.r → a i = i
  accepts : ∀ n, c.r ≤ n → c.Allowed a n (a (n+1))
  least : ∀ n x, c.r ≤ n → c.Allowed a n x → a (n+1) ≤ x

def gap (a : Stream) (n : ℕ) := a (n+1) - a n
def span (c : Form) (a : Stream) (j : ℕ) := a j - a (j-c.m)

variable {c : Form} {a : Stream} {i j n u v x y R d : ℕ}

theorem m_pos (c : Form) : 0 < c.m := Nat.succ_pos _
theorem L_pos (c : Form) : 0 < c.L := by unfold L; omega
theorem K_pos (c : Form) : 0 < c.K := by
  have := c.m_pos
  have := c.L_pos
  unfold K
  positivity

theorem Greedy.inc (h : c.Greedy a) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases e : c.r ≤ n
  · exact (h.accepts n e).1
  rw [h.start n (by omega),h.start (n+1) (by omega)]
  omega

theorem Greedy.spacing (h : c.Greedy a) (e : i ≤ j) : a i + (j-i) ≤ a j := by
  induction e with
  | refl => omega
  | @step k lo ih =>
    have : i ≤ k := lo
    have t := h.inc (Nat.lt_succ_self k)
    omega

theorem Greedy.index_le (h : c.Greedy a) (n : ℕ) : n ≤ a n := by
  have t := h.spacing (Nat.zero_le n)
  omega

theorem value_inj (c : Form) (a : Stream) (n : ℕ) :
    Function.Injective (c.value a n) := by
  intro x y e
  unfold value at e
  have t := mul_left_cancel₀ c.active (add_right_cancel e)
  exact_mod_cast t

theorem same_fixed (h : c.Greedy a) (nr : c.r ≤ n)
    (p : c.value a n x = (x:ℤ)) (q : c.value a n y = (y:ℤ)) : x = y := by
  have ok := (h.accepts n nr).2.2.1
  unfold value at *
  have non : c.t - 1 ≠ 0 := by
    intro e
    rw [show c.t = 1 by omega,one_mul] at p ok
    omega
  have e : (c.t-1)*(x:ℤ) = (c.t-1)*(y:ℤ) := by linarith
  exact_mod_cast (mul_left_cancel₀ non e)

/-- Even a backward-pointing new expression can reject at most n old terms
    and one fixed point. This rough linear bound will only be used for seeding. -/
theorem Greedy.crude (h : c.Greedy a) (n : ℕ) : gap a n ≤ 2*n+2 := by
  by_cases nr : c.r ≤ n
  · classical
    let xs := Ioo (a n) (a (n+1))
    let past := (Icc c.m n).image (fun j => (c.old a j).toNat)
    let fixed := xs.filter (fun x => c.value a n x = (x:ℤ))
    let back := xs.filter (fun x => ∃ j, 1 ≤ j ∧ j ≤ n ∧ c.value a n x = (a j:ℤ))
    have p : past.card ≤ n := by
      have := c.m_pos
      exact card_image_le.trans (by rw [Nat.card_Icc]; omega)
    have q : fixed.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact same_fixed h nr (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have t : back.card ≤ n := by
      have sub : back.image (c.value a n) ⊆ (Icc 1 n).image (fun j => (a j:ℤ)) := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        obtain ⟨j,lo,hi,eq⟩ := (mem_filter.mp hx).2
        exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨lo,hi⟩,eq.symm⟩
      have b := (card_le_card sub).trans card_image_le
      rw [card_image_of_injective _ (c.value_inj a n),Nat.card_Icc] at b
      omega
    have sub : xs ⊆ past ∪ fixed ∪ back := by
      intro x hx
      obtain ⟨l,r⟩ := mem_Ioo.mp hx
      by_cases blocked : c.OldHit a n x
      · obtain ⟨j,lo,hi,eq⟩ := blocked
        exact mem_union.mpr (.inl (mem_union.mpr (.inl
          (mem_image.mpr ⟨j,mem_Icc.mpr ⟨lo,hi⟩,by simp [eq]⟩))))
      by_cases self : c.value a n x = (x:ℤ)
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hx,self⟩))))
      apply mem_union.mpr
      right
      apply mem_filter.mpr
      refine ⟨hx,?_⟩
      by_contra miss
      exact (not_le.mpr r) (h.least n x nr ⟨l,blocked,self,
        fun j lo hi e => miss ⟨j,lo,hi,e⟩⟩)
    have b := card_le_card sub
    have b₁ := card_union_le past fixed
    have b₂ := card_union_le (past ∪ fixed) back
    unfold xs at b
    rw [Nat.card_Ioo] at b
    unfold gap
    omega
  · unfold gap
    rw [h.start n (by omega),h.start (n+1) (by omega)]
    omega

/-- A linear expression lies near S times its endpoint. The error
    pays only for the span of this particular window. -/
theorem Greedy.approx (h : c.Greedy a) (hx : a n ≤ x) :
    |c.value a n x - c.S * x| ≤ (c.L:ℤ) * ((x:ℤ) - a (n-c.r)) := by
  let δ : ℤ := (x:ℤ) - a (n-c.r)
  have pos : 0 ≤ δ := by
    have := h.inc.monotone (show n-c.r ≤ n by omega)
    unfold δ
    omega
  have eq : c.value a n x - c.S*x =
      ∑ i ∈ range c.r, c.w i * ((a (n-i):ℤ) - x) := by
    unfold value S
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul]
    ring
  rw [eq]
  calc
    _ ≤ ∑ i ∈ range c.r, |c.w i * ((a (n-i):ℤ) - x)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range c.r, (c.w i).natAbs * δ := by
      apply sum_le_sum
      intro i hi
      have ir := mem_range.mp hi
      have l := h.inc.monotone (show n-c.r ≤ n-i by omega)
      have r := h.inc.monotone (show n-i ≤ n by omega)
      rw [abs_mul,Int.natCast_natAbs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      unfold δ
      apply abs_le.mpr
      omega
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ pos
      simp only [L,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
      omega

theorem Greedy.old_approx (h : c.Greedy a) (j : ℕ) :
    |c.old a j - c.S * a j| ≤ (c.L:ℤ) * c.span a j := by
  have lo := h.inc.monotone (show j-c.m ≤ j by omega)
  rw [span,Nat.cast_sub lo,old,show j-c.m=j-1-c.r by unfold m; omega]
  exact h.approx (h.inc.monotone (by omega))

theorem walk (a : Stream) {mul B : ℕ} (le : i ≤ j)
    (steps : ∀ k, i ≤ k → k < j → mul * gap a k ≤ B) :
    mul * (a j - a i) ≤ (j-i) * B := by
  induction le with
  | refl => simp
  | @step k lo ih =>
    have ik : i ≤ k := lo
    have t := ih (fun b l r => steps b l (by omega))
    have s := steps k ik (by omega)
    have d : a (k+1) - a i ≤ a k - a i + gap a k := by unfold gap; omega
    have f := Nat.mul_le_mul_left mul d
    rw [Nat.mul_add] at f
    rw [show k+1-i=k-i+1 by omega,Nat.add_mul,one_mul]
    exact le_trans f (Nat.add_le_add t s)

/-- Old windows whose value lies in the R proposed positions. -/
def hits (c : Form) (a : Stream) (n R : ℕ) :=
  (Icc c.m n).filter fun j => (a n:ℤ) < c.old a j ∧ c.old a j ≤ (a n:ℤ) + R

theorem hit_info (p : j ∈ c.hits a n R) :
    (c.m ≤ j ∧ j ≤ n) ∧ (a n:ℤ) < c.old a j ∧ c.old a j ≤ (a n:ℤ)+R := by
  simpa only [hits,mem_filter,mem_Icc] using p

theorem coverage (allhit : ∀ x, a n < x → x ≤ a n + R → c.OldHit a n x) :
    R ≤ (c.hits a n R).card := by
  have sub : Ioc (a n) (a n+R) ⊆ (c.hits a n R).image (fun j => (c.old a j).toNat) := by
    intro x hx
    obtain ⟨l,r⟩ := mem_Ioc.mp hx
    obtain ⟨j,lo,hi,eq⟩ := allhit x l r
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,?_⟩,by simp [eq]⟩
    rw [eq]
    omega
  have t := (card_le_card sub).trans card_image_le
  rwa [Nat.card_Ioc,Nat.add_sub_cancel_left] at t

theorem Greedy.separate (h : c.Greedy a) (l : i ∈ c.hits a n R)
    (r : j ∈ c.hits a n R) (li : c.span a i ≤ d) (lj : c.span a j ≤ d) :
    2*a j + 1 ≤ 2*a i + R + 2*c.L*d := by
  have lhs := (hit_info l).2.1
  have rhs := (hit_info r).2.2
  have apr (u : ℕ) (hu : c.span a u ≤ d) :
      |c.old a u - c.S * a u| ≤ (c.L:ℤ)*d :=
    (h.old_approx u).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by omega))
  have ll := (abs_le.mp (apr i li)).2
  have rr := (abs_le.mp (apr j lj)).1
  have pos : 0 < R := by have := (hit_info r).2.1; omega
  by_cases e : a j < a i
  · omega
  have dist : (0:ℤ) ≤ (a j:ℤ) - a i := by omega
  have large := mul_le_mul_of_nonneg_right (show 2 ≤ c.S from c.expanding) dist
  have bound : 2*(a j:ℤ) + 1 ≤ 2*(a i:ℤ) + R + 2*(c.L:ℤ)*d := by
    linarith
  exact_mod_cast bound

/-- Windows of small span have endpoints squeezed into a short interval. -/
theorem Greedy.short_count (h : c.Greedy a) (n R d : ℕ) :
    2*((c.hits a n R).filter (fun j => c.span a j ≤ d)).card ≤ R + 2*c.L*d + 1 := by
  let T := (c.hits a n R).filter (fun j => c.span a j ≤ d)
  change 2*T.card ≤ _
  by_cases empty : T.Nonempty
  · let i := T.min' empty
    let j := T.max' empty
    have left : i ∈ T := T.min'_mem empty
    have right : j ∈ T := T.max'_mem empty
    have sub : T ⊆ Icc i j := fun u hu => mem_Icc.mpr ⟨T.min'_le u hu,T.le_max' u hu⟩
    have le : i ≤ j := (mem_Icc.mp (sub left)).2
    have len := card_le_card sub
    rw [Nat.card_Icc] at len
    obtain ⟨l,li⟩ := mem_filter.mp left
    obtain ⟨r,lj⟩ := mem_filter.mp right
    have sep := h.separate l r li lj
    have inc := h.spacing le
    omega
  · rw [not_nonempty_iff_eq_empty.mp empty]
    simp


theorem eq_residue {m : ℕ} (e : i % m = j % m) (lt : i < j) :
    i+m ≤ j := by
  have a := Nat.mod_add_div i m
  have b := Nat.mod_add_div j m
  have v : i/m < j/m := by
    by_contra t
    have := Nat.mul_le_mul_left m (show j/m ≤ i/m by omega)
    omega
  have t := Nat.mul_le_mul_left m (show i/m+1 ≤ j/m by omega)
  rw [Nat.mul_add,Nat.mul_one] at t
  omega

/-- Color windows by the residue of the last index. Windows of one color
    have disjoint half-open spans. Charge d integer positions to each. -/
theorem Greedy.packing (h : c.Greedy a) (T : Finset ℕ) (d U : ℕ)
    (wide : ∀ j ∈ T, d < c.span a j)
    (diam : ∀ i ∈ T, ∀ j ∈ T, a j ≤ a (i-c.m) + U) :
    T.card * d ≤ U * c.m := by
  by_cases ne : T.Nonempty
  · let b := a (T.min' ne - c.m)
    let charge : ℕ × ℕ → ℕ × ℕ := fun p => (a p.1 - p.2, p.1 % c.m)
    have disj : ∀ i ∈ T, ∀ j ∈ T, ∀ s t : ℕ, t < d → i % c.m = j % c.m →
        a i - s = a j - t → ¬ i < j := by
      intro i _ j hj s t td eq same lt
      have step := eq_residue eq lt
      have lower := h.inc.monotone (show i ≤ j-c.m by omega)
      have big := wide j hj
      unfold span at big
      omega
    have map : Set.MapsTo charge (T ×ˢ range d : Finset _) (Ioc b (b+U) ×ˢ range c.m : Finset _) := by
      rintro ⟨j,t⟩ mem
      obtain ⟨hj,ht⟩ := mem_product.mp mem
      have top := diam _ (T.min'_mem ne) j hj
      have start := h.inc.monotone (Nat.sub_le_sub_right (T.min'_le j hj) c.m)
      have big := wide j hj
      unfold span at big
      have td := mem_range.mp ht
      exact mem_product.mpr ⟨mem_Ioc.mpr (show b < a j-t ∧ a j-t ≤ b+U by unfold b; omega),
        mem_range.mpr (Nat.mod_lt _ c.m_pos)⟩
    have inj : Set.InjOn charge (T ×ˢ range d : Finset _) := by
      rintro ⟨i,s⟩ hv ⟨j,t⟩ hw eq
      obtain ⟨hi,hs⟩ := mem_product.mp hv
      obtain ⟨hj,ht⟩ := mem_product.mp hw
      have sd := mem_range.mp hs
      have td := mem_range.mp ht
      have pair : a i-s = a j-t ∧ i%c.m = j%c.m := Prod.mk.inj eq
      have v := disj i hi j hj s t td pair.2 pair.1
      have w := disj j hj i hi t s sd pair.2.symm pair.1.symm
      have ij : i = j := by omega
      subst j
      have big := wide i hi
      unfold span at big
      have st : s = t := by omega
      rw [st]
    have result := card_le_card_of_injOn charge map inj
    rwa [card_product,card_product,card_range,card_range,Nat.card_Ioc,Nat.add_sub_cancel_left] at result
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp


/-- Both a relatively large gap and a first record force the same bound
    on the diameter of every old window that can hit the proposed block. -/
theorem Greedy.diameter (h : c.Greedy a)
    (caseBound : a n ≤ c.K*R ∨ ∀ k, k < n → gap a k ≤ R)
    (l : i ∈ c.hits a n R) (r : j ∈ c.hits a n R) :
    a j ≤ a (i-c.m) + c.K*R := by
  rcases caseBound with small | prior
  · have := h.inc.monotone (hit_info r).1.2
    omega
  have bound (t : ℕ) (ht : t ∈ c.hits a n R) : c.span a t ≤ c.m*R := by
    have info := (hit_info ht).1
    have step := walk a (mul := 1) (B := R) (show t-c.m ≤ t by omega)
      (fun k _ u => by rw [one_mul]; exact prior k (by omega))
    rwa [one_mul,show t-(t-c.m)=c.m by omega] at step
  have bi := bound _ l
  have sep := h.separate l r bi (bound _ r)
  have mul : c.m*R ≤ c.L*(c.m*R) := Nat.le_mul_of_pos_left _ c.L_pos
  have mul' : R ≤ c.m*R := Nat.le_mul_of_pos_left _ c.m_pos
  have k : c.K*R = 8*(c.L*(c.m*R)) := by unfold K; ring
  rw [show 2*c.L*(c.m*R) = 2*(c.L*(c.m*R)) by ring] at sep
  unfold span at bi
  omega

/-- Neither type of large interval can be covered by old values alone. -/
theorem Greedy.no_block (h : c.Greedy a) (big : c.H ≤ R)
    (caseBound : a n ≤ c.K*R ∨ ∀ k, k < n → gap a k ≤ R)
    (allhit : ∀ x, a n < x → x ≤ a n + R → c.OldHit a n x) : False := by
  let T := c.hits a n R
  let long := T.filter (fun j => ¬ c.span a j ≤ c.D)
  have packed := h.packing long c.D (c.K*R)
    (fun j hj => Nat.lt_of_not_ge (mem_filter.mp hj).2)
    (fun i hi j hj => h.diameter caseBound (mem_filter.mp hi).1 (mem_filter.mp hj).1)
  have few : 4*long.card ≤ R := by
    have pos : 0 < c.m*c.K := Nat.mul_pos c.m_pos c.K_pos
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [show 4*long.card*(c.m*c.K) = long.card*c.D by unfold D; ring,
        show R*(c.m*c.K) = c.K*R*c.m by ring]
    exact packed
  have short := h.short_count n R c.D
  have divide := card_filter_add_card_filter_not (s := T) (fun j => c.span a j ≤ c.D)
  have cover := coverage allhit
  unfold long T at few
  unfold T at divide
  unfold H at big
  rw [show 2*c.L*c.D = 2*(c.L*c.D) by ring] at short
  rw [show 4*c.L*c.D = 4*(c.L*c.D) by ring] at big
  omega

/-- A small gap is measured against the term immediately to its left. -/
def Small (c : Form) (a : Stream) (i : ℕ) := c.K * gap a i ≤ 2*a i

def Ready (c : Form) (a : Stream) (n : ℕ) :=
  ∀ i, n-c.r ≤ i → i < n → c.Small a i

/-- Once recent gaps are small, a short forward trial cannot hit a past
    term or itself. It is enough to test the old forbidden values. -/
theorem Greedy.forward (h : c.Greedy a) (ok : c.Ready a n)
    (l : a n < x) (r : c.K*(x-a n) ≤ 2*a n) :
    (x:ℤ) < c.value a n x := by
  have past := walk a (mul := c.K) (B := 2*a n) (show n-c.r ≤ n by omega)
    (fun i lo hi => (ok i lo hi).trans
      (Nat.mul_le_mul_left _ (h.inc.monotone hi.le)))
  have band : c.K * (x - a (n-c.r)) ≤ c.m * (2*a n) := by
    have size := Nat.mul_le_mul_right (2*a n) (show n-(n-c.r) ≤ c.r by omega)
    have sub : x - a (n-c.r) ≤ a n - a (n-c.r) + (x-a n) := by omega
    have t := Nat.mul_le_mul_left c.K sub
    rw [Nat.mul_add] at t
    rw [m,Nat.add_mul,one_mul]
    omega
  have short : 8*(c.L*(x - a (n-c.r))) ≤ 2*a n := by
    apply Nat.le_of_mul_le_mul_left _ c.m_pos
    rw [show c.m * (8*(c.L*(x - a (n-c.r)))) = c.K * (x - a (n-c.r)) by unfold K; ring]
    exact band
  have okLen : c.L*(x-a (n-c.r)) < x := by omega
  have lower := (abs_le.mp (h.approx l.le)).1
  have low := h.inc.monotone (show n-c.r ≤ n by omega)
  have cast : (c.L:ℤ) * ((x:ℤ)-a (n-c.r)) < (x:ℤ) := by
    rw [← Nat.cast_sub (show a (n-c.r) ≤ x by omega)]
    exact_mod_cast okLen
  have strong := mul_le_mul_of_nonneg_right (show 2 ≤ c.S from c.expanding)
    (show 0 ≤ (x:ℤ) by omega)
  linarith

theorem Greedy.old_only (h : c.Greedy a) (nr : c.r ≤ n) (ok : c.Ready a n)
    (l : a n < x) (r : x < a (n+1)) (safe : c.K*(x-a n) ≤ 2*a n) :
    c.OldHit a n x := by
  have ahead := h.forward ok l safe
  by_contra miss
  apply (not_le.mpr r)
  apply h.least n x nr
  refine ⟨l,miss,ne_of_gt ahead,?_⟩
  intro j _ upper
  have := h.inc.monotone upper
  omega

/-- A marked interval generates the next small gap. -/
theorem Greedy.propagate (h : c.Greedy a) (nr : c.r ≤ n)
    (large : c.K * (c.H+1) ≤ a n) (ok : c.Ready a n) : c.Small a n := by
  let R := (2*a n)/c.K
  have kp := c.K_pos
  have h₁ : c.K*R ≤ 2*a n := Nat.mul_div_le _ _
  have h₂ : 2*a n < c.K*R+c.K := by
    have rem := Nat.mod_lt (2*a n) kp
    have eq := Nat.mod_add_div (2*a n) c.K
    unfold R
    omega
  rw [Nat.mul_add,Nat.mul_one] at large
  have nR : a n ≤ c.K*R := by omega
  have b : c.H ≤ R := Nat.le_of_mul_le_mul_left (by omega) kp
  by_contra gapBig
  unfold Small at gapBig
  have less : R < gap a n := Nat.lt_of_mul_lt_mul_left (h₁.trans_lt (lt_of_not_ge gapBig))
  apply h.no_block b (Or.inl nR)
  intro x l r
  unfold gap at less
  exact h.old_only nr ok l (by omega)
    ((Nat.mul_le_mul_left c.K (show x-a n ≤ R by omega)).trans h₁)


/- To seed the argument we need only one block of small gaps.
   If every block of m contains a large one, add the resulting lower
   bounds for K*a over K^2 blocks. The next block contradicts crude. -/
def N (c : Form) := max (c.K*(c.H+1)) ((c.K*c.K+1)*c.m)
def bound (c : Form) := max c.H (4*c.N)

theorem Greedy.seed (h : c.Greedy a) :
    ∃ n, c.N ≤ n ∧ n ≤ 2*c.N ∧ c.Ready a n := by
  let Q := c.K*c.K
  have size : (Q+1)*c.m ≤ c.N := le_max_right _ _
  have room : Q*c.m + c.m ≤ c.N := by simpa only [Nat.add_mul,one_mul] using size
  by_contra fail
  have bad (u : ℕ) (lo : c.N ≤ u) (hi : u+c.m ≤ 2*c.N) :
      ∃ i, u ≤ i ∧ i < u+c.m ∧ 2*a i < c.K * gap a i := by
    by_contra miss
    apply fail
    refine ⟨u+c.m,by omega,hi,?_⟩
    intro i il ir
    unfold Small
    by_contra big
    have u_le : u ≤ i := by unfold m at il; omega
    exact miss ⟨i,u_le,ir,lt_of_not_ge big⟩
  have growth (j : ℕ) (le : j ≤ Q) :
      j * (2*c.N) ≤ c.K * a (c.N+j*c.m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (show j ≤ Q by omega)
      have lim := Nat.mul_le_mul_right c.m le
      rw [Nat.succ_mul] at lim
      let u := c.N+j*c.m
      obtain ⟨i,low,high,jump⟩ := bad u (by unfold u; omega) (by unfold u; omega)
      have before := h.inc.monotone low
      have after := h.inc.monotone (show i+1 ≤ u+c.m by omega)
      have at_i := h.index_le i
      have base : c.N ≤ u := by unfold u; omega
      have next := h.inc (show i < i+1 by omega)
      have reach : a u + gap a i ≤ a (u+c.m) := by unfold gap; omega
      have transfer := Nat.mul_le_mul_left c.K reach
      rw [Nat.mul_add] at transfer
      rw [Nat.succ_mul j (2*c.N),Nat.succ_mul j c.m,← Nat.add_assoc c.N]
      change j*(2*c.N)+2*c.N ≤ c.K * a (u+c.m)
      change j*(2*c.N) ≤ c.K * a u at prev
      omega
  let u := c.N+Q*c.m
  obtain ⟨i,low,high,jump⟩ := bad u (by unfold u; omega) (by unfold u; omega)
  have grown : c.K*(2*c.N) ≤ a u := by
    have t := growth Q (le_refl _)
    unfold Q at t
    rw [Nat.mul_assoc] at t
    exact Nat.le_of_mul_le_mul_left t c.K_pos
  have before := h.inc.monotone low
  have crude := h.crude i
  have cheap : gap a i ≤ 2*(2*c.N) := by unfold u at high; omega
  have cap := Nat.mul_le_mul_left c.K cheap
  rw [show c.K*(2*(2*c.N)) = 2*(c.K*(2*c.N)) by ring] at cap
  omega

theorem Greedy.stable (h : c.Greedy a) (n : ℕ) (hn : 2*c.N ≤ n) :
    c.r ≤ n ∧ c.Ready a n ∧ c.Small a n := by
  obtain ⟨s,lo,hi,start⟩ := h.seed
  have lm : c.m ≤ c.N :=
    le_trans (Nat.le_mul_of_pos_left c.m (Nat.succ_pos (c.K*c.K))) (le_max_right _ _)
  have lim : c.K*(c.H+1) ≤ c.N := le_max_left _ _
  have forever (t : ℕ) (st : s ≤ t) : c.Ready a t := by
    induction st with
    | refl => exact start
    | @step i si ih =>
      have step : s ≤ i := si
      have r : c.r ≤ i := by unfold m at lm; omega
      have big : c.K*(c.H+1) ≤ a i := by have := h.index_le i; omega
      intro j jl jr
      by_cases e : j = i
      · rw [e]; exact h.propagate r big ih
      exact ih j (by omega) (by omega)
  have r : c.r ≤ n := by unfold m at lm; omega
  have ready := forever n (by omega)
  exact ⟨r,ready,h.propagate r (by have := h.index_le n; omega) ready⟩

/-- Beyond a uniform cutoff every skipped candidate was forbidden earlier. -/
theorem Greedy.eventual_old (h : c.Greedy a) (hn : 2*c.N ≤ n)
    (l : a n < x) (r : x < a (n+1)) : c.OldHit a n x := by
  obtain ⟨nr,ok,small⟩ := h.stable n hn
  have spanBound : x-a n ≤ gap a n := by unfold gap; omega
  exact h.old_only nr ok l r ((Nat.mul_le_mul_left c.K spanBound).trans small)

/-- An explicit bound depends only on the coefficients, even with mixed signs. -/
theorem Greedy.bounded (h : c.Greedy a) (n : ℕ) : gap a n ≤ c.bound := by
  induction n using Nat.strongRecOn with
  | ind n prior =>
    by_cases late : 2*c.N ≤ n
    · by_contra big
      apply h.no_block (show c.H ≤ c.bound from le_max_left _ _) (Or.inr prior)
      intro x l r
      apply h.eventual_old late l
      unfold gap at big
      omega
    · have t := h.crude n
      unfold bound
      omega

theorem bounded_gaps (c : Form) :
    ∃ G : ℕ, ∀ a : Stream, c.Greedy a → ∀ n : ℕ, a (n+1) ≤ a n + G := by
  refine ⟨c.bound,?_⟩
  intro a h n
  have b := h.bounded n
  unfold gap at b
  omega


/- Existence. No search through candidate terms is required. -/
def offset (c : Form) (a : Stream) (n : ℕ) : ℤ :=
  ∑ i ∈ range c.r, c.w i * a (n-i)

theorem unbounded_mul {b : ℤ} (hb : b ≠ 0) (x : ℕ) :
    (x:ℤ) ≤ |b * (x:ℤ)| := by
  have one : (1:ℤ) ≤ |b| := by
    have := abs_pos.mpr hb
    omega
  rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ (x:ℤ))]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right one (show 0 ≤ (x:ℤ) by omega)

/-- The only way an extension can fail is that every candidate forbids itself. -/
theorem can_extend (c : Form) (a : Stream) (n : ℕ) :
    (∃ x, c.Allowed a n x) ↔ c.t ≠ 1 ∨ c.offset a n ≠ 0 := by
  constructor
  · rintro ⟨x,h⟩
    by_cases e : c.t = 1
    · right
      intro z
      have t := h.2.2.1
      change c.t * (x:ℤ) + c.offset a n ≠ x at t
      simp [e,z] at t
    · exact Or.inl e
  · intro good
    let b := c.offset a n
    let f := fun j => a j + (c.old a j).natAbs
    let M := (range (n+1)).sup f
    let x := M + b.natAbs + 1
    have sm (j : ℕ) (le : j ≤ n) : a j + (c.old a j).natAbs ≤ M :=
      le_sup (f := f) (mem_range.mpr (by omega))
    have bound : M + b.natAbs < x := by unfold x; omega
    refine ⟨x,by have := sm n (le_refl _); omega,?_,?_,?_⟩
    · rintro ⟨j,_,le,eq⟩
      have t := sm j le
      rw [eq] at t
      omega
    · intro eq
      change c.t * (x:ℤ) + b = x at eq
      by_cases one : c.t = 1
      · have nz : b ≠ 0 := good.resolve_left (not_not.mpr one)
        rw [one,one_mul] at eq
        omega
      have t := unbounded_mul (show c.t-1 ≠ 0 by omega) x
      rw [show (c.t-1)*(x:ℤ) = -b by linarith,abs_neg,← Int.natCast_natAbs] at t
      omega
    · intro j _ le eq
      change c.t * (x:ℤ) + b = a j at eq
      have t := unbounded_mul c.active x
      rw [show c.t * (x:ℤ) = a j - b by linarith,← Int.natCast_natAbs] at t
      have := sm j le
      omega

def past (a : Stream) (n : ℕ) : Stream := fun i => if i ≤ n then a i else 0

theorem past_value (c : Form) (a : Stream) (e : j ≤ n) (x : ℕ) :
    c.value (past a n) j x = c.value a j x := by
  unfold value
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [past,ite_eq_left (show j-i ≤ n by omega)]

theorem past_allowed (c : Form) (a : Stream) (n x : ℕ) :
    c.Allowed (past a n) n x ↔ c.Allowed a n x := by
  have block : c.OldHit (past a n) n x ↔ c.OldHit a n x := by
    have e (j : ℕ) (hj : j ≤ n) : c.old (past a n) j = c.old a j := by
      rw [old,old,past_value _ _ (by omega : j-1 ≤ n)]
      simp [past,hj]
    constructor <;> rintro ⟨j,l,r,q⟩ <;> exact ⟨j,l,r,by simpa only [e j r] using q⟩
  have early : (∀ j, 1 ≤ j → j ≤ n → c.value a n x ≠ (past a n j:ℤ)) ↔
      ∀ j, 1 ≤ j → j ≤ n → c.value a n x ≠ (a j:ℤ) := by
    constructor <;> intro h j l r <;> simpa [past,r] using h j l r
  rw [Allowed,Allowed,block,past_value _ _ (le_refl n),early]
  simp [past]

open Classical in
def pick (c : Form) (a : Stream) (n : ℕ) : ℕ :=
  if h : ∃ x, c.Allowed a n x then Nat.find h else 0

def generate (c : Form) (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | n+1 => if n < c.r then n+1 else
      c.pick (fun i => if _h : i ≤ n then c.generate i else 0) n
termination_by k

theorem generate_next (c : Form) (hn : c.r ≤ n) :
    c.generate (n+1) = c.pick (past c.generate n) n := by
  rw [generate,ite_eq_right (by omega : ¬ n < c.r)]
  congr 2

theorem infinite_of_last_ne_one (c : Form) (ne : c.t ≠ 1) : c.Greedy c.generate := by
  classical
  have works (n : ℕ) : ∃ x, c.Allowed (past c.generate n) n x :=
    (c.can_extend _ _).mpr (.inl ne)
  constructor
  · rintro (_ | n) le
    · rw [generate]
    · rw [generate,ite_eq_left (by omega : n < c.r)]
  · intro n nr
    rw [c.generate_next nr,← past_allowed,pick,dite_eq_left (works n)]
    exact Nat.find_spec (works n)
  · intro n x nr ok
    rw [c.generate_next nr,pick,dite_eq_left (works n)]
    exact Nat.find_min' (works n) ((past_allowed _ _ _ _).mpr ok)

end Form

#print axioms Form.Greedy.crude
#print axioms Form.Greedy.no_block
#print axioms Form.Greedy.eventual_old
#print axioms Form.Greedy.bounded
#print axioms Form.bounded_gaps
#print axioms Form.can_extend
#print axioms Form.infinite_of_last_ne_one

end
end Gaps

