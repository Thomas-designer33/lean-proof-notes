/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Several signed linear expressions, including a critical case.
  The first bound looks only at the sum of reciprocal coefficient sums.
  At equality, missing congruence classes force extra gaps inside old
  windows. These defects consume part of the same counting budget.
-/
module
public import BoundedGaps
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Gaps
open Finset Form
noncomputable section

structure Family where
  size : ℕ
  f : Fin size → Form

namespace Family

/-- Index zero is only a sentinel. Each test starts at its own window size. -/
structure Run (E : Family) (a : Stream) : Prop where
  zero : a 0 = 0
  inc : StrictMono a
  accepts : ∀ n i, (E.f i).r ≤ n → (E.f i).Allowed a n (a (n+1))
  least : ∀ n x, a n < x → (∀ i, (E.f i).r ≤ n → (E.f i).Allowed a n x) →
    a (n+1) ≤ x

variable {E : Family} {c : Form} {a : Stream} {i j n u v x y R d : ℕ}

def C (E : Family) := 2*E.size+1
def M (E : Family) := 1 + ∑ i, (E.f i).m
def scale (E : Family) := 1 + ∑ i, (E.f i).K
def baseOf (c : Form) := c.S.toNat
def P (E : Family) := ∏ i, baseOf (E.f i)
def w (E : Family) (i : Fin E.size) := E.P / baseOf (E.f i)
def W (E : Family) := ∑ i, E.w i
def densityCost (E : Family) : ℚ := ∑ i, (1:ℚ) / baseOf (E.f i)

theorem base_cast (c : Form) : (baseOf c : ℤ) = c.S := by
  have s : 2 ≤ c.S := c.expanding
  exact Int.toNat_of_nonneg (by omega)

theorem base_ge (c : Form) : 2 ≤ baseOf c := by
  have s : 2 ≤ c.S := c.expanding
  have := base_cast c
  omega

theorem P_pos (E : Family) : 0 < E.P :=
  prod_pos fun i _ => lt_of_lt_of_le (by decide : 0 < 2) (base_ge (E.f i))

theorem weight_eq (E : Family) (i : Fin E.size) : E.w i * baseOf (E.f i) = E.P :=
  Nat.div_mul_cancel (dvd_prod_of_mem _ (mem_univ i))

theorem w_pos (E : Family) (i : Fin E.size) : 0 < E.w i :=
  Nat.pos_of_mul_pos_right ((E.weight_eq i).symm ▸ E.P_pos)

theorem scale_pos (E : Family) : 0 < E.scale := by unfold scale; omega
theorem M_pos (E : Family) : 0 < E.M := by unfold M; omega

theorem m_le (E : Family) (i : Fin E.size) : (E.f i).m ≤ E.M := by
  have := single_le_sum (f := fun i => (E.f i).m) (fun i _ => Nat.zero_le _) (mem_univ i)
  unfold M
  omega

theorem K_le (E : Family) (i : Fin E.size) : (E.f i).K ≤ E.scale := by
  have := single_le_sum (f := fun i => (E.f i).K) (fun i _ => Nat.zero_le _) (mem_univ i)
  unfold scale
  omega

theorem total (E : Family) : (E.P:ℚ) * E.densityCost = E.W := by
  unfold W densityCost
  rw [Finset.mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  have pos : (0:ℚ) < baseOf (E.f i) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (base_ge (E.f i))
  rw [← mul_div_assoc, mul_one, div_eq_iff pos.ne']
  exact_mod_cast (E.weight_eq i).symm

theorem Run.spacing (h : E.Run a) (e : i ≤ j) : a i + (j-i) ≤ a j := by
  induction e with
  | refl => omega
  | @step k lo ih =>
    have : i ≤ k := lo
    have t := h.inc (Nat.lt_succ_self k)
    omega

theorem Run.index_le (h : E.Run a) (n : ℕ) : n ≤ a n := by
  have t := h.spacing (Nat.zero_le n)
  omega

theorem same_candidate (ok : c.Allowed a n (a (n+1)))
    (p : c.value a n x = (x:ℤ)) (q : c.value a n y = (y:ℤ)) : x = y := by
  have ok := ok.2.2.1
  unfold value at *
  have non : c.t - 1 ≠ 0 := by
    intro e
    rw [show c.t = 1 by omega,one_mul] at p ok
    omega
  have e : (c.t-1)*(x:ℤ) = (c.t-1)*(y:ℤ) := by linarith
  exact_mod_cast (mul_left_cancel₀ non e)

open Classical in
def rejected (c : Form) (a : Stream) (n : ℕ) :=
  (Ioo (a n) (a (n+1))).filter (fun x => c.r ≤ n ∧ ¬c.Allowed a n x)

theorem Run.rejected_count (h : E.Run a) (e : Fin E.size) (n : ℕ) :
    (rejected (E.f e) a n).card ≤ 2*n+1 := by
  classical
  let c := E.f e
  change (rejected c a n).card ≤ _
  by_cases nr : c.r ≤ n
  · let xs := rejected c a n
    let past := (Icc c.m n).image (fun j => (c.old a j).toNat)
    let fixed := xs.filter (fun x => c.value a n x = (x:ℤ))
    let back := xs.filter (fun x => ∃ j, 1 ≤ j ∧ j ≤ n ∧ c.value a n x = (a j:ℤ))
    have p : past.card ≤ n := by
      have := c.m_pos
      exact card_image_le.trans (by rw [Nat.card_Icc]; omega)
    have q : fixed.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact same_candidate (h.accepts n e nr) (mem_filter.mp hx).2 (mem_filter.mp hy).2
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
      have l := (mem_Ioo.mp (mem_filter.mp hx).1).1
      have failed := (mem_filter.mp hx).2.2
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
      exact failed (show c.Allowed a n x from ⟨l,blocked,self,
        fun j lo hi e => miss ⟨j,lo,hi,e⟩⟩)
    have b := card_le_card sub
    have b₁ := card_union_le past fixed
    have b₂ := card_union_le (past ∪ fixed) back
    unfold xs at b
    omega
  · simp [rejected,nr]

theorem Run.crude (h : E.Run a) (n : ℕ) : gap a n ≤ E.C*(n+1) := by
  classical
  let sets := fun i => rejected (E.f i) a n
  have sub : Ioo (a n) (a (n+1)) ⊆ univ.biUnion sets := by
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Ioo.mp hx
    by_contra miss
    apply not_le.mpr hi
    apply h.least n x lo
    intro i active
    by_contra fail
    exact miss (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,active,fail⟩⟩)
  have cnt := ((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_sum (fun i _ => h.rejected_count i n))
  rw [Nat.card_Ioo] at cnt
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at cnt
  unfold gap C
  exact le_trans (show a (n+1) - a n ≤ E.size*(2*n+1)+1 by omega) (by nlinarith)

/-- A linear expression lies near S times its endpoint. The error
    pays only for the span of this particular window. -/
theorem Run.approx (h : E.Run a) (hx : a n ≤ x) :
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

theorem Run.old_approx (h : E.Run a) (j : ℕ) :
    |c.old a j - c.S * a j| ≤ (c.L:ℤ) * c.span a j := by
  have lo := h.inc.monotone (show j-c.m ≤ j by omega)
  rw [span,Nat.cast_sub lo,old,show j-c.m=j-1-c.r by unfold m; omega]
  exact h.approx (c := c) (h.inc.monotone (by omega))


theorem Run.separate (h : E.Run a) (l : i ∈ c.hits a n R)
    (r : j ∈ c.hits a n R) (li : c.span a i ≤ d) (lj : c.span a j ≤ d) :
    baseOf c*a j + 1 ≤ baseOf c*a i + R + 2*c.L*d := by
  have lhs := (hit_info l).2.1
  have rhs := (hit_info r).2.2
  have apr (u : ℕ) (hu : c.span a u ≤ d) :
      |c.old a u - c.S * a u| ≤ (c.L:ℤ)*d :=
    (h.old_approx (c := c) u).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by omega))
  have ll := (abs_le.mp (apr i li)).2
  have rr := (abs_le.mp (apr j lj)).1
  have t : (baseOf c:ℤ)*a j + 1 ≤ (baseOf c:ℤ)*a i + R + 2*(c.L:ℤ)*d := by
    rw [base_cast]
    linarith
  exact_mod_cast t

/-- Color windows by the residue of the last index. Windows of one color
    have disjoint half-open spans. Charge d integer positions to each. -/
theorem Run.packing (h : E.Run a) (T : Finset ℕ) (d U : ℕ)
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

/-- Index excess counts how many positive integers were skipped up to a j. -/
def excess (a : Stream) (j : ℕ) := a j - j

theorem Run.excess_mono (h : E.Run a) : Monotone (excess a) := by
  intro i j le
  have := h.spacing le
  unfold excess
  omega

def defects (c : Form) (a : Stream) (T : Finset ℕ) :=
  T.filter (fun j => c.m < c.span a j)

/-- A non-consecutive window forces a strict rise of the excess.
    At each excess level there are at most m such endpoints. -/
theorem Run.defects_le (h : E.Run a) {T : Finset ℕ}
    (sub : T ⊆ Icc i j) (c : Form) :
    (defects c a T).card ≤ (excess a j+1-excess a i)*c.m := by
  let f := fun k => (excess a k,k % c.m)
  have rise (u v : ℕ) (vb : v ∈ defects c a T) (lt : u < v)
      (e : u % c.m = v % c.m) : excess a u < excess a v := by
    have step := eq_residue e lt
    have le := h.excess_mono (show u ≤ v-c.m by omega)
    have d := (mem_filter.mp vb).2
    have low := h.index_le (v-c.m)
    have high := h.index_le v
    unfold span at d
    unfold excess at *
    omega
  have map : Set.MapsTo f (defects c a T)
      (Icc (excess a i) (excess a j) ×ˢ range c.m : Finset _) := by
    intro k hk
    obtain ⟨l,r⟩ := mem_Icc.mp (sub (mem_filter.mp hk).1)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h.excess_mono l,h.excess_mono r⟩,
      mem_range.mpr (Nat.mod_lt _ c.m_pos)⟩
  have inj : Set.InjOn f (defects c a T) := by
    intro u hu v hv eq
    have q : excess a u = excess a v ∧ u % c.m = v % c.m := Prod.mk.inj eq
    rcases Nat.lt_trichotomy u v with lt | same | gt
    · exact False.elim ((rise _ _ hv lt q.2).ne q.1)
    · exact same
    · exact False.elim ((rise _ _ hu gt q.2.symm).ne q.1.symm)
  have cnt := card_le_card_of_injOn f map inj
  rwa [card_product,card_range,Nat.card_Icc] at cnt

/-- Charge both the short hits and a surcharge for their missing integers. -/
theorem Run.short_cost (h : E.Run a) {T : Finset ℕ} {M : ℕ} (hm : c.m ≤ M)
    (sub : T ⊆ c.hits a n R) (cheap : ∀ j ∈ T, c.span a j ≤ d) :
    baseOf c * (M*T.card + (defects c a T).card) ≤
      M * (R + 2*c.L*d + 2*baseOf c) := by
  by_cases ne : T.Nonempty
  · let i := T.min' ne
    let j := T.max' ne
    have left : i ∈ T := T.min'_mem ne
    have right : j ∈ T := T.max'_mem ne
    have seg : T ⊆ Icc i j := fun u hu => mem_Icc.mpr ⟨T.min'_le u hu,T.le_max' u hu⟩
    have le : i ≤ j := (mem_Icc.mp (seg left)).2
    have len := card_le_card seg
    rw [Nat.card_Icc] at len
    have fee := (h.defects_le seg c).trans (Nat.mul_le_mul_left _ hm)
    rw [Nat.mul_comm _ M] at fee
    have size : T.card + (excess a j+1-excess a i) ≤ a j - a i + 2 := by
      have mono := h.excess_mono le
      have il := h.index_le i
      have jl := h.index_le j
      unfold excess at *
      omega
    have sep := h.separate (sub left) (sub right) (cheap _ left) (cheap _ right)
    have span_le : baseOf c * (a j - a i + 2) ≤ R + 2*c.L*d + 2*baseOf c := by
      rw [Nat.mul_add,Nat.mul_sub,Nat.mul_comm _ 2]
      omega
    calc
      _ ≤ baseOf c * (M*T.card + M*(excess a j+1-excess a i)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left fee _)
      _ = baseOf c * (M*(T.card + (excess a j+1-excess a i))) := by ring
      _ ≤ baseOf c * (M*(a j - a i+2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
      _ = M*(baseOf c * (a j - a i+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ span_le
  · simp [not_nonempty_iff_eq_empty.mp ne,defects]


/-- Both a relatively large gap and a first record force the same bound
    on the diameter of every old window that can hit the proposed block. -/
theorem Run.diameter (h : E.Run a)
    (ck : c.K ≤ E.scale) (caseBound : a n ≤ E.scale*R ∨ ∀ k, k < n → gap a k ≤ R)
    (l : i ∈ c.hits a n R) (r : j ∈ c.hits a n R) :
    a j ≤ a (i-c.m) + E.scale*R := by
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
  have mult : a j-a i ≤ baseOf c*(a j-a i) :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide : 0 < 2) (base_ge c))
  rw [Nat.mul_sub] at mult
  have mul : c.m*R ≤ c.L*(c.m*R) := Nat.le_mul_of_pos_left _ c.L_pos
  have mul' : R ≤ c.m*R := Nat.le_mul_of_pos_left _ c.m_pos
  have k : c.K*R = 8*(c.L*(c.m*R)) := by unfold K; ring
  have big := Nat.mul_le_mul_right R ck
  rw [show 2*c.L*(c.m*R) = 2*(c.L*(c.m*R)) by ring] at sep
  unfold span at bi
  omega

def factor (E : Family) := 2*(E.size+1)
def D (E : Family) := E.factor * E.P * (E.M+1) * (E.scale * E.M)
def fee (E : Family) (e : Fin E.size) :=
  E.w e * E.M * (2*(E.f e).L * E.D + 2*baseOf (E.f e))
def J (E : Family) := ∑ i, E.fee i
def H (E : Family) := 2*(E.J+E.P)+1

def broken (c : Form) (a : Stream) (n R : ℕ) :=
  defects c a (c.hits a n R)

theorem Run.cost (h : E.Run a) (e : Fin E.size)
    (caseBound : a n ≤ E.scale*R ∨ ∀ k, k < n → gap a k ≤ R) :
    E.factor * E.P * (E.M * ((E.f e).hits a n R).card + (broken (E.f e) a n R).card) ≤
      E.factor * (E.w e * (E.M*R) + E.fee e) + R := by
  let c := E.f e
  let T := c.hits a n R
  let short := T.filter (fun j => c.span a j ≤ E.D)
  let long := T.filter (fun j => ¬ c.span a j ≤ E.D)
  have packed := h.packing (c := c) long E.D (E.scale*R)
    (fun j hj => Nat.lt_of_not_ge (mem_filter.mp hj).2)
    (fun _ hi _ hj => h.diameter (E.K_le e) caseBound (mem_filter.mp hi).1 (mem_filter.mp hj).1)
  have few : E.factor * E.P * ((E.M+1)*long.card) ≤ R := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos E.scale_pos E.M_pos)
    rw [show E.factor * E.P * ((E.M+1)*long.card) * (E.scale*E.M) =
          long.card * E.D by unfold D; ring, show R*(E.scale*E.M) = E.scale*R*E.M by ring]
    exact packed.trans (Nat.mul_le_mul_left _ (E.m_le e))
  have cs : baseOf c * (E.M * short.card + (defects c a short).card) ≤
      E.M * (R + 2*c.L*E.D + 2*baseOf c) :=
    h.short_cost (E.m_le e) (filter_subset _ _) (fun _ hm => (mem_filter.mp hm).2)
  have ws : E.P * (E.M * short.card + (defects c a short).card) ≤
      E.w e * (E.M*R) + E.fee e := by
    have t := Nat.mul_le_mul_left (E.w e) cs
    rw [← Nat.mul_assoc,show E.w e * baseOf c = E.P from E.weight_eq e] at t
    refine t.trans (le_of_eq ?_)
    unfold fee c
    ring
  have split : short.card + long.card = T.card :=
    card_filter_add_card_filter_not (s := T) _
  have sub : defects c a T ⊆ defects c a short ∪ long := by
    intro j hj
    obtain ⟨m,b⟩ := mem_filter.mp hj
    by_cases t : c.span a j ≤ E.D
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨m,t⟩,b⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨m,t⟩))
  have sur := (card_le_card sub).trans (card_union_le _ _)
  have bd : E.M*T.card + (defects c a T).card ≤
      E.M*short.card + (defects c a short).card + (E.M+1)*long.card := by
    rw [← split,Nat.mul_add,Nat.add_mul,one_mul]
    omega
  refine (Nat.mul_le_mul_left (E.factor*E.P) bd).trans ?_
  rw [Nat.mul_add, Nat.mul_assoc E.factor E.P (E.M*short.card + _)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ws) few


/-- On consecutive input integers ending in z, the output is S*z - shift. -/
def shift (c : Form) : ℤ := ∑ i ∈ range c.r, c.w i * ((i:ℤ)+1)

def Misses (E : Family) : Prop :=
  ∃ r : ℤ, ∀ i (z : ℤ), (E.f i).S*z - shift (E.f i) ≠ r

def Fits (E : Family) : Prop := E.W < E.P ∨ (E.W ≤ E.P ∧ E.Misses)

def Covered (E : Family) (a : Stream) (n R : ℕ) : Prop :=
  ∀ x, a n < x → x ≤ a n + R → ∃ i, (E.f i).OldHit a n x

theorem Run.straight (h : E.Run a) (mj : c.m ≤ j) (t : c.span a j ≤ c.m) :
    c.old a j = c.S * (a j:ℤ) - shift c := by
  have affine (i : ℕ) (hi : i ∈ range c.r) :
      (a (j-1-i):ℤ) = (a j:ℤ) - ((i:ℤ)+1) := by
    have ir := mem_range.mp hi
    have il : j-c.m ≤ j-1-i := by unfold m; omega
    have l := h.spacing il
    have r := h.spacing (show j-1-i ≤ j by omega)
    unfold span at t
    unfold m at *
    omega
  rw [old,value,S,shift,add_mul,Finset.sum_mul,add_sub_assoc,← Finset.sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [affine i hi,mul_sub]

theorem Misses.periodic (miss : E.Misses) (y : ℕ) :
    ∃ x : ℕ, y < x ∧ x ≤ y+E.P ∧
      ∀ k : ℕ, ∀ i (z : ℤ), (E.f i).S*z - shift (E.f i) ≠ (x:ℤ) + E.P*(k:ℤ) := by
  obtain ⟨r,bad⟩ := miss
  let d : ℤ := r - ((y:ℤ)+1)
  let p : ℤ := E.P
  have pos : 0 < p := by unfold p; exact_mod_cast E.P_pos
  have low := Int.emod_nonneg d pos.ne'
  have hi := Int.emod_lt_of_pos d pos
  let x := y+1+(d%p).toNat
  have top : x ≤ y + E.P := by unfold x; have pe : p = (E.P:ℤ) := rfl; omega
  refine ⟨x,by unfold x; omega,top,?_⟩
  intro k i z eq
  let q := (k:ℤ) - d/p
  have id : (x:ℤ) + (E.P:ℤ)*k = r + p*q := by
    change (x:ℤ) + p*k = _
    unfold x q
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg low]
    have div := Int.emod_add_mul_ediv d p
    rw [mul_sub]
    unfold d at *
    omega
  have p_eq : p = (E.f i).S * (E.w i:ℤ) := by
    unfold p
    rw [← base_cast,mul_comm]
    exact_mod_cast (E.weight_eq i).symm
  apply bad i (z - (E.w i:ℤ)*q)
  rw [id,p_eq] at eq
  linarith

def numHits (E : Family) (a : Stream) (n R : ℕ) := ∑ i, ((E.f i).hits a n R).card
def numBad (E : Family) (a : Stream) (n R : ℕ) := ∑ i, (broken (E.f i) a n R).card

theorem Covered.hit_le (allhit : E.Covered a n R) : R ≤ E.numHits a n R := by
  let vals := fun i => ((E.f i).hits a n R).image (fun j => ((E.f i).old a j).toNat)
  have sub : Ioc (a n) (a n+R) ⊆ univ.biUnion vals := by
    intro x hx
    obtain ⟨l,r⟩ := mem_Ioc.mp hx
    obtain ⟨i,j,lo,hi,eq⟩ := allhit x l r
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
      ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,?_⟩,by simp [eq]⟩⟩
    rw [eq]
    omega
  have t := (card_le_card sub).trans card_biUnion_le
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at t
  exact t.trans (sum_le_sum fun _ _ => card_image_le)

theorem Run.bad_le (h : E.Run a) (allhit : E.Covered a n R) (miss : E.Misses) :
    R ≤ E.P * E.numBad a n R + E.P := by
  obtain ⟨x,lo,hi,absent⟩ := miss.periodic (a n)
  let vals := fun i => (broken (E.f i) a n R).image (fun j => ((E.f i).old a j).toNat)
  let f := fun k : ℕ => x + E.P*k
  have inj : Function.Injective f :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left E.P_pos (Nat.add_left_cancel e)
  have sub : (range (R/E.P)).image f ⊆ univ.biUnion vals := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    have kp := (Nat.mul_le_mul_left E.P (show k+1 ≤ R/E.P from mem_range.mp hk)).trans
      (Nat.mul_div_le R E.P)
    rw [Nat.mul_add,Nat.mul_one] at kp
    have l : a n < f k := by unfold f; omega
    have r : f k ≤ a n + R := by unfold f; omega
    obtain ⟨i,j,low,high,eq⟩ := allhit _ l r
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
      ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨low,high⟩,?_⟩,?_⟩,by simp [eq]⟩⟩
    · rw [eq]; omega
    · by_contra fail
      have g := h.straight low (Nat.le_of_not_lt fail)
      apply absent k i (a j)
      rw [← g,eq]
      simp [f]
  have t := (card_le_card sub).trans card_biUnion_le
  rw [card_image_of_injective _ inj,card_range] at t
  have paid : R/E.P ≤ E.numBad a n R := t.trans (sum_le_sum fun _ _ => card_image_le)
  have scaled := Nat.mul_le_mul_left E.P paid
  have rem := Nat.mod_lt R E.P_pos
  have div := Nat.mod_add_div R E.P
  omega


theorem Run.no_block (h : E.Run a) (ok : E.Fits) (big : E.H ≤ R)
    (caseBound : a n ≤ E.scale*R ∨ ∀ k, k < n → gap a k ≤ R)
    (allhit : E.Covered a n R) : False := by
  have bill : E.factor * E.P * (E.M * E.numHits a n R + E.numBad a n R) ≤
      E.factor * (E.W*(E.M*R) + E.J) + E.size*R := by
    have t := sum_le_sum (s := univ) fun e _ => h.cost e caseBound
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at t
    exact t
  have principal := Nat.mul_le_mul_left E.M allhit.hit_le
  have extra : E.W*(E.M*R)+R ≤ E.P*(E.M*E.numHits a n R + E.numBad a n R) + E.P := by
    rcases ok with low | ⟨le,miss⟩
    · have slack := Nat.mul_le_mul_right (E.M*R) (show E.W+1 ≤ E.P from low)
      rw [Nat.add_mul,one_mul] at slack
      have large := Nat.le_mul_of_pos_left R E.M_pos
      have cap := Nat.mul_le_mul_left E.P principal
      rw [Nat.mul_add E.P]
      omega
    · have cap := Nat.mul_le_mul le principal
      have need := h.bad_le allhit miss
      rw [Nat.mul_add E.P]
      omega
  have net : E.factor*R ≤ E.factor*(E.J+E.P) + E.size*R := by
    have t := Nat.mul_le_mul_left E.factor extra
    rw [Nat.mul_add,Nat.mul_add E.factor _ E.P,← Nat.mul_assoc E.factor E.P] at t
    rw [Nat.mul_add E.factor] at bill ⊢
    omega
  unfold H at big
  have loss := Nat.mul_lt_mul_of_pos_left (show 2*(E.J+E.P) < R by omega)
    (Nat.succ_pos E.size)
  unfold factor at net
  nlinarith

/-- All forms share a single test for a sufficiently short extension. -/
def Small (E : Family) (a : Stream) (i : ℕ) := E.scale * gap a i ≤ 2*a i

def Ready (E : Family) (a : Stream) (n : ℕ) :=
  ∀ i, n-E.M ≤ i → i < n → E.Small a i

/-- Once recent gaps are small, a short forward trial cannot hit a past
    term or itself. It is enough to test the old forbidden values. -/
theorem Run.forward (h : E.Run a) (ok : c.Ready a n)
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
  have lower := (abs_le.mp (h.approx (c := c) l.le)).1
  have low := h.inc.monotone (show n-c.r ≤ n by omega)
  have cast : (c.L:ℤ) * ((x:ℤ)-a (n-c.r)) < (x:ℤ) := by
    rw [← Nat.cast_sub (show a (n-c.r) ≤ x by omega)]
    exact_mod_cast okLen
  have strong := mul_le_mul_of_nonneg_right (show 2 ≤ c.S from c.expanding)
    (show 0 ≤ (x:ℤ) by omega)
  linarith

theorem Run.old_only (h : E.Run a) (ok : E.Ready a n)
    (l : a n < x) (r : x < a (n+1)) (safe : E.scale*(x-a n) ≤ 2*a n) :
    ∃ i, (E.f i).OldHit a n x := by
  by_contra miss
  apply (not_le.mpr r)
  apply h.least n x l
  intro i _
  have recent : (E.f i).Ready a n := by
    intro j jl jr
    have m := E.m_le i
    unfold Form.m at m
    exact (Nat.mul_le_mul_right _ (E.K_le i)).trans (ok _ (by omega) jr)
  have ahead := h.forward recent l ((Nat.mul_le_mul_right _ (E.K_le i)).trans safe)
  refine ⟨l,fun old => miss ⟨i,old⟩,ne_of_gt ahead,?_⟩
  intro j _ upper
  have := h.inc.monotone upper
  omega

/-- A marked interval generates the next small gap. -/
theorem Run.propagate (h : E.Run a) (fits : E.Fits)
    (large : E.scale * (E.H+1) ≤ a n) (ok : E.Ready a n) : E.Small a n := by
  let R := (2*a n)/E.scale
  have kp := E.scale_pos
  have h₁ : E.scale*R ≤ 2*a n := Nat.mul_div_le _ _
  have h₂ : 2*a n < E.scale*R+E.scale := by
    have rem := Nat.mod_lt (2*a n) kp
    have eq := Nat.mod_add_div (2*a n) E.scale
    unfold R
    omega
  rw [Nat.mul_add,Nat.mul_one] at large
  have nR : a n ≤ E.scale*R := by omega
  have b : E.H ≤ R := Nat.le_of_mul_le_mul_left (by omega) kp
  by_contra gapBig
  unfold Small at gapBig
  have less : R < gap a n := Nat.lt_of_mul_lt_mul_left (h₁.trans_lt (lt_of_not_ge gapBig))
  apply h.no_block fits b (Or.inl nR)
  intro x l r
  unfold gap at less
  exact h.old_only ok l (by omega)
    ((Nat.mul_le_mul_left E.scale (show x-a n ≤ R by omega)).trans h₁)

/-- The cost of an initial block is linear even if new values point backwards. -/
def Q (E : Family) := E.scale * (E.scale * E.C)
def N (E : Family) := max (E.scale * (E.H+1)) ((E.Q+1)*E.M)
def bound (E : Family) := max E.H (E.C*(2*E.N))

theorem Run.seed (h : E.Run a) :
    ∃ n, E.N ≤ n ∧ n ≤ 2*E.N ∧ E.Ready a n := by
  let Q := E.Q
  have size : (Q+1)*E.M ≤ E.N := le_max_right _ _
  have room : Q*E.M + E.M ≤ E.N := by simpa only [Nat.add_mul,one_mul] using size
  by_contra fail
  have bad (u : ℕ) (lo : E.N ≤ u) (hi : u+E.M ≤ 2*E.N) :
      ∃ i, u ≤ i ∧ i < u+E.M ∧ 2*a i < E.scale * gap a i := by
    by_contra miss
    apply fail
    refine ⟨u+E.M,by omega,hi,?_⟩
    intro i il ir
    unfold Small
    by_contra big
    have u_le : u ≤ i := by omega
    exact miss ⟨i,u_le,ir,lt_of_not_ge big⟩
  have growth (j : ℕ) (le : j ≤ Q) :
      j * (2*E.N) ≤ E.scale * a (E.N+j*E.M) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (show j ≤ Q by omega)
      have lim := Nat.mul_le_mul_right E.M le
      rw [Nat.succ_mul] at lim
      let u := E.N+j*E.M
      obtain ⟨i,low,high,jump⟩ := bad u (by unfold u; omega) (by unfold u; omega)
      have before := h.inc.monotone low
      have after := h.inc.monotone (show i+1 ≤ u+E.M by omega)
      have at_i := h.index_le i
      have base : E.N ≤ u := by unfold u; omega
      have next := h.inc (show i < i+1 by omega)
      have reach : a u + gap a i ≤ a (u+E.M) := by unfold gap; omega
      have transfer := Nat.mul_le_mul_left E.scale reach
      rw [Nat.mul_add] at transfer
      rw [Nat.succ_mul j (2*E.N),Nat.succ_mul j E.M,← Nat.add_assoc E.N]
      change j*(2*E.N)+2*E.N ≤ E.scale * a (u+E.M)
      change j*(2*E.N) ≤ E.scale * a u at prev
      omega
  let u := E.N+Q*E.M
  obtain ⟨i,low,high,jump⟩ := bad u (by unfold u; omega) (by unfold u; omega)
  have grown : E.scale * E.C * (2*E.N) ≤ a u := by
    have t := growth Q (le_refl _)
    change E.scale * (E.scale * E.C) * (2*E.N) ≤ E.scale * a u at t
    rw [Nat.mul_assoc] at t
    exact Nat.le_of_mul_le_mul_left t E.scale_pos
  have before := h.inc.monotone low
  have cheap := (h.crude i).trans (Nat.mul_le_mul_left E.C (show i+1 ≤ 2*E.N by
    unfold u at high
    omega))
  have cap := Nat.mul_le_mul_left E.scale cheap
  rw [← Nat.mul_assoc] at cap
  omega

theorem Run.stable (h : E.Run a) (fits : E.Fits) (n : ℕ) (hn : 2*E.N ≤ n) :
    E.Ready a n ∧ E.Small a n := by
  obtain ⟨s,lo,hi,start⟩ := h.seed
  have lim : E.scale*(E.H+1) ≤ E.N := le_max_left _ _
  have forever (t : ℕ) (st : s ≤ t) : E.Ready a t := by
    induction st with
    | refl => exact start
    | @step i si ih =>
      have step : s ≤ i := si
      have big : E.scale*(E.H+1) ≤ a i := by have := h.index_le i; omega
      intro j jl jr
      by_cases e : j = i
      · rw [e]; exact h.propagate fits big ih
      exact ih j (by omega) (by omega)
  have ready := forever n (by omega)
  exact ⟨ready,h.propagate fits (by have := h.index_le n; omega) ready⟩

theorem Run.eventual_old (h : E.Run a) (fits : E.Fits) (hn : 2*E.N ≤ n)
    (l : a n < x) (r : x < a (n+1)) : ∃ i, (E.f i).OldHit a n x := by
  obtain ⟨ok,small⟩ := h.stable fits n hn
  have band : x-a n ≤ gap a n := by unfold gap; omega
  exact h.old_only ok l r ((Nat.mul_le_mul_left E.scale band).trans small)

/-- Uniform in the sequence. All constants depend only on the family. -/
theorem Run.bounded (h : E.Run a) (fits : E.Fits) (n : ℕ) : gap a n ≤ E.bound := by
  induction n using Nat.strongRecOn with
  | ind n prior =>
    by_cases late : 2*E.N ≤ n
    · by_contra big
      apply h.no_block fits (show E.H ≤ E.bound from le_max_left _ _) (Or.inr prior)
      intro x l r
      apply h.eventual_old fits late l
      unfold gap at big
      omega
    · have t := (h.crude n).trans (Nat.mul_le_mul_left E.C (show n+1 ≤ 2*E.N by omega))
      exact t.trans (le_max_right _ _)

theorem fits_of_subcritical (low : E.densityCost < 1) : E.Fits := by
  left
  have pos : (0:ℚ) < E.P := by exact_mod_cast E.P_pos
  have t := mul_lt_mul_of_pos_left low pos
  rw [total, mul_one] at t
  exact_mod_cast t

theorem fits_of_critical (equal : E.densityCost = 1) (hole : E.Misses) : E.Fits := by
  refine Or.inr ⟨?_,hole⟩
  have t := E.total
  rw [equal,mul_one] at t
  exact_mod_cast le_of_eq t.symm

theorem subcritical (E : Family) (low : E.densityCost < 1) :
    ∃ G : ℕ, ∀ a, E.Run a → ∀ n, gap a n ≤ G :=
  ⟨E.bound,fun _ h => h.bounded (fits_of_subcritical low)⟩

theorem critical (E : Family) (equal : E.densityCost = 1) (hole : E.Misses) :
    ∃ G : ℕ, ∀ a, E.Run a → ∀ n, gap a n ≤ G :=
  ⟨E.bound,fun _ h => h.bounded (fits_of_critical equal hole)⟩


/- Existence. At a fixed stage the only fatal obstruction is an active
   form which identically sends a trial value to itself. -/
def Can (E : Family) (a : Stream) (n x : ℕ) : Prop :=
  a n < x ∧ ∀ i, (E.f i).r ≤ n → (E.f i).Allowed a n x

theorem extend_iff (E : Family) (a : Stream) (n : ℕ) :
    (∃ x, E.Can a n x) ↔
      ∀ i, (E.f i).r ≤ n → (E.f i).t ≠ 1 ∨ (E.f i).offset a n ≠ 0 := by
  constructor
  · rintro ⟨x,_,ok⟩ i act
    exact ((E.f i).can_extend a n).mp ⟨x,ok i act⟩
  · intro good
    let A := (range (n+1)).sup a
    let B := univ.sup (fun i => ((E.f i).offset a n).natAbs)
    let F := univ.sup (fun i => (range (n+1)).sup (fun j => ((E.f i).old a j).natAbs))
    let x := A+B+F+1
    have prev (j : ℕ) (le : j ≤ n) : a j ≤ A := le_sup (f := a) (mem_range.mpr (by omega))
    refine ⟨x,by have := prev n le_rfl; unfold x; omega,?_⟩
    intro i act
    let c := E.f i
    let b := c.offset a n
    have off : b.natAbs ≤ B := le_sup (f := fun j => ((E.f j).offset a n).natAbs) (mem_univ i)
    have bound : A + b.natAbs < x := by unfold x; omega
    change c.Allowed a n x
    refine ⟨by have := prev n le_rfl; omega,?_,?_,?_⟩
    · rintro ⟨j,_,le,eq⟩
      have left : (c.old a j).natAbs ≤ F :=
        (le_sup (f := fun j => (c.old a j).natAbs) (mem_range.mpr (by omega : j < n+1))).trans
          (le_sup (f := fun i => (range (n+1)).sup (fun j => ((E.f i).old a j).natAbs))
            (mem_univ i))
      rw [eq] at left
      unfold x at *
      omega
    · intro eq
      change c.t * (x:ℤ) + b = x at eq
      by_cases one : c.t = 1
      · have nz : b ≠ 0 := (good i act).resolve_left (not_not.mpr one)
        rw [one,one_mul] at eq
        omega
      have t := unbounded_mul (show c.t-1 ≠ 0 by omega) x
      rw [show (c.t-1)*(x:ℤ) = -b by linarith,abs_neg,← Int.natCast_natAbs] at t
      omega
    · intro j _ le eq
      change c.t * (x:ℤ) + b = a j at eq
      have t := unbounded_mul c.active x
      rw [show c.t * (x:ℤ) = a j - b by linarith,← Int.natCast_natAbs] at t
      have := prev j le
      omega

open Classical in
def chooseNext (E : Family) (a : Stream) (n : ℕ) :=
  if h : ∃ x, E.Can a n x then Nat.find h else 0

def generate (E : Family) (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | n+1 => E.chooseNext (fun i => if _h : i ≤ n then E.generate i else 0) n
termination_by k

theorem next_eq (E : Family) (n : ℕ) :
    E.generate (n+1) = E.chooseNext (past E.generate n) n := by
  rw [generate]
  congr 2

theorem can_past (E : Family) (a : Stream) (n x : ℕ) :
    E.Can (past a n) n x ↔ E.Can a n x := by
  simp only [Can,past_allowed,show past a n n = a n by simp [past]]

def Safe (E : Family) : Prop :=
  ∀ a : Stream, ∀ n, (∀ j, j ≤ n → j ≤ a j) →
    ∀ i, (E.f i).r ≤ n → (E.f i).t ≠ 1 ∨ (E.f i).offset a n ≠ 0

theorem infinite (safe : E.Safe) : E.Run E.generate := by
  classical
  have step (n : ℕ) (lo : ∀ j, j ≤ n → j ≤ E.generate j) :
      E.Can E.generate n (E.generate (n+1)) ∧
      ∀ x, E.Can E.generate n x → E.generate (n+1) ≤ x := by
    have ex := (E.extend_iff E.generate n).mpr (safe _ n lo)
    have ok : ∃ x, E.Can (past E.generate n) n x :=
      ex.imp (fun x h => (E.can_past _ n x).mpr h)
    rw [next_eq,chooseNext,dite_eq_left ok]
    exact ⟨(E.can_past _ _ _).mp (Nat.find_spec ok),fun x h =>
      Nat.find_min' ok ((E.can_past _ _ x).mpr h)⟩
  have le (n : ℕ) : ∀ j, j ≤ n → j ≤ E.generate j := by
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      by_cases e : j ≤ n
      · exact ih j e
      rw [show j = n+1 by omega]
      have := (step n ih).1.1
      have sub := ih n le_rfl
      omega
  exact ⟨by rw [generate],strictMono_nat_of_lt_succ (fun n => (step n (le n)).1.1),
    fun n => (step n (le n)).1.2, fun n x lt ok => (step n (le n)).2 x ⟨lt,ok⟩⟩

theorem infinite_ne_one (ne : ∀ i, (E.f i).t ≠ 1) : E.Run E.generate :=
  infinite (fun _ _ _ i _ => Or.inl (ne i))

/- A whole critical family. There are k forms, with arbitrary positive lags d.
   Each output equals (k-1) times the last term plus the term d steps earlier. -/
def lag (k : ℕ) (hk : 2 ≤ k) (d : ℕ) : Form where
  r := d+1
  t := (k:ℤ) - 1
  w := fun i => if i = d then 1 else 0
  active := by omega
  expanding := by simp [Finset.sum_ite_eq']; omega

def lags (k : ℕ) (hk : 2 ≤ k) (d : Fin k → ℕ) : Family where
  size := k
  f := fun i => lag k hk (d i)

theorem lag_sum {k : ℕ} (hk : 2 ≤ k) (d : ℕ) : (lag k hk d).S = (k:ℤ) := by
  simp [Form.S,lag,Finset.sum_ite_eq']

theorem lag_shift {k : ℕ} (hk : 2 ≤ k) (d : ℕ) : shift (lag k hk d) = (d:ℤ)+1 := by
  simp [shift,lag,ite_mul,Finset.sum_ite_eq']

theorem lag_offset {k : ℕ} (hk : 2 ≤ k) (d n : ℕ) (a : Stream) :
    (lag k hk d).offset a n = (a (n-d):ℤ) := by
  simp [offset,lag,ite_mul,Finset.sum_ite_eq']

theorem lag_value {k : ℕ} (hk : 2 ≤ k) (d n x : ℕ) (a : Stream) :
    (lag k hk d).value a n x = ((k:ℤ)-1)*x + (a (n-d):ℤ) := by
  change ((k:ℤ)-1)*x + (lag k hk d).offset a n = _
  rw [lag_offset]

theorem infinite_lags {k : ℕ} (hk : 2 ≤ k) (d : Fin k → ℕ) :
    (lags k hk d).Run (lags k hk d).generate := by
  apply infinite
  intro a n lo i act
  right
  change (lag k hk (d i)).offset a n ≠ _
  change d i+1 ≤ n at act
  rw [lag_offset]
  have := lo (n-d i) (by omega)
  omega

theorem critical_lags {k : ℕ} (hk : 2 ≤ k) (d : Fin k → ℕ)
    (missing : ∃ t : ℤ, ∀ i, ¬ (k:ℤ) ∣ (d i:ℤ)+1-t) :
    ∃ G : ℕ, ∀ n, gap (lags k hk d).generate n ≤ G := by
  have eq : (lags k hk d).densityCost = 1 := by
    have kp : (k:ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    change (∑ i : Fin k, (1:ℚ) / baseOf (lag k hk (d i))) = 1
    simp only [baseOf,lag_sum,Int.toNat_natCast,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have miss : (lags k hk d).Misses := by
    obtain ⟨t,ht⟩ := missing
    refine ⟨-t,fun i z e => ht i ⟨z,?_⟩⟩
    change (lag k hk (d i)).S * z - shift (lag k hk (d i)) = -t at e
    rw [lag_sum,lag_shift] at e
    linarith
  exact ⟨_,(infinite_lags hk d).bounded (fits_of_critical eq miss)⟩

end Family

#print axioms Family.Run.defects_le
#print axioms Family.Run.no_block
#print axioms Family.Run.bounded
#print axioms Family.Run.eventual_old
#print axioms Family.subcritical
#print axioms Family.critical
#print axioms Family.extend_iff
#print axioms Family.infinite_ne_one
#print axioms Family.lag_value
#print axioms Family.infinite_lags
#print axioms Family.critical_lags

end
end Gaps
