/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Signed sum-one forms with a distinguished position modulo the
  last coefficient. Every infinite greedy run has bounded and
  eventually periodic gaps. In particular this covers both final
  coefficients +1 and -1. For -1, extension is always possible.
  Terms are indexed from zero, with a 0 = 1.
-/
module
public import ForwardWindows
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace Pivot
open Finset
open Forward (Stream gap)
noncomputable section

/-- The coefficient of the trial is t. The old terms, in reverse
    order, have coefficients w 0 (most recent) through w r. -/
structure Form where
  r : ℕ
  t : ℤ
  w : ℕ → ℤ
  active : t ≠ 0
  total : t + ∑ i ∈ range (r+1), w i = 1

namespace Form
variable {c : Form} {a : Stream} {d b i j k l m n r x y z u q R G : ℕ}

def PivotAt (c : Form) (l : ℕ) :=
  l ≤ c.r ∧ ∀ i, i ≤ c.r → i ≠ l → c.t ∣ c.w i

def stride (c : Form) := c.t.natAbs
def W (c : Form) := c.r+1
def L (c : Form) := c.stride + ∑ i ∈ range (c.r+1), (c.w i).natAbs
def C (c : Form) := c.L*c.W
def block (c : Form) := 2*c.C+1
def count (c : Form) := 2*c.C*c.L*c.W+1
def scale (c : Form) := c.count*(2*c.block)
def bound (c : Form) := 2*c.L*c.scale
def memory (c : Form) := c.C*c.bound+c.W

def value (c : Form) (a : Stream) (n d : ℕ) : ℤ :=
  c.t*((a n:ℤ)+d) + ∑ i ∈ range (c.r+1), c.w i*(a (n-i):ℤ)
def old (c : Form) (a : Stream) (j : ℕ) := c.value a j (gap a j)

def Term (a : Stream) (z : ℤ) := ∃ i, (a i:ℤ) = z
def Hit (c : Form) (a : Stream) (n d : ℕ) :=
  ∃ j, c.r ≤ j ∧ j < n ∧ c.old a j = (a n:ℤ)+d

def Allowed (c : Form) (a : Stream) (n d : ℕ) :=
  0 < d ∧ (c.r ≤ n →
     ¬ c.Hit a n d ∧ c.value a n d ≠ (a n:ℤ)+d ∧
      ∀ i, i ≤ n → c.value a n d ≠ (a i:ℤ))

structure Run (c : Form) (a : Stream) : Prop where
  start : a 0 = 1
  inc : StrictMono a
  accepts : ∀ n, c.Allowed a n (gap a n)
  least : ∀ n d, c.Allowed a n d → gap a n ≤ d

theorem stride_pos (c : Form) : 0 < c.stride := Int.natAbs_pos.mpr c.active
theorem L_pos (c : Form) : 0 < c.L := by have := c.stride_pos; unfold L; omega
theorem W_pos (c : Form) : 0 < c.W := Nat.succ_pos _
theorem W_le (c : Form) : c.W ≤ c.C := Nat.le_mul_of_pos_left _ c.L_pos
theorem count_pos (c : Form) : 0 < c.count := Nat.succ_pos _
theorem block_pos (c : Form) : 0 < c.block := Nat.succ_pos _
theorem scale_pos (c : Form) : 0 < c.scale :=
  Nat.mul_pos c.count_pos (Nat.mul_pos (by omega) c.block_pos)
theorem bound_pos (c : Form) : 0 < c.bound :=
  Nat.mul_pos (Nat.mul_pos (by omega) c.L_pos) c.scale_pos

theorem Run.add (h : c.Run a) (i : ℕ) : a i + gap a i = a (i+1) :=
  Nat.add_sub_of_le (h.inc (Nat.lt_succ_self i)).le

theorem Run.initial (h : c.Run a) (lt : n < c.r) : gap a n = 1 := by
  have pos := (h.accepts n).1
  have le := h.least n 1 ⟨by omega,fun e => by omega⟩
  omega

theorem Run.space (h : c.Run a) (le : i ≤ j) : a i+(j-i) ≤ a j := by
  induction le with
  | refl => omega
  | @step k le ih =>
    have := h.inc (show k < k+1 by omega)
    change a i+(k+1-i) ≤ a (k+1)
    omega

theorem Run.disjoint (h : c.Run a) (mj : c.r ≤ j) : ¬ Term a (c.old a j) := by
  rintro ⟨i,eq⟩
  by_cases earlier : i ≤ j
  · exact ((h.accepts j).2 mj).2.2 i earlier eq.symm
  have add := h.add j
  by_cases now : i = j+1
  · have ne := ((h.accepts j).2 mj).2.1
    rw [now] at eq
    unfold old at eq
    omega
  have hi := h.add (i-1)
  rw [show i-1+1=i by omega] at hi
  exact ((h.accepts (i-1)).2 (by omega)).1 ⟨j,mj,by omega,by omega⟩

theorem centered (c : Form) (a : Stream) (n d : ℕ) (z : ℤ) :
    c.value a n d - z = c.t * ((a n:ℤ)+d-z) +
      ∑ i ∈ range (c.r+1), c.w i*((a (n-i):ℤ)-z) := by
  simp only [value,mul_sub,sum_sub_distrib,← sum_mul]
  have eq := congrArg (fun k : ℤ => k*z) c.total
  linarith

theorem projected (piv : c.PivotAt l) (a : Stream) (n d : ℕ) :
    c.t ∣ c.value a n d - (a (n-l):ℤ) := by
  rw [centered]
  apply dvd_add (dvd_mul_right _ _)
  apply Finset.dvd_sum
  intro i hi
  by_cases eq : i=l
  · rw [eq,sub_self,mul_zero]
    exact dvd_zero _
  · exact dvd_mul_of_dvd_left (piv.2 i (by have := mem_range.mp hi; omega) eq) _

theorem near (c : Form) (a : Stream) (n d : ℕ) (z R : ℤ)
    (now : |(a n:ℤ)+d-z| ≤ R)
    (older : ∀ i ≤ c.r, |(a (n-i):ℤ)-z| ≤ R) :
    |c.value a n d-z| ≤ c.L*R := by
  have cL : (c.L:ℤ) = |c.t| + ∑ i ∈ range (c.r+1), |c.w i| := by
    simp [L,stride,Nat.cast_sum]
  rw [centered,cL,add_mul,sum_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left now (abs_nonneg _)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (older i (by have := mem_range.mp hi; omega)) (abs_nonneg _)

theorem Run.old_near (h : c.Run a) (j : ℕ) :
    |c.old a j-(a (j+1):ℤ)| ≤ (c.L:ℤ)*(a (j+1)-a (j-c.r):ℤ) := by
  have lo := h.inc.monotone (show j-c.r ≤ j+1 by omega)
  apply near
  · have := h.add j
    rw [abs_le]
    omega
  · intro i hi
    have := h.inc.monotone (show j-c.r ≤ j-i by omega)
    have := h.inc.monotone (show j-i ≤ j+1 by omega)
    rw [abs_le]
    omega

theorem Run.lip (h : c.Run a) (past : ∀ k < n, gap a k ≤ G)
    (low : i ≤ j) (high : j ≤ n) : a j ≤ a i+(j-i)*G := by
  induction low with
  | refl => simp
  | @step k le ih =>
    have base : i ≤ k := le
    have eq := h.add k
    have up := past k (by omega)
    have prev := ih (by omega)
    change a (k+1) ≤ a i + (k+1-i)*G
    rw [show k+1-i=k-i+1 by omega,Nat.add_mul,one_mul]
    omega

theorem Run.old_bound (h : c.Run a) (past : ∀ k < n, gap a k ≤ G)
    (lt : j < n) : |c.old a j-(a (j+1):ℤ)| ≤ ↑(c.C*G) := by
  have e := h.lip past (show j-c.r ≤ j+1 by omega) lt
  have lim := Nat.mul_le_mul_right G (show j+1-(j-c.r) ≤ c.W by unfold W; omega)
  refine (h.old_near j).trans ?_
  rw [C,Nat.mul_assoc,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)


theorem embed (h : c.Run a) (s : ℤ) (hs : 0 < s) (z : ℤ) (k : ℕ)
    (all : ∀ i : ℕ, i ≤ k → Term a (z+s*i)) :
    ∃ f : ℕ → ℕ, (∀ i ≤ k, (a (f i):ℤ) = z+s*i) ∧
      ∀ i j, i ≤ j → j ≤ k → f i + (j-i) ≤ f j := by
  classical
  let f := fun i => if h : i ≤ k then Nat.find (all i h) else 0
  have eq (i : ℕ) (hi : i ≤ k) : (a (f i):ℤ) = z+s*i := by
    unfold f
    rw [dite_eq_left hi]
    exact Nat.find_spec (all i hi)
  refine ⟨f,eq,?_⟩
  intro i j le htop
  induction le with
  | refl => omega
  | @step t le ih =>
    have base : i ≤ t := le
    have x := eq t (by omega)
    have y := eq (t+1) htop
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one] at y
    have := h.inc.lt_iff_lt.mp (by omega : a (f t) < a (f (t+1)))
    have := ih (by omega)
    change f i+(t+1-i) ≤ f (t+1)
    omega

/-- A progression with a central term and C steps on either side
    contains every congruent integer in its interval. -/
theorem within {u z t : ℤ} (ht : t ≠ 0)
    (all : ∀ i : ℕ, i ≤ 2*k → Term a (u+|t| * i))
    (div : t ∣ z-(u+|t| * k)) (nearby : |z-(u+|t| * k)| ≤ (k:ℤ)*|t|) :
    Term a z := by
  have pos := abs_pos.mpr ht
  have dv : |t| ∣ z-(u+|t| * k) := by
    rcases le_total 0 t with hi | lo
    · simpa only [abs_of_nonneg hi] using div
    · simpa only [abs_of_nonpos lo,neg_dvd] using div
  obtain ⟨q,eq⟩ := dv
  rw [eq,abs_mul,abs_abs,mul_comm (k:ℤ)] at nearby
  have bound := le_of_mul_le_mul_left nearby pos
  rw [abs_le] at bound
  have hi : (k+q:ℤ).toNat ≤ 2*k := by omega
  have witness := all _ hi
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ (k+q:ℤ)),show u+|t| * (k+q:ℤ)=z by linarith] at witness
  exact witness


/-- An arithmetic progression at the trial stride cannot fill a long
    interval. A centered completed window would hit the same residue. -/
theorem Run.avoid (h : c.Run a) (piv : c.PivotAt l) (u : ℤ) :
    ¬ ∀ i : ℕ, i ≤ 2*c.C → Term a (u+|c.t| * i) := by
  intro full
  obtain ⟨f,eq,space⟩ := embed h _ (abs_pos.mpr c.active) _ _ full
  let N := f c.C + l
  let z := u+|c.t| * c.C
  have wc := c.W_le
  have lw : l < c.W := Nat.lt_succ_of_le piv.1
  have left := space (c.C-c.W) c.C (by omega) (by omega)
  have right := space c.C (c.C+c.W) (by omega) (by omega)
  have center : (a (N-l):ℤ) = z := by
    rw [show N-l=f c.C by unfold N; omega]
    exact eq _ (by omega)
  have lo := eq (c.C-c.W) (by omega)
  rw [Nat.cast_sub wc] at lo
  have hi := eq (c.C+c.W) (by omega)
  rw [Nat.cast_add] at hi
  have nr : c.r ≤ N := by
    have w : c.W = c.r+1 := rfl
    unfold N
    omega
  have local_bound (j : ℕ) (j1 : N-c.r ≤ j) (j2 : j ≤ N+1) :
      |(a j:ℤ)-z| ≤ (c.W:ℤ)*|c.t| := by
    have w : c.W = c.r+1 := rfl
    have x := h.inc.monotone (show f (c.C-c.W) ≤ j by unfold N at *; omega)
    have y := h.inc.monotone (show j ≤ f (c.C+c.W) by unfold N at *; omega)
    have xx : (a (f (c.C-c.W)):ℤ) ≤ a j := by omega
    have yy : (a j:ℤ) ≤ a (f (c.C+c.W)) := by omega
    rw [abs_le]
    unfold z
    constructor <;> linarith
  apply h.disjoint nr
  apply within c.active full
  · have := projected piv a N (gap a N)
    rw [center] at this
    exact this
  · change |c.old a N-z| ≤ (↑c.C:ℤ)*|c.t|
    rw [C,Nat.cast_mul,mul_assoc]
    apply near
    · rw [← Nat.cast_add,h.add]
      exact local_bound _ (by omega) le_rfl
    · intro i hi'
      exact local_bound _ (by omega) (by omega)


theorem linear (c : Form) (a : Stream) (n d : ℕ) :
    c.value a n d = c.value a n 0 + c.t*d := by
  unfold value
  rw [Nat.cast_zero]
  ring

theorem Run.missing (h : c.Run a) (piv : c.PivotAt l) (n b : ℕ) :
    ∃ d, b < d ∧ d ≤ b+c.block ∧ ¬ Term a (c.value a n d) := by
  by_contra fail
  have all (d : ℕ) (lo : b < d) (hi : d ≤ b+c.block) : Term a (c.value a n d) := by
    by_contra no
    exact fail ⟨d,lo,hi,no⟩
  have len : c.block = 2*c.C+1 := rfl
  rcases le_total 0 c.t with pos | neg
  · apply h.avoid piv (c.value a n (b+1))
    intro i hi
    have e := all (b+1+i) (by omega) (by omega)
    rw [abs_of_nonneg pos,show c.value a n (b+1)+c.t*i = c.value a n (b+1+i) by
      rw [linear,linear c a n (b+1+i),Nat.cast_add (b+1) i]; ring]
    exact e
  · apply h.avoid piv (c.value a n (b+c.block))
    intro i hi
    have e := all (b+c.block-i) (by omega) (by omega)
    rw [abs_of_nonpos neg,show c.value a n (b+c.block)+ -c.t*i =
        c.value a n (b+c.block-i) by
      rw [linear,linear c a n (b+c.block-i),Nat.cast_sub (by omega : i ≤ b+c.block)]
      ring]
    exact e

theorem Run.one_self (h : c.Run a) (nr : c.r ≤ n) (lt : x < y)
    (u : c.value a n x = (a n:ℤ)+x) (v : c.value a n y = (a n:ℤ)+y) : False := by
  rw [linear] at u v
  have mul : (c.t-1) * ((y:ℤ)-x) = 0 := by linarith
  have t1 : c.t = 1 := by
    rcases mul_eq_zero.mp mul with left | right <;> omega
  apply ((h.accepts n).2 nr).2.1
  rw [linear,t1,one_mul]
  rw [t1,one_mul] at u
  omega

theorem Run.old_block (h : c.Run a) (piv : c.PivotAt l) (nr : c.r ≤ n)
    (room : b+2*c.block < gap a n) :
    ∃ d, b < d ∧ d ≤ b+2*c.block ∧ c.Hit a n d := by
  by_contra fail
  have self (d : ℕ) (lo : b < d) (hi : d ≤ b+2*c.block)
      (miss : ¬ Term a (c.value a n d)) : c.value a n d = (a n:ℤ)+d := by
    by_contra ne
    have ok : c.Allowed a n d :=
      ⟨by omega,fun _ => ⟨fun hit => fail ⟨d,lo,hi,hit⟩,ne,fun i _ e => miss ⟨i,e.symm⟩⟩⟩
    have := h.least _ _ ok
    omega
  obtain ⟨x,xl,xu,mx⟩ := h.missing piv n b
  obtain ⟨y,yl,yu,my⟩ := h.missing piv n (b+c.block)
  exact h.one_self nr (show x < y by omega) (self x xl (by omega) mx)
    (self y (by omega) (by omega) my)


/-- Far-ahead old values require large generating windows. Their ends
    lie in a bounded interval and equal index residues cannot overlap. -/
def far (c : Form) (a : Stream) (n : ℕ) :=
  (range n).filter fun j => c.r ≤ j ∧ (a n:ℤ) + ↑(c.L*c.scale) < c.old a j

theorem mem_far : j ∈ c.far a n ↔ j < n ∧ c.r ≤ j ∧
    (a n:ℤ) + ↑(c.L*c.scale) < c.old a j := by
  rw [far,mem_filter,mem_range]

theorem Run.wide (h : c.Run a) (hj : j ∈ c.far a n) :
    a (j-c.r)+c.scale < a (j+1) := by
  obtain ⟨lt,_,high⟩ := mem_far.mp hj
  have le := h.inc.monotone (show j+1 ≤ n from lt)
  have e := (abs_le.mp (h.old_near j)).2
  rw [Nat.cast_mul] at high
  have mul : (c.L:ℤ)*c.scale < (c.L:ℤ)*(a (j+1)-a (j-c.r):ℤ) := by omega
  have := lt_of_mul_lt_mul_left mul (Int.natCast_nonneg _)
  omega

theorem eq_residue {m : ℕ} (e : i % m = j % m) (lt : i < j) : i+m ≤ j := by
  have a := Nat.mod_add_div i m
  have b := Nat.mod_add_div j m
  have v : i/m < j/m := by
    by_contra t
    have := Nat.mul_le_mul_left m (show j/m ≤ i/m by omega)
    omega
  have t := Nat.mul_le_mul_left m (show i/m+1 ≤ j/m by omega)
  rw [Nat.mul_add,Nat.mul_one] at t
  omega

theorem Run.packing (h : c.Run a) (past : ∀ i < n, gap a i ≤ c.bound) :
    (c.far a n).card < c.count := by
  let T := c.far a n
  let f : ℕ × ℕ → ℕ × ℕ := fun w => (a n-a (w.1+1)+w.2,w.1%c.W)
  have scale_le := Nat.le_mul_of_pos_left c.scale c.L_pos
  have map : Set.MapsTo f (T ×ˢ range c.scale : Finset _)
      (range (c.C*c.bound) ×ˢ range c.W : Finset _) := by
    rintro ⟨j,k⟩ hk
    have hj : j ∈ T := (mem_product.mp hk).1
    have lim : k ∈ range c.scale := (mem_product.mp hk).2
    obtain ⟨lt,_,high⟩ := mem_far.mp hj
    have cap := (abs_le.mp (h.old_bound past lt)).2
    have le := h.inc.monotone (show j+1 ≤ n from lt)
    have := mem_range.mp lim
    exact mem_product.mpr ⟨mem_range.mpr
      (show a n-a (j+1)+k < c.C*c.bound by omega),
      mem_range.mpr (Nat.mod_lt j c.W_pos)⟩
  have disj (i j x y : ℕ) (hj : j ∈ T) (hy : y < c.scale)
      (col : i%c.W=j%c.W) (pos : a n-a (i+1)+x = a n-a (j+1)+y) : ¬i < j := by
    intro lt
    have sep := eq_residue col lt
    have w : c.W = c.r+1 := rfl
    have le := h.inc.monotone (show i+1 ≤ j-c.r by omega)
    have wide := h.wide hj
    have above := h.inc.monotone (show j+1 ≤ n from (mem_far.mp hj).1)
    omega
  have inj : Set.InjOn f (T ×ˢ range c.scale : Finset _) := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy eq
    obtain ⟨hi,xl⟩ := mem_product.mp hx
    obtain ⟨hj,yl⟩ := mem_product.mp hy
    have pair : a n-a (i+1)+x = a n-a (j+1)+y ∧ i%c.W=j%c.W := Prod.mk.inj eq
    have l := disj i j x y hj (mem_range.mp yl) pair.2 pair.1
    have r := disj j i y x hi (mem_range.mp xl) pair.2.symm pair.1.symm
    have : i=j := by omega
    subst j
    rw [show x=y by omega]
  have e := card_le_card_of_injOn f map inj
  rw [card_product,card_product,card_range,card_range,card_range,
    show c.C*c.bound*c.W=2*c.C*c.L*c.W*c.scale by unfold bound; ring] at e
  exact Nat.lt_succ_of_le (le_of_mul_le_mul_right e c.scale_pos)


/-- Every block of two consecutive trial intervals needs one old value.
    Pairing two intervals accounts for the possible single fixed point. -/
theorem Run.many (h : c.Run a) (piv : c.PivotAt l) (nr : c.r ≤ n)
    (wide : c.bound < gap a n) : c.count ≤ (c.far a n).card := by
  classical
  let start (i : ℕ) := c.L*c.scale+i*(2*c.block)
  let good (i j : ℕ) := j ∈ c.far a n ∧
    (a n:ℤ)+start i < c.old a j ∧ c.old a j ≤ (a n:ℤ)+start (i+1)
  have ex (i : ℕ) (hi : i < c.count) : ∃ j, good i j := by
    have le := Nat.mul_le_mul_right (2*c.block) (show i+1 ≤ c.count from hi)
    rw [Nat.add_mul,one_mul] at le
    change i*(2*c.block)+2*c.block ≤ c.scale at le
    have scale_le := Nat.le_mul_of_pos_left c.scale c.L_pos
    have cap : c.bound = 2*(c.L*c.scale) := by unfold bound; ring
    have space : start i+2*c.block < gap a n := by unfold start; omega
    obtain ⟨d,dl,du,j,jl,ju,eq⟩ := h.old_block piv nr space
    refine ⟨j,mem_far.mpr ⟨ju,jl,?_⟩,?_,?_⟩
    · unfold start at dl; omega
    · omega
    · rw [show start (i+1)=start i+2*c.block by unfold start; ring]
      omega
  let f (i : ℕ) := if hi : i < c.count then Nat.find (ex i hi) else 0
  have ok (i : ℕ) (hi : i ∈ range c.count) : good i (f i) := by
    unfold f
    rw [dite_eq_left (mem_range.mp hi)]
    exact Nat.find_spec (ex i (mem_range.mp hi))
  have sep (i j : ℕ) (hi : i ∈ range c.count) (hj : j ∈ range c.count) (lt : i < j) :
      f i ≠ f j := by
    intro eq
    have lo := (ok j hj).2.1
    have up := (ok i hi).2.2
    rw [eq] at up
    have step : start (i+1) ≤ start j := Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
    omega
  have inj : Set.InjOn f (range c.count) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt | e | gt
    · exact False.elim (sep i j hi hj lt eq)
    · exact e
    · exact False.elim (sep j i hj hi gt eq.symm)
  have use := card_le_card_of_injOn f (show Set.MapsTo f (range c.count)
    (c.far a n) from fun i hi => (ok i hi).1) inj
  rwa [card_range] at use

theorem Run.bounded (h : c.Run a) (piv : c.PivotAt l) (n : ℕ) : gap a n ≤ c.bound := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases nr : c.r ≤ n
    · by_contra fail
      exact not_le.mpr (h.packing ih) (h.many piv nr (by omega))
    · rw [h.initial (by omega)]
      exact c.bound_pos


/-- A bounded history in coordinates relative to the current term. -/
def Matches (c : Form) (a : Stream) (n m : ℕ) :=
  ∀ i ≤ c.memory, (a (n-i):ℤ)-a n = (a (m-i):ℤ)-a m

theorem Matches.flip (e : c.Matches a n m) : c.Matches a m n :=
  fun i hi => (e i hi).symm

theorem Matches.transfer (e : c.Matches a n m) (le : k+c.r ≤ c.memory) (d : ℕ) :
    c.value a (n-k) d - a n = c.value a (m-k) d - a m := by
  rw [centered,centered c a (m-k)]
  have same := e k (by omega)
  have diff : (a (n-k):ℤ)+d-a n = (a (m-k):ℤ)+d-a m := by omega
  rw [diff]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [Nat.sub_sub,Nat.sub_sub,e (k+i) (by omega)]

theorem Matches.trial (e : c.Matches a n m) (d : ℕ) :
    c.value a n d - a n = c.value a m d - a m :=
  e.transfer (k := 0) (by unfold memory W; omega) d

theorem Run.trial_limit (h : c.Run a) (piv : c.PivotAt l) (le : d ≤ c.bound) (n : ℕ) :
    |c.value a n d - a n| ≤ ↑(c.C*c.bound) := by
  rw [C,Nat.mul_assoc,Nat.cast_mul]
  apply near
  · have := Nat.le_mul_of_pos_left c.bound c.W_pos
    rw [abs_le]; omega
  · intro i hi
    have est := h.lip (n := n) (fun k _ => h.bounded piv k) (Nat.sub_le n i) le_rfl
    have := h.inc.monotone (Nat.sub_le n i)
    have := Nat.mul_le_mul_right c.bound (show n-(n-i) ≤ c.W by unfold W; omega)
    rw [abs_le]; omega

theorem Run.transfer_hit (h : c.Run a) (piv : c.PivotAt l)
    (e : c.Matches a n m) (mr : c.memory ≤ m) (hit : c.Hit a n d) :
    c.Hit a m d := by
  obtain ⟨j,jr,lt,eq⟩ := hit
  have near := (abs_le.mp (h.old_bound (fun i _ => h.bounded piv i) lt)).2
  have sep := h.space (show j+1 ≤ n from lt)
  let k := n-j
  have kr : k+c.r ≤ c.memory := by unfold k memory W; omega
  have kn : n-k=j := by unfold k; omega
  have kp : 1 ≤ k := by unfold k; omega
  have step := e k (by omega)
  rw [kn] at step
  have prev := e (k-1) (by omega)
  rw [show n-(k-1)=j+1 by omega,show m-(k-1)=m-k+1 by omega] at prev
  have g : gap a j = gap a (m-k) := by
    have := h.add j
    have := h.add (m-k)
    omega
  refine ⟨m-k,by omega,by omega,?_⟩
  have v := e.transfer kr (gap a j)
  rw [kn] at v
  rw [old] at eq ⊢
  rw [← g]
  omega

theorem Run.transport (h : c.Run a) (piv : c.PivotAt l)
    (e : c.Matches a n m) (mr : c.memory ≤ m) (le : d ≤ c.bound)
    (free : c.Allowed a m d) : c.Allowed a n d := by
  have rule := free.2 (by unfold memory W at mr; omega)
  have eq := e.trial d
  refine ⟨free.1,fun _ => ⟨fun hit => rule.1 (h.transfer_hit piv e mr hit),?_,?_⟩⟩
  · have := rule.2.1; omega
  · intro i hi hit
    have near := (abs_le.mp (h.trial_limit piv le n)).1
    have sep := h.space hi
    have le' : n-i ≤ c.memory := by unfold memory; omega
    have image := e (n-i) le'
    rw [show n-(n-i)=i by omega] at image
    exact rule.2.2 (m-(n-i)) (Nat.sub_le _ _) (by omega)


theorem Run.same_gap (h : c.Run a) (piv : c.PivotAt l)
    (nr : c.memory ≤ n) (mr : c.memory ≤ m) (e : c.Matches a n m) :
    gap a n = gap a m :=
  le_antisymm
    (h.least n _ (h.transport piv e mr (h.bounded piv m) (h.accepts m)))
    (h.least m _ (h.transport piv e.flip nr (h.bounded piv n) (h.accepts n)))

theorem Run.next (h : c.Run a) (piv : c.PivotAt l)
    (nr : c.memory ≤ n) (mr : c.memory ≤ m) (e : c.Matches a n m) :
    c.Matches a (n+1) (m+1) := by
  intro i hi
  cases i with
  | zero => simp
  | succ i =>
    have := h.same_gap piv nr mr e
    have := h.add n
    have := h.add m
    have := e i (by omega)
    rw [show n+1-(i+1)=n-i by omega,show m+1-(i+1)=m-i by omega]
    omega

abbrev State (c : Form) := Fin (c.memory+1) → Fin (c.memory*c.bound+1)

def Run.code (h : c.Run a) (piv : c.PivotAt l) (n : ℕ) : c.State :=
  fun i => ⟨a n - a (n-i.val),by
    have := h.lip (n := n) (fun k _ => h.bounded piv k) (Nat.sub_le n i.val) le_rfl
    have := Nat.mul_le_mul_right c.bound (show n-(n-i.val) ≤ c.memory by have := i.isLt; omega)
    omega⟩

theorem Run.read_code (h : c.Run a) (piv : c.PivotAt l)
    (eq : h.code piv n = h.code piv m) : c.Matches a n m := by
  intro i hi
  have e : a n-a (n-i) = a m-a (m-i) :=
    congrArg Fin.val (congrFun eq (⟨i,by omega⟩ : Fin (c.memory+1)))
  have := h.inc.monotone (Nat.sub_le n i)
  have := h.inc.monotone (Nat.sub_le m i)
  omega

theorem Run.repeat_state (h : c.Run a) (piv : c.PivotAt l) :
    ∃ n m : ℕ, c.memory ≤ n ∧ n < m ∧ c.Matches a n m := by
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k => h.code piv (c.memory+k))
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨c.memory+i,c.memory+j,by omega,by omega,h.read_code piv eq⟩
  · exact ⟨c.memory+j,c.memory+i,by omega,by omega,h.read_code piv eq.symm⟩

theorem Run.periodic (h : c.Run a) (piv : c.PivotAt l) : Forward.Rule.Periodic a := by
  obtain ⟨n,m,nr,lt,e⟩ := h.repeat_state piv
  have greater := h.inc lt
  have all (k : ℕ) : c.Matches a (n+k) (m+k) ∧ a (m+k) = a (n+k)+(a m-a n) := by
    induction k with
    | zero => rw [add_zero,add_zero]; exact ⟨e,by omega⟩
    | succ k ih =>
      rw [← Nat.add_assoc n k 1,← Nat.add_assoc m k 1]
      refine ⟨h.next piv (by omega) (by omega) ih.1,?_⟩
      have := h.add (n+k)
      have := h.add (m+k)
      have := h.same_gap piv (by omega) (by omega) ih.1
      omega
  refine ⟨n,m-n,a m-a n,by omega,by omega,?_⟩
  intro i hi
  obtain ⟨eq,tr⟩ := all (i-n)
  rw [show n+(i-n)=i by omega,show m+(i-n)=i+(m-n) by omega] at eq tr
  exact ⟨(h.same_gap piv (by omega) (by omega) eq).symm,tr⟩


/-- Extension for any nonzero final coefficient t other than 1. -/
theorem mag {v : ℤ} (ne : v ≠ 0) (d : ℕ) : (d:ℤ) ≤ |v*d| := by
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  have lo : (1:ℤ) ≤ |v| := abs_pos.mpr ne
  have := mul_le_mul_of_nonneg_right lo (Int.natCast_nonneg d)
  simpa using this

theorem can (c : Form) (nt : c.t ≠ 1) (a : Stream) (n : ℕ) :
    ∃ d, c.Allowed a n d := by
  let A := ∑ i ∈ range (n+1), a i
  let B := ∑ j ∈ range n, (c.old a j).natAbs
  let d := A+B+(c.value a n 0).natAbs+1
  have terms (i : ℕ) (hi : i ≤ n) : a i ≤ A :=
    single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have atn := terms n le_rfl
  have advance (v : ℤ) (nonzero : v ≠ 0) (i : ℕ) (hi : i ≤ n) :
      c.value a n 0 + v*d ≠ (a i:ℤ) := by
    intro eq
    have mul := mag nonzero d
    rw [show v*d = (a i:ℤ) - c.value a n 0 by omega] at mul
    have cap : |(a i:ℤ) - c.value a n 0| ≤ (a i:ℤ) + |c.value a n 0| := by
      simpa using (abs_sub (a i:ℤ) (c.value a n 0))
    have abs0 := Int.natCast_natAbs (c.value a n 0)
    have := terms i hi
    unfold d at *
    omega
  refine ⟨d,by unfold d; omega,fun _ => ⟨?_,?_,?_⟩⟩
  · rintro ⟨j,_,lt,eq⟩
    have le : (c.old a j).natAbs ≤ B := single_le_sum
      (f := fun i => (c.old a i).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.mpr lt)
    unfold d at eq
    omega
  · intro eq
    rw [linear] at eq
    apply advance (c.t-1) (by omega) n le_rfl
    linarith
  · intro i le
    rw [linear]
    exact advance _ c.active i le

def past (a : Stream) (n i : ℕ) := if i ≤ n then a i else 0

theorem past_allowed (c : Form) (a : Stream) (n d : ℕ) :
    c.Allowed (past a n) n d ↔ c.Allowed a n d := by
  have term (i : ℕ) (le : i ≤ n) : past a n i = a i := by simp [past,le]
  have val (i d : ℕ) (le : i ≤ n) : c.value (past a n) i d = c.value a i d := by
    rw [value,value,term i le]
    congr 1
    exact sum_congr rfl (fun k _ => by rw [term (i-k) (by omega)])
  have old_eq (j : ℕ) (lt : j < n) : c.old (past a n) j = c.old a j := by
    rw [old,old,val _ _ lt.le,gap,gap,term _ lt,term _ lt.le]
  have hit : c.Hit (past a n) n d ↔ c.Hit a n d := by
    unfold Hit
    rw [term n le_rfl]
    constructor <;> rintro ⟨j,lo,lt,eq⟩ <;> exact ⟨j,lo,lt,by simpa [old_eq j lt] using eq⟩
  rw [Allowed,Allowed,hit,val _ _ le_rfl,term n le_rfl]
  have last : (∀ i, i ≤ n → c.value a n d ≠ (past a n i:ℤ)) ↔
      ∀ i, i ≤ n → c.value a n d ≠ (a i:ℤ) := by
    constructor <;> intro ok i le <;> simpa [term i le] using ok i le
  rw [last]

open Classical in
def pick (nt : c.t ≠ 1) (a : Stream) (n : ℕ) := Nat.find (c.can nt a n)

def build (nt : c.t ≠ 1) (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | n+1 => build nt n + pick nt (fun i => if _hi : i ≤ n then build nt i else 0) n
termination_by k

theorem infinite (nt : c.t ≠ 1) : c.Run (build nt) := by
  classical
  have step (n : ℕ) : build nt (n+1) = build nt n + pick nt (past (build nt) n) n := by
    rw [build]
    rfl
  have delta (n : ℕ) : gap (build nt) n = pick nt (past (build nt) n) n := by
    rw [gap,step,Nat.add_sub_cancel_left]
  have ok (n : ℕ) : c.Allowed (build nt) n (gap (build nt) n) := by
    rw [delta,← past_allowed,pick]
    exact Nat.find_spec _
  refine ⟨by rw [build],?_,ok,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    have := (ok n).1
    unfold gap at this
    omega
  · intro n d free
    rw [delta,pick]
    exact Nat.find_min' _ ((past_allowed _ _ _ _).mpr free)


theorem residue_pivot (c : Form) (piv : c.PivotAt l) :
    (c.t ≠ 1 → ∃ a, c.Run a) ∧
    ∀ a, c.Run a → (∀ n, gap a n ≤ c.bound) ∧ Forward.Rule.Periodic a :=
  ⟨fun nt => ⟨_,infinite nt⟩,fun _ h => ⟨h.bounded piv,h.periodic piv⟩⟩

theorem unit_tail (c : Form) (last : c.t = 1 ∨ c.t = -1) :
    (c.t ≠ 1 → ∃ a, c.Run a) ∧
    ∀ a, c.Run a → (∀ n, gap a n ≤ c.bound) ∧ Forward.Rule.Periodic a := by
  apply c.residue_pivot (l := 0)
  refine ⟨Nat.zero_le _,?_⟩
  intro i _ _
  rcases last with eq | eq <;> simp [eq]

/-- The original vector in time order is (-b,b+2,-1). -/
def triple (b : ℤ) : Form where
  r := 1
  t := -1
  w := fun i => if i=0 then b+2 else -b
  active := by omega
  total := by simp [sum_range_succ]

theorem triple_eq (b : ℤ) (a : Stream) (n d : ℕ) :
    (triple b).value a n d =
      -b * a (n-1) + (b+2)*a n - ((a n:ℤ)+d) := by
  simp [triple,value,sum_range_succ]
  ring

theorem all_triples (b : ℤ) :
    (∃ a, (triple b).Run a) ∧ ∀ a, (triple b).Run a →
      (∀ n, gap a n ≤ (triple b).bound) ∧ Forward.Rule.Periodic a := by
  have e := unit_tail (triple b) (.inr rfl)
  exact ⟨e.1 (by change (-1:ℤ) ≠ 1; omega),e.2⟩

theorem forty_nine :
    (∃ a, (triple 49).Run a) ∧ ∀ a, (triple 49).Run a → Forward.Rule.Periodic a :=
  ⟨(all_triples 49).1,fun a h => ((all_triples 49).2 a h).2⟩

end Form

#print axioms Form.Run.disjoint
#print axioms Form.Run.avoid
#print axioms Form.Run.old_block
#print axioms Form.Run.packing
#print axioms Form.Run.bounded
#print axioms Form.Run.periodic
#print axioms Form.infinite
#print axioms Form.residue_pivot
#print axioms Form.unit_tail
#print axioms Form.triple_eq
#print axioms Form.all_triples
#print axioms Form.forty_nine

end
end Pivot
