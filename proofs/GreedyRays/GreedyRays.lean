/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A355506 and the complementary positions A136119, A184119.
  A threshold counts each ray, and one of two neighbours rules out
  every smaller unused choice.
-/
module
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace GreedyRays

open Real

/-! Use rank i = 0, 1, ... in both rays, and positions 1, 2, ... . -/

noncomputable def U (i : ℕ) : ℕ := ⌊((i : ℝ)+1/2)*√2⌋₊ + 1
noncomputable def V (i : ℕ) : ℕ := U i + (2*i+1)

private theorem sq : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
private theorem root : 1 < √2 := by nlinarith [sq,Real.sqrt_nonneg 2]
private theorem upper : √2 < 2 := by nlinarith [sq]

theorem formula (i : ℕ) :
    V i = ⌊(2+√2)*((i : ℝ)+1)-√2/2⌋₊ := by
  have hx : 0 ≤ ((i : ℝ)+1/2)*√2 := by positivity
  have h : (2+√2)*((i:ℝ)+1)-√2/2 = ((i:ℝ)+1/2)*√2 + (↑(2*i+2) : ℝ) := by
    push_cast
    ring
  rw [h,Nat.floor_add_natCast hx,V,U]
  omega

noncomputable def cut (n : ℕ) : ℝ := ((n : ℝ)*√2+1)/2
noncomputable def low (n : ℕ) : ℕ := ⌊cut n⌋₊
noncomputable def high (n : ℕ) : ℕ := n - low n

private theorem untied (n i : ℕ) : cut n ≠ i+1 := by
  intro h
  unfold cut at h
  rcases eq_or_ne n 0 with he | hn
  · subst n
    push_cast at h
    linarith [show 0 ≤ (i:ℝ) by positivity]
  · apply (irrational_sqrt_two.natCast_mul hn).ne_nat (2*i+1)
    push_cast
    linarith

private theorem nonneg (n : ℕ) : 0 ≤ cut n := by unfold cut; positivity

theorem low_le (n : ℕ) : low n ≤ n := by
  have h := Nat.floor_le (nonneg n)
  have hlt : (⌊cut n⌋₊ : ℝ) < (n:ℝ)+1 := by
    unfold cut at *
    nlinarith [upper,show (0:ℝ) ≤ n by positivity]
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

theorem low_step (n : ℕ) : low n ≤ low (n+1) ∧ low (n+1) ≤ low n + 1 := by
  have h : cut (n+1) = cut n + √2/2 := by
    unfold cut
    push_cast
    ring
  constructor
  · exact Nat.floor_mono (by linarith [root] : cut n ≤ cut (n+1))
  · have hx := Nat.floor_le (nonneg (n+1))
    have hy := Nat.lt_floor_add_one (cut n)
    have hz : (⌊cut (n+1)⌋₊ : ℝ) < (⌊cut n⌋₊:ℝ)+1+1 := by linarith [upper]
    exact Nat.le_of_lt_succ (by exact_mod_cast hz)

theorem lower_iff (n i : ℕ) : U i ≤ n ↔ i < low n := by
  unfold U low
  rw [Nat.succ_le_iff,Nat.floor_lt (by positivity),← Nat.succ_le_iff,
    Nat.le_floor_iff (nonneg n),Nat.cast_succ]
  have he := untied n i
  constructor
  · intro h
    have h' := mul_lt_mul_of_pos_right h (show 0 < √2 by positivity)
    unfold cut
    linear_combination h' / 2 - (((i:ℝ)+1/2)/2) * sq
  · intro h
    have h' := mul_lt_mul_of_pos_right (lt_of_le_of_ne h (Ne.symm he)) (show 0 < √2 by positivity)
    unfold cut at h'
    linear_combination h' + ((n:ℝ)/2) * sq


theorem upper_iff (n i : ℕ) : V i ≤ n ↔ i < high n := by
  rw [formula,high,Nat.lt_sub_iff_add_lt,low,add_comm i,
    ← Nat.floor_add_natCast (nonneg n),Nat.floor_lt (by have := nonneg n; positivity)]
  have h : (2+√2)*((i:ℝ)+1)-√2/2 = (2+√2)*((i:ℝ)+1/2)+1 := by ring
  rw [h,Nat.floor_add_one (by positivity),Nat.succ_le_iff,Nat.floor_lt (by positivity)]
  unfold cut
  constructor
  · intro h'
    have hp := mul_lt_mul_of_pos_right h' (show 0 < 1-√2/2 by linarith [upper])
    linear_combination hp + (((i:ℝ)+1/2)/2)*sq
  · intro h'
    have hp := mul_lt_mul_of_pos_right h' (show 0 < 2+√2 by positivity)
    linear_combination hp - ((n:ℝ)/2)*sq

/-- At each step exactly one rank counter advances. -/
theorem partition (n i : ℕ) :
    (U i = n+1 ↔ low n ≤ i ∧ i < low (n+1)) ∧
    (V i = n+1 ↔ high n ≤ i ∧ i < high (n+1)) := by
  have lu := lower_iff n i
  have lu' := lower_iff (n+1) i
  have lv := upper_iff n i
  have lv' := upper_iff (n+1) i
  omega

theorem cover (n : ℕ) : U (low n) = n+1 ∨ V (high n) = n+1 := by
  rw [(partition n _).1,(partition n _).2,high,high]
  have h := low_step n
  have h' := low_le n
  omega

theorem disjoint (i j : ℕ) : U i ≠ V j := by
  have hu : 0 < U i := by unfold U; omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  intro h
  have h₁ := (partition n i).1.mp hn
  have h₂ := (partition n j).2.mp (h.symm.trans hn)
  unfold high at h₂
  omega

theorem U_strict : StrictMono U := by
  intro i j h
  have hp : 0 < U j := by unfold U; omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hj := ((partition n j).1.mp hn).2
  have hup := low_step n
  have := (lower_iff n i).mpr (by omega)
  omega

theorem V_strict : StrictMono V := by
  intro i j h
  have := U_strict h
  unfold V
  omega

theorem U_zero : U 0 = 1 := by
  unfold U
  rw [(Nat.floor_eq_iff (n:=0) (a:=((↑(0 : ℕ):ℝ)+1/2)*√2) (by positivity)).mpr (by
    push_cast
    constructor <;> linarith [root,upper])]

theorem V_zero : V 0 = 2 := by rw [V,U_zero]

theorem U_one : U 1 = 3 := by
  have ht : 4/3 < √2 := by nlinarith [sq,root]
  unfold U
  rw [(Nat.floor_eq_iff (n:=2) (a:=((↑(1 : ℕ):ℝ)+1/2)*√2) (by positivity)).mpr (by
    push_cast
    constructor <;> linarith [ht,upper])]

theorem U_le (i : ℕ) : U i ≤ 2*i+1 := by
  have hu := Nat.floor_le (show 0 ≤ ((i:ℝ)+1/2)*√2 by positivity)
  have hl : (⌊((i:ℝ)+1/2)*√2⌋₊ : ℝ) < (↑(2*i+1) : ℝ) := by
    push_cast
    nlinarith [upper,show 0 ≤ (i:ℝ) by positivity]
  exact Nat.succ_le_of_lt (by exact_mod_cast hl)

/-- Even and odd labels have the two Beatty sets of positions, except
that labels 1 and 2 keep their own positions. -/
noncomputable def E (i : ℕ) := if i = 0 then 2 else U i
noncomputable def O (i : ℕ) := if i = 0 then 1 else V i

theorem E_mono : StrictMono E := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => simp [E,U_one]
  | succ i => simpa [E] using U_strict (Nat.lt_succ_self (i+1))

theorem O_mono : StrictMono O := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => simp [O,V,U_one]
  | succ i => simpa [O] using V_strict (Nat.lt_succ_self (i+1))

theorem E_le_O (i : ℕ) : E i + (2*i+2) ≤ O (i+1) := by
  have hu : E i < E (i+1) := E_mono (by omega)
  have hv : O (i+1) = E (i+1) + (2*(i+1)+1) := by simp [E,O,V]
  omega

theorem epos (i : ℕ) : 2 ≤ E i := E_mono.monotone (Nat.zero_le i)
theorem opos (i : ℕ) : 1 ≤ O i := O_mono.monotone (Nat.zero_le i)

theorem eo_ne (i j : ℕ) : E i ≠ O j := by
  rcases eq_or_ne j 0 with rfl | hj
  · have := epos i
    change E i ≠ 1
    omega
  rcases eq_or_ne i 0 with rfl | hi
  · have h := V_strict (Nat.pos_of_ne_zero hj)
    rw [V_zero] at h
    simpa [E,O,hj] using h.ne
  simpa [E,O,hi,hj] using disjoint i j

noncomputable def pos (k : ℕ) :=
  if k = 0 then 0 else if k%2 = 0 then E (k/2-1) else O (k/2)

theorem pos_zero : pos 0 = 0 := rfl
theorem pos_odd (i : ℕ) : pos (2*i+1) = O i := by
  rw [pos,ite_eq_right (by omega),ite_eq_right (by omega),
    show (2*i+1)/2=i by omega]

theorem pos_even (i : ℕ) : pos (2*i+2) = E i := by
  rw [pos,ite_eq_right (by omega),ite_eq_left (by omega),
    show (2*i+2)/2-1=i by omega]

private theorem label (k : ℕ) :
    k = 0 ∨ (∃ i, k = 2*i+1) ∨ (∃ i, k = 2*i+2) := by
  by_cases h : k=0
  · exact .inl h
  by_cases h' : k%2=1
  · exact .inr (.inl ⟨k/2,by omega⟩)
  exact .inr (.inr ⟨k/2-1,by omega⟩)

theorem pos_pos {k : ℕ} (hk : 0 < k) : 0 < pos k := by
  rcases label k with rfl|⟨i,rfl⟩|⟨i,rfl⟩
  · omega
  · rw [pos_odd]; exact opos i
  · rw [pos_even]; have := epos i; omega

theorem position_bijective : Function.Bijective pos := by
  constructor
  · intro j k h
    rcases eq_or_ne j 0 with rfl | hj
    · by_contra hh
      have := pos_pos (k:=k) (by omega)
      rw [pos_zero] at h
      omega
    rcases eq_or_ne k 0 with rfl | hk
    · have := pos_pos (k:=j) (by omega)
      rw [pos_zero] at h
      omega
    rcases label j with hj'|⟨i,rfl⟩|⟨i,rfl⟩ <;>
      rcases label k with hk'|⟨u,rfl⟩|⟨u,rfl⟩ <;> try omega
    · rw [pos_odd,pos_odd] at h
      rw [O_mono.injective h]
    · rw [pos_odd,pos_even] at h
      exact False.elim (eo_ne _ _ h.symm)
    · rw [pos_even,pos_odd] at h
      exact False.elim (eo_ne _ _ h)
    · rw [pos_even,pos_even] at h
      rw [E_mono.injective h]
  · rintro (_|n)
    · exact ⟨0,pos_zero⟩
    rcases cover n with h|h
    · rcases eq_or_ne (low n) 0 with hl|hl
      · rw [hl,U_zero] at h
        exact ⟨1,h⟩
      · exact ⟨2*low n+2,by rw [pos_even,E,ite_eq_right hl,h]⟩
    · rcases eq_or_ne (high n) 0 with hl|hl
      · rw [hl,V_zero] at h
        exact ⟨2,h⟩
      · exact ⟨2*high n+1,by rw [pos_odd,O,ite_eq_right hl,h]⟩

/-- The separation rule for every pair of consecutive labels. -/
theorem separation (k : ℕ) (hk : 0 < k) :
    pos k + k ≤ pos (k+1) ∨ pos (k+1) + k ≤ pos k := by
  rcases label k with rfl|⟨i,rfl⟩|⟨i,rfl⟩
  · omega
  · rw [pos_odd,show 2*i+1+1=2*i+2 by omega,pos_even]
    rcases eq_or_ne i 0 with rfl|hi
    · exact Or.inl le_rfl
    · exact Or.inr (le_of_eq (by simp [O,E,V,hi]))
  · rw [pos_even,show 2*i+2+1=2*(i+1)+1 by omega,pos_odd]
    exact Or.inl (E_le_O i)

/-- Every even label precedes all larger labels. -/
theorem even_before {i k : ℕ} (h : 2*i+2 < k) : E i < pos k := by
  rcases label k with rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · omega
  · rw [pos_odd]
    have h' := O_mono.monotone (show i+1 ≤ j by omega)
    have he := E_le_O i
    omega
  · rw [pos_even]
    exact E_mono (by omega)

noncomputable def seq := Function.invFun pos

theorem at_position (k : ℕ) : seq (pos k) = k :=
  Function.leftInverse_invFun position_bijective.1 k

theorem position_of (n : ℕ) : pos (seq n) = n :=
  Function.rightInverse_invFun position_bijective.2 n

theorem first : seq 0 = 0 ∧ seq 1 = 1 ∧ seq 2 = 2 :=
  ⟨at_position 0,at_position 1,at_position 2⟩

theorem seq_pos {n : ℕ} (hn : 0 < n) : 0 < seq n := by
  have h := position_of n
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,pos_zero] at h
  omega

/-- A prefix test checks unusedness and both possible earlier neighbours.
The required distance is the smaller of the two consecutive labels. -/
def Allowed (a : ℕ → ℕ) (n k : ℕ) : Prop :=
  0 < k ∧ ∀ m, 0 < m → m < n →
    a m ≠ k ∧ (a m+1=k → m+a m ≤ n) ∧ (k+1=a m → m+k ≤ n)

def Greedy (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ ∀ n, 0 < n → IsLeast {k | Allowed a n k} (a n)

theorem legal (n : ℕ) (hn : 0 < n) : Allowed seq n (seq n) := by
  refine ⟨seq_pos hn,?_⟩
  intro m hm hmn
  have hp := position_of m
  have hq := position_of n
  refine ⟨?_,?_,?_⟩
  · intro he
    rw [he] at hp
    omega
  · intro he
    have h := separation _ (seq_pos hm)
    rw [he,hp,hq] at h
    omega
  · intro he
    have h := separation _ (seq_pos hn)
    rw [he,hp,hq] at h
    omega

/-- A skipped odd label k is blocked by its predecessor at the moment
k+1 is placed, and by k+1 itself until its prescribed position. -/
theorem blocked {n i : ℕ} (hlt : 2*i+1 < seq n) (hwait : n < O i) :
    ¬ Allowed seq n (2*i+1) := by
  intro ha
  have hn := position_of n
  have hp := pos_pos (show 0 < seq n by omega)
  rcases i with _|j
  · change n < 1 at hwait
    omega
  have prev := even_before (i:=j) (k:=seq n) (by omega)
  have he := epos j
  have hu : E (j+1) ≤ 2*(j+1)+1 := by simpa [E] using U_le (j+1)
  by_cases ht : E (j+1) < n
  · have hh := ha.2 (E (j+1)) (by have := epos (j+1); omega) ht
    rw [← pos_even,at_position,pos_even] at hh
    have hnext := hh.2.2 (by omega)
    have gap : O (j+1) = E (j+1) + (2*(j+1)+1) := by simp [O,E,V]
    omega
  · have hh := ha.2 (E j) (by omega) (by omega)
    rw [← pos_even,at_position,pos_even] at hh
    have hprev := hh.2.1 (by omega)
    omega

theorem greedy : Greedy seq := by
  refine ⟨first.1,fun n hn => ⟨legal n hn,?_⟩⟩
  intro k hk
  change Allowed seq n k at hk
  have h := hk.1
  by_contra! hlt
  have hwait : n < pos k := by
    rcases lt_trichotomy (pos k) n with ht|ht|ht
    · exact False.elim ((hk.2 _ (pos_pos h) ht).1 (at_position k))
    · have he := at_position k
      rw [ht] at he
      omega
    · exact ht
  rcases label k with rfl|⟨i,rfl⟩|⟨i,rfl⟩
  · omega
  · rw [pos_odd] at hwait
    exact blocked hlt hwait hk
  · rw [pos_even] at hwait
    have hu := even_before hlt
    rw [position_of] at hu
    omega

theorem determined {a : ℕ → ℕ} (h : Greedy a) : a = seq := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact h.1.trans first.1.symm
    have hs : {k | Allowed a n k} = {k | Allowed seq n k} := by
      ext k
      change Allowed a n k ↔ Allowed seq n k
      constructor <;> rintro ⟨hk,hp⟩ <;> refine ⟨hk,fun m hm hmn => ?_⟩
      · rw [← ih _ hmn]
        exact hp _ hm hmn
      · rw [ih _ hmn]
        exact hp _ hm hmn
    have h₁ := h.2 n (Nat.pos_of_ne_zero hn)
    rw [hs] at h₁
    exact h₁.unique (greedy.2 n (Nat.pos_of_ne_zero hn))

theorem A355506 {a : ℕ → ℕ} (h : Greedy a) :
    Function.Bijective a ∧ a 1 = 1 ∧ a 2 = 2 ∧
      ∀ i : ℕ, 0 < i → a (U i) = 2*i+2 ∧ a (V i) = 2*i+1 := by
  rw [determined h]
  refine ⟨⟨Function.LeftInverse.injective position_of,
    Function.RightInverse.surjective at_position⟩,first.2.1,first.2.2,?_⟩
  intro i hi
  constructor
  · simpa only [pos_even,E,ite_eq_right hi.ne'] using at_position (2*i+2)
  · simpa only [pos_odd,O,ite_eq_right hi.ne'] using at_position (2*i+1)

/-- A direct formula for a term, requiring no earlier terms. -/
theorem direct {a : ℕ → ℕ} (h : Greedy a) (n : ℕ) (hn : 2 ≤ n) :
    a (n+1) = if low n < low (n+1) then 2*low (n+1) else 2*high (n+1)-1 := by
  have hpos := (A355506 h).2.2.2
  have hle := low_le n
  have hle' := low_le (n+1)
  have hs := low_step n
  rcases cover n with he | he
  · have hp : 0 < low n := by
      by_contra! ht
      rw [Nat.eq_zero_of_le_zero ht,U_zero] at he
      omega
    have hi := ((partition n _).1.mp he).2
    rw [ite_eq_left hi,← he,(hpos _ hp).1,he]
    omega
  · have hp : 0 < high n := by
      by_contra! ht
      rw [Nat.eq_zero_of_le_zero ht,V_zero] at he
      omega
    have hi := ((partition n _).2.mp he).2
    have ht : ¬ low n < low (n+1) := by unfold high at hi; omega
    rw [ite_eq_right ht,← he,(hpos _ hp).2,he]
    unfold high at *
    omega

private theorem distance (i : ℕ) :
    ((i : ℝ)+1/2)*√2 < U i ∧ (U i : ℝ) ≤ ((i:ℝ)+1/2)*√2 + 1 := by
  unfold U
  push_cast
  exact ⟨Nat.lt_floor_add_one _,add_le_add_left (Nat.floor_le (by positivity)) _⟩

/-- Gaps on the sparse ray are always three or four. -/
theorem gaps (i : ℕ) : V (i+1) = V i + 3 ∨ V (i+1) = V i + 4 := by
  have hu := (distance (i+1)).2
  push_cast at hu
  have hlt : (U (i+1) : ℝ) < (U i:ℝ)+3 := by linarith [(distance i).1,upper]
  have he : U (i+1) < U i + 3 := by exact_mod_cast hlt
  have hm : U i < U (i+1) := U_strict (by omega)
  unfold V
  omega

/-- Bounded vertical errors give exact slopes for both rays.
The odd ray has slope 2-sqrt(2), approximately 0.585786. -/
theorem rays {a : ℕ → ℕ} (h : Greedy a) (i : ℕ) (hi : 0 < i) :
    (1-√2 ≤ (a (U i) : ℝ) - √2*U i ∧ (a (U i) : ℝ) - √2*U i < 1) ∧
    (√2-2 ≤ (a (V i) : ℝ) - (2-√2)*V i ∧ (a (V i) : ℝ) - (2-√2)*V i < 0) := by
  obtain ⟨he,ho⟩ := (A355506 h).2.2.2 i hi
  rw [he,ho,V]
  push_cast
  obtain ⟨hl,hu⟩ := distance i
  have hr : 0 < √2 := by positivity
  have ht : 0 < 2-√2 := by linarith [upper]
  constructor
  · constructor
    · linear_combination mul_le_mul_of_nonneg_left hu hr.le + ((i:ℝ)+1/2) * sq
    · linear_combination mul_lt_mul_of_pos_left hl hr - ((i:ℝ)+1/2) * sq
  · constructor
    · linear_combination mul_le_mul_of_nonneg_left hu ht.le - ((i:ℝ)+1/2) * sq
    · linear_combination mul_lt_mul_of_pos_left hl ht + ((i:ℝ)+1/2) * sq

#print axioms formula
#print axioms cover
#print axioms position_bijective
#print axioms greedy
#print axioms determined
#print axioms A355506
#print axioms direct
#print axioms gaps
#print axioms rays

end GreedyRays
end
