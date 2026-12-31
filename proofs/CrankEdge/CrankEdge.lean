/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A shape refinement of the stable edge of the spt-crank triangle.
  OEIS A220163 and A195011. Use weight m + 1 + k, crank m, and k steps from
  the right. A signed cancellation over subsets leaves one copy of each
  partition of k with at most m + 1 parts throughout the strip k ≤ m + 2.
-/
module
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
namespace CrankEdge
open Finset
noncomputable section

/-- The first partition consists of its least part r and a set a of larger parts. -/
@[ext] structure S (m k : ℕ) where
  r : ℕ
  a : Finset ℕ
  b : Multiset ℕ
  c : Multiset ℕ
  pos : 0 < r
  first : ∀ i ∈ a, r < i
  middle : ∀ i ∈ b, r ≤ i
  last : ∀ i ∈ c, r ≤ i
  crank : b.card = m + c.card
  weight : r + a.val.sum + b.sum + c.sum = m + 1 + k

/-- Remove one from each part and discard zeros. -/
def strip (l : Multiset ℕ) : Multiset ℕ :=
  (l.filter (1 < ·)).map (· - 1)

/-- Pad back to d parts, undoing strip. -/
def liftTo (d : ℕ) (b : Multiset ℕ) : Multiset ℕ :=
  b.map (· + 1) + Multiset.replicate (d - b.card) 1

variable {m k : ℕ}
def S.line (p : S m k) := p.r ::ₘ p.b
def S.shape (p : S m k) := strip p.line
def S.pool (p : S m k) := p.a.val + p.c.map (· + 1)
def S.sign (p : S m k) := (-1 : ℤ) ^ p.a.card



private theorem shift_sum (l : Multiset ℕ) :
    (l.map (· + 1)).sum = l.sum + l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; omega

theorem strip_pos {l : Multiset ℕ} (i : ℕ) (hi : i ∈ strip l) : 0 < i := by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hi
  have := (Multiset.mem_filter.mp hx).2
  omega

theorem strip_short (l : Multiset ℕ) : (strip l).card ≤ l.card := by
  rw [strip, Multiset.card_map]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

theorem lift_strip {l : Multiset ℕ} (hl : ∀ i ∈ l, 0 < i) :
    liftTo l.card (strip l) = l := by
  let u := l.filter (1 < ·)
  let v := l.filter (fun i => ¬1 < i)
  have eq : u + v = l := Multiset.filter_add_not _ _
  have hd : (strip l).map (· + 1) = u := by
    rw [strip, Multiset.map_map]
    refine (Multiset.map_congr (f := (· + 1) ∘ (· - 1)) (g := id) (s := u) rfl ?_).trans
      (Multiset.map_id _)
    intro i hi
    have := (Multiset.mem_filter.mp hi).2
    simp only [Function.comp_apply, id_eq]
    omega
  have he : v = Multiset.replicate v.card 1 := by
    apply Multiset.eq_replicate_card.mpr
    intro i hi
    obtain ⟨h,hi'⟩ := Multiset.mem_filter.mp hi
    have := hl i h
    omega
  have hc := congrArg Multiset.card eq
  rw [Multiset.card_add] at hc
  have hu := congrArg Multiset.card hd
  rw [Multiset.card_map] at hu
  rw [liftTo, hd, show l.card - (strip l).card = v.card by omega, ← he, eq]

theorem strip_lift (d : ℕ) {b : Multiset ℕ} (hb : ∀ i ∈ b, 0 < i) :
    strip (liftTo d b) = b := by
  have hf : (b.map (· + 1)).filter (1 < ·) = b.map (· + 1) := by
    apply Multiset.filter_eq_self.mpr
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hi
    have := hb x hx
    omega
  have hz : (Multiset.replicate (d - b.card) 1).filter (1 < ·) = 0 := by simp [Multiset.mem_replicate]
  rw [strip, liftTo, Multiset.filter_add, hf, hz, add_zero, Multiset.map_map]
  simp

theorem lift_sum {d : ℕ} {b : Multiset ℕ} (hb : b.card ≤ d) :
    (liftTo d b).sum = b.sum + d := by
  rw [liftTo, Multiset.sum_add, shift_sum, Multiset.sum_replicate]
  simp only [smul_eq_mul, mul_one]
  omega

theorem strip_sum {l : Multiset ℕ} (hl : ∀ i ∈ l, 0 < i) :
    (strip l).sum + l.card = l.sum := by
  rw [← lift_sum (strip_short l), lift_strip hl]

#print axioms strip_sum


/-- The shape and the multiset of unassigned parts have total weight k. -/
@[ext] structure Frame (k : ℕ) where
  shape : Multiset ℕ
  pool : Multiset ℕ
  pos : ∀ i ∈ shape, 0 < i
  large : ∀ i ∈ pool, 1 < i
  mass : shape.sum + pool.sum = k

def Frame.code (x : Frame k) :
    Σ j : Fin (k+1), Nat.Partition j.val × Nat.Partition (k - j.val) :=
  ⟨⟨x.shape.sum, by have := x.mass; omega⟩,
    ⟨x.shape, fun h => x.pos _ h, rfl⟩,
    ⟨x.pool, fun h => lt_trans Nat.zero_lt_one (x.large _ h), by dsimp; have := x.mass; omega⟩⟩

instance : Fintype (Frame k) := by
  refine Fintype.ofInjective Frame.code ?_
  intro a b h
  exact Frame.ext (congrArg (fun z => z.2.1.parts) h) (congrArg (fun z => z.2.2.parts) h)

theorem S.line_pos (p : S m k) (i : ℕ) (hi : i ∈ p.line) : 0 < i := by
  rcases Multiset.mem_cons.mp hi with rfl | h
  · exact p.pos
  exact lt_of_lt_of_le p.pos (p.middle _ h)

theorem S.line_card (p : S m k) : p.line.card = m + 1 + p.c.card := by
  rw [line, Multiset.card_cons, p.crank]; omega

def S.frame (p : S m k) : Frame k where
  shape := p.shape
  pool := p.pool
  pos := fun i hi => strip_pos i hi
  large := by
    intro i hi
    rcases Multiset.mem_add.mp hi with h | h
    · exact lt_of_le_of_lt p.pos (p.first _ h)
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp h
    exact Nat.succ_lt_succ (lt_of_lt_of_le p.pos (p.last _ hj))
  mass := by
    have e := strip_sum p.line_pos
    rw [p.line_card, line, Multiset.sum_cons] at e
    rw [shape, line, pool, Multiset.sum_add, shift_sum]
    have := p.weight
    omega

abbrev Painted (k : ℕ) := Σ x : Frame k, ↥(x.pool.toFinset.powerset)

def paint (p : S m k) : Painted k :=
  ⟨p.frame, p.a, Finset.mem_powerset.mpr (by
    intro i hi
    exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hi)))⟩

theorem paint_injective : Function.Injective (paint (m := m) (k := k)) := by
  intro p q h
  have ha : p.a = q.a := congrArg (fun x => x.2.val) h
  have hp : p.pool = q.pool := congrArg (fun x => x.1.pool) h
  have hb : p.shape = q.shape := congrArg (fun x => x.1.shape) h
  rw [S.pool, S.pool, ha] at hp
  have hc : p.c = q.c :=
    Multiset.map_injective (fun _ _ he => Nat.add_right_cancel he) (add_left_cancel hp)
  have hl : p.line = q.line := by
    change strip p.line = strip q.line at hb
    have hg := lift_strip p.line_pos
    rw [hb, p.line_card, hc, ← q.line_card, lift_strip q.line_pos] at hg
    exact hg.symm
  have hmin (v : S m k) (i : ℕ) (hi : i ∈ v.line) : v.r ≤ i := by
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact le_rfl
    exact v.middle i hi
  have hr := le_antisymm (hmin p q.r (hl.symm ▸ Multiset.mem_cons_self _ _))
    (hmin q p.r (hl ▸ Multiset.mem_cons_self _ _))
  rw [S.line, S.line, hr] at hl
  exact S.ext hr ha ((Multiset.cons_inj_right _).mp hl) hc

instance : Fintype (S m k) := Fintype.ofInjective paint paint_injective

#print axioms paint_injective


/-- A nonempty pool costs at least two units. In this strip the line
must therefore contain a one, no matter how the pool is colored. -/
theorem Frame.short (x : Frame k) (hk : k ≤ m + 2) (hp : x.pool ≠ 0) :
    x.shape.card ≤ m := by
  obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hp)
  have := x.large i hi
  have := Multiset.le_sum_of_mem hi
  have := x.mass
  have := strip_sum x.pos
  omega

theorem edge_bound (p : S m k) (hk : k ≤ m + 2) : p.shape.card ≤ m + 1 := by
  by_cases h : p.pool = 0
  · have hc := congrArg Multiset.card h
    rw [S.pool, Multiset.card_add, Multiset.card_map, Multiset.card_zero] at hc
    have hu := strip_short p.line
    rw [p.line_card] at hu
    rw [S.shape]
    omega
  exact Nat.le_succ_of_le (p.frame.short hk h)

theorem lift_pos {d : ℕ} {b : Multiset ℕ} (i : ℕ) (hi : i ∈ liftTo d b) : 0 < i := by
  rcases Multiset.mem_add.mp hi with h | h
  · obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp h
    exact Nat.succ_pos _
  rw [Multiset.eq_of_mem_replicate h]
  exact Nat.zero_lt_one

private theorem split_line {l : Multiset ℕ} (hl : 0 < l.card) :
    ∃ r b, r ::ₘ b = l ∧ ∀ i ∈ l, r ≤ i := by
  obtain ⟨j,hj⟩ := Multiset.card_pos_iff_exists_mem.mp hl
  obtain ⟨r,hr,hm⟩ := Finset.exists_min_image l.toFinset id
    ⟨j, Multiset.mem_toFinset.mpr hj⟩
  exact ⟨r, l.erase r, Multiset.cons_erase (Multiset.mem_toFinset.mp hr),
    fun i hi => hm i (Multiset.mem_toFinset.mpr hi)⟩

private theorem unpool (x : Frame k) (a : Finset ℕ) (ha : a ⊆ x.pool.toFinset) :
    ∃ c : Multiset ℕ, a.val + c.map (· + 1) = x.pool := by
  have hle : a.val ≤ x.pool :=
    (Finset.val_le_iff.mpr ha).trans (by rw [Multiset.toFinset_val]; exact Multiset.dedup_le _)
  obtain ⟨d, hd⟩ := exists_add_of_le hle
  refine ⟨d.map (· - 1), ?_⟩
  have hi : (d.map (· - 1)).map (· + 1) = d := by
    rw [Multiset.map_map]
    refine (Multiset.map_congr (g := id) rfl ?_).trans (Multiset.map_id _)
    intro i hi
    have := x.large i (hd.symm ▸ Multiset.mem_add.mpr (Or.inr hi))
    simp only [Function.comp_apply, id_eq]
    omega
  rw [hi, ← hd]

theorem paint_onto (hk : k ≤ m + 2) (z : Painted k)
    (hz : z.1.shape.card ≤ m + 1) : ∃ p : S m k, paint p = z := by
  obtain ⟨x, a, ha⟩ := z
  change x.shape.card ≤ m + 1 at hz
  obtain ⟨c, hc⟩ := unpool x a (Finset.mem_powerset.mp ha)
  let d := m + 1 + c.card
  let l := liftTo d x.shape
  have hd : x.shape.card ≤ d := by unfold d; omega
  have hl : l.card = d := by
    unfold l
    rw [liftTo, Multiset.card_add, Multiset.card_map,
      Multiset.card_replicate]; omega
  obtain ⟨r,b,he,hm⟩ := split_line (show 0 < l.card by rw [hl]; unfold d; omega)
  have hr : r ∈ l := he ▸ Multiset.mem_cons_self _ _
  have hsmall (i : ℕ) (hi : i ∈ x.pool) : r < i := by
    have hu := x.short hk (by intro H; rw [H] at hi; exact Multiset.notMem_zero _ hi)
    have hone : 1 ∈ l := Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_replicate.mpr ⟨by unfold d; omega, rfl⟩))
    exact lt_of_le_of_lt (hm _ hone) (x.large i hi)
  let p : S m k := {
    r := r, a := a, b := b, c := c
    pos := lift_pos r hr
    first := fun i hi => hsmall i (hc ▸ Multiset.mem_add.mpr (Or.inl hi))
    middle := fun i hi => hm i (he ▸ Multiset.mem_cons_of_mem hi)
    last := fun i hi => Nat.lt_succ_iff.mp (hsmall (i+1)
      (hc ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨i,hi,rfl⟩))))
    crank := by
      rw [← he, Multiset.card_cons] at hl
      unfold d at hl
      omega
    weight := by
      have h₁ : l.sum = x.shape.sum + d := lift_sum hd
      rw [← he, Multiset.sum_cons] at h₁
      have h₂ := x.mass
      rw [← hc, Multiset.sum_add, shift_sum] at h₂
      unfold d at h₁
      omega }
  have hF : p.frame = x := by
    refine Frame.ext ?_ hc
    change strip (r ::ₘ b) = _
    rw [he]
    exact strip_lift _ x.pos
  refine ⟨p, Sigma.ext hF ?_⟩
  refine (Subtype.heq_iff_coe_eq ?_).mpr rfl
  change ∀ y, y ∈ p.frame.pool.toFinset.powerset ↔ y ∈ x.pool.toFinset.powerset
  rw [hF]
  exact fun _ => Iff.rfl

#print axioms paint_onto


/-- Net number of S-partitions with given nonnegative crank, k from the edge. -/
def net (m k : ℕ) : ℤ := ∑ p : S m k, p.sign

private theorem color_sum (h : Multiset ℕ) :
    (∑ a : ↥h.toFinset.powerset, (-1 : ℤ) ^ a.val.card) =
      if h = 0 then 1 else 0 := by
  change (∑ a ∈ h.toFinset.powerset.attach, (-1 : ℤ) ^ a.val.card) = _
  rw [Finset.sum_attach _ (fun a : Finset ℕ => (-1 : ℤ) ^ a.card),
    Finset.sum_powerset_neg_one_pow_card]
  simp

/-- Empty pools correspond to ordinary partitions. -/
def clear (b : Nat.Partition k) : Frame k :=
  ⟨b.parts, 0, fun _ hi => b.parts_pos hi, by simp, by simp [b.parts_sum]⟩

/-- Cancellation holds separately at every shape and every pool. -/
theorem projection (hk : k ≤ m + 2) (F : Multiset ℕ → Multiset ℕ → ℤ) :
    (∑ p : S m k, p.sign * F p.shape p.pool) =
      ∑ b : Nat.Partition k with b.parts.card ≤ m + 1, F b.parts 0 := by
  classical
  calc
    _ = ∑ z : Painted k with z.1.shape.card ≤ m + 1,
        (-1 : ℤ) ^ z.2.val.card * F z.1.shape z.1.pool := by
      refine Finset.sum_bij (fun p _ => paint p) ?_ ?_ ?_ (by intros; rfl)
      · exact fun p _ => Finset.mem_filter.mpr ⟨mem_univ _, edge_bound p hk⟩
      · exact fun _ _ _ _ h => paint_injective h
      · intro z hz
        obtain ⟨p,hp⟩ := paint_onto hk z (Finset.mem_filter.mp hz).2
        exact ⟨p,mem_univ _,hp⟩
    _ = ∑ x : Frame k with x.shape.card ≤ m + 1 ∧ x.pool = 0, F x.shape 0 := by
      rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hs : x.shape.card ≤ m + 1
      · simp only [hs, ite_true, true_and, ← Finset.sum_mul]
        rw [color_sum]
        by_cases hp : x.pool = 0 <;> simp [hp]
      simp [hs]
    _ = _ := by
      symm
      refine Finset.sum_bij (fun b _ => clear b) ?_ ?_ ?_ (by intros; rfl)
      · exact fun b hb => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2,rfl⟩
      · exact fun _ _ _ _ h => Nat.Partition.ext (congrArg Frame.shape h)
      · intro x hx
        obtain ⟨_,hu,hp⟩ := mem_filter.mp hx
        have e := x.mass
        rw [hp, Multiset.sum_zero, add_zero] at e
        exact ⟨⟨x.shape,fun h => x.pos _ h,e⟩, mem_filter.mpr ⟨mem_univ _,hu⟩,
          Frame.ext rfl hp.symm⟩

#print axioms projection


def partitions (k : ℕ) : ℤ := Fintype.card (Nat.Partition k)

def ones (k : ℕ) : Nat.Partition k where
  parts := Multiset.replicate k 1
  parts_pos := by
    intro i hi
    rw [Multiset.eq_of_mem_replicate hi]
    exact Nat.zero_lt_one
  parts_sum := by simp

theorem length_le (b : Nat.Partition k) : b.parts.card ≤ k := by
  have e := strip_sum (l := b.parts) (fun _ h => b.parts_pos h)
  rw [b.parts_sum] at e
  omega

theorem longest (b : Nat.Partition k) : b.parts.card = k ↔ b = ones k := by
  constructor
  · intro h
    have hp : ∀ i ∈ b.parts, 0 < i := fun _ hi => b.parts_pos hi
    have e := strip_sum hp
    rw [b.parts_sum, h] at e
    have hs : strip b.parts = 0 := by
      by_contra hn
      obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hn)
      have := strip_pos i hi
      have := Multiset.le_sum_of_mem hi
      omega
    have hu := lift_strip hp
    rw [h, hs, liftTo] at hu
    apply Nat.Partition.ext
    simpa [ones] using hu.symm
  · rintro rfl
    simp [ones]

theorem stable (hk : k ≤ m + 1) : net m k = partitions k := by
  have e := projection (m := m) (k := k) (by omega) (fun _ _ => 1)
  have h : (univ.filter fun b : Nat.Partition k => b.parts.card ≤ m + 1) = univ :=
    filter_true_of_mem (fun b _ => (length_le b).trans hk)
  rw [h] at e
  simpa [net, partitions] using e

theorem boundary (m : ℕ) : net m (m+2) = partitions (m+2) - 1 := by
  have e := projection (m := m) (k := m+2) le_rfl (fun _ _ => 1)
  have h : (univ.filter fun b : Nat.Partition (m+2) => b.parts.card ≤ m + 1) =
      univ.erase (ones (m+2)) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq, ← longest]
    have := length_le b
    omega
  rw [h] at e
  have he := Finset.sum_erase_add (univ : Finset (Nat.Partition (m+2))) (fun _ => (1:ℤ))
    (mem_univ (ones (m+2)))
  rw [eq_sub_iff_add_eq.mpr he] at e
  simpa [net, partitions] using e

/-- The reversed row entry is defined here on the natural domain k < n. -/
def reversed (n k : ℕ) : ℤ := net (n - 1 - k) k

theorem stable_rows {n : ℕ} (hn : 2*k ≤ n) : reversed n k = partitions k := by
  exact stable (by omega)

theorem sharp (hk : 2 ≤ k) : reversed (2*k-1) k = partitions k - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [reversed, show 2*(m+2)-1-1-(m+2) = m by omega, boundary]

#print axioms stable
#print axioms boundary
#print axioms stable_rows
#print axioms sharp


/-- The threshold cannot be improved, even if only actual row entries are tested. -/
theorem first_constant (k n : ℕ) (hk : 2 ≤ k) :
    (∀ j ≥ n, k < j → reversed j k = partitions k) ↔ 2*k ≤ n := by
  constructor
  · intro h
    by_contra hlt
    have he := h (2*k-1) (by omega) (by omega)
    rw [sharp hk] at he
    omega
  · exact fun h _ hj _ => stable_rows (h.trans hj)

/-- Insert the actual row number for a crank m. -/
theorem reversed_index (m k : ℕ) : reversed (m + 1 + k) k = net m k := by
  rw [reversed, show m + 1 + k - 1 - k = m by omega]

#print axioms first_constant
#print axioms reversed_index

end
end CrankEdge
end
