/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Which triangle counts are possible on n vertices?
  A criterion for the support of OEIS A263340, using two stars
  with shared leaves. The sparse range uses TriangleWindow.
-/
module
public import TriangleWindow
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace TriangleSpectrum
noncomputable section
open Finset TriangleWindow
open scoped Classical

abbrev T (n : ℕ) : ℕ := n.choose 2

theorem Tstep (n : ℕ) : T (n+1) = T n + n := by
  unfold T
  rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]

theorem T3step (n : ℕ) : (n+1).choose 3 = n.choose 3 + T n := by
  rw [Nat.choose_succ_succ n 2, add_comm]

theorem Tadd (a b : ℕ) : T (a+b) = T a + T b + a*b := by
  linarith [twice_pairs a, twice_pairs b, twice_pairs (a+b)]

theorem Tmono {a b : ℕ} (h : a ≤ b) : T a ≤ T b := Nat.choose_le_choose _ h

theorem Tstrict {a b : ℕ} (ha : 0 < a) (h : a < b) : T a < T b :=
  lt_of_lt_of_le (by rw [Tstep]; omega : T a < T (a+1)) (Tmono h)

/-- Missing edges, missing triangles and missing neighbors, on s. -/
def E (G : SimpleGraph ℕ) (s : Finset ℕ) : ℕ := T (#s) - #(cl G s 2)
def Z (G : SimpleGraph ℕ) (s : Finset ℕ) : ℕ := (#s).choose 3 - #(cl G s 3)
def missing (G : SimpleGraph ℕ) (s : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (s.erase x) \ nbr G s x
def deg (G : SimpleGraph ℕ) (s : Finset ℕ) (x : ℕ) : ℕ := #(missing G s x)

variable {G : SimpleGraph ℕ} {s t : Finset ℕ} {x y n k e w d : ℕ}

theorem edge (G : SimpleGraph ℕ) (s : Finset ℕ) :
    #(cl G s 2) + E G s = T (#s) := Nat.add_sub_of_le (cl_bound G s 2)

theorem tri (G : SimpleGraph ℕ) (s : Finset ℕ) :
    #(cl G s 3) + Z G s = (#s).choose 3 := Nat.add_sub_of_le (cl_bound G s 3)

theorem nbr_sub (G : SimpleGraph ℕ) (s : Finset ℕ) (x : ℕ) :
    nbr G s x ⊆ s.erase x := fun _ h =>
  mem_erase.mpr ⟨(mem_nbr.mp h).2.ne.symm, (mem_nbr.mp h).1⟩

theorem deg_add (G : SimpleGraph ℕ) (s : Finset ℕ) (x : ℕ) :
    deg G s x + #(nbr G s x) = #(s.erase x) :=
  card_sdiff_add_card_eq_card (nbr_sub G s x)

theorem mem_missing : y ∈ missing G s x ↔ y ∈ s ∧ y ≠ x ∧ ¬ G.Adj x y := by
  simp only [missing, mem_sdiff, mem_erase, mem_nbr]
  tauto

theorem deg_mono (G : SimpleGraph ℕ) (x : ℕ) (h : t ⊆ s) : deg G t x ≤ deg G s x := by
  apply card_le_card
  intro y hy
  obtain ⟨a, b⟩ := mem_missing.mp hy
  exact mem_missing.mpr ⟨h a, b⟩

theorem erase_size (hx : x ∈ s) : #(s.erase x) + 1 = #s := card_erase_add_one hx

theorem edge_step (G : SimpleGraph ℕ) (hx : x ∈ s) :
    E G s = E G (s.erase x) + deg G s x := by
  have hs := split_old G hx 1
  rw [cl_one] at hs
  change #(cl G s 2) = #(cl G (s.erase x) 2) + #(nbr G s x) at hs
  have hc : T (#s) = T (#(s.erase x)) + #(s.erase x) := by
    rw [← Tstep, erase_size hx]
  have := deg_add G s x
  have := edge G s
  have := edge G (s.erase x)
  omega

/-- Count lost triples through x by separating its missing neighbors. -/
theorem loss_step (G : SimpleGraph ℕ) (hx : x ∈ s) :
    Z G s + T (deg G s x) + 2 * deg G s x =
      Z G (s.erase x) + deg G s x * #s + E G (nbr G s x) := by
  have hc : (#s).choose 3 = (#(s.erase x)).choose 3 + T (#(s.erase x)) := by
    rw [← T3step, erase_size hx]
  have hp := Tadd (deg G s x) (#(nbr G s x))
  rw [deg_add] at hp
  have hprod : deg G s x * #s =
      deg G s x * (deg G s x + #(nbr G s x) + 1) := by rw [deg_add, erase_size hx]
  linarith [split_old G hx 2, tri G s, tri G (s.erase x), edge G (nbr G s x),
    twice_pairs (deg G s x)]



/-- Removing vertices that each miss at most b neighbors drops at most
b missing edges per removed vertex. -/
theorem compare_E (h : t ⊆ s) (hd : ∀ x ∈ s, x ∉ t → deg G s x ≤ d) :
    E G t ≤ E G s ∧ E G s ≤ E G t + (#s - #t)*d := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s ⊆ t
    · rw [Subset.antisymm h hs]
      simp
    obtain ⟨x, hx, hxt⟩ := exists_of_ssubset (show t ⊂ s from ⟨h, hs⟩)
    have ht : t ⊆ s.erase x := subset_erase.mpr ⟨h, hxt⟩
    obtain ⟨lo, hi⟩ := ih _ (erase_ssubset hx) ht (fun y hy hn =>
      (deg_mono G y (erase_subset x s)).trans (hd y (mem_erase.mp hy).2 hn))
    have hc := erase_size hx
    have hle := card_le_card ht
    rw [edge_step G hx, show #s - #t = #(s.erase x) - #t + 1 by omega, add_mul, one_mul]
    have := hd x hx hxt
    omega

theorem E_mono (G : SimpleGraph ℕ) (h : t ⊆ s) : E G t ≤ E G s :=
  (compare_E (G := G) (d := #s) h (fun x _ _ =>
    (deg_add G s x ▸ show deg G s x ≤ deg G s x + #(nbr G s x) from
      Nat.le_add_right _ _).trans (card_le_card (erase_subset _ _)))).1

theorem neighbor_drop (hx : x ∈ s) (h : ∀ y ∈ s, deg G s y ≤ d+1) :
    E G (s.erase x) ≤ E G (nbr G s x) + deg G s x * d := by
  have hd : ∀ y ∈ s.erase x, y ∉ nbr G s x → deg G (s.erase x) y ≤ d := by
    intro y hy hy'
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    have ha : ¬G.Adj y x := fun ha => hy' (mem_nbr.mpr ⟨hy, ha.symm⟩)
    have hsub : insert x (missing G (s.erase x) y) ⊆ missing G s y := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_missing.mpr ⟨hx, hne.symm, ha⟩
      · obtain ⟨a, b⟩ := mem_missing.mp hz
        exact mem_missing.mpr ⟨(mem_erase.mp a).2, b⟩
    have hm : x ∉ missing G (s.erase x) y := fun a =>
      notMem_erase x s (mem_missing.mp a).1
    have hc := (card_le_card hsub).trans (h y hy)
    rw [card_insert_of_notMem hm] at hc
    exact Nat.le_of_succ_le_succ hc
  have he := (compare_E (nbr_sub G s x) hd).2
  rw [show #(s.erase x) - #(nbr G s x) = deg G s x by
    have := deg_add G s x
    omega] at he
  exact he

/-- The deficit corrected for the number of missing edges. -/
def W (G : SimpleGraph ℕ) (s : Finset ℕ) : ℕ :=
  E G s * #s - (Z G s + 2 * E G s)

theorem accounting (G : SimpleGraph ℕ) (s : Finset ℕ) :
    Z G s + 2 * E G s + W G s = E G s * #s := by
  apply Nat.add_sub_of_le
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · simp [he, E, Z, T]
    have hp : E G s * #s = (E G (s.erase x) + deg G s x) * (#(s.erase x) + 1) := by
      rw [← edge_step G hx, erase_size hx]
    have hg : deg G s x * #s = deg G s x * (#(s.erase x) + 1) := by rw [erase_size hx]
    linarith [ih _ (erase_ssubset hx), edge_step G hx, loss_step G hx, E_mono G (nbr_sub G s x),
      Nat.zero_le (T (deg G s x))]

theorem W_step (G : SimpleGraph ℕ) (hx : x ∈ s) :
    W G s + E G (nbr G s x) =
      W G (s.erase x) + T (deg G s x) + E G (s.erase x) := by
  have hp : E G s * #s = E G (s.erase x) * (#(s.erase x)+1) + deg G s x * #s := by
    rw [erase_size hx, ← add_mul, ← edge_step G hx]
  linarith [accounting G s, accounting G (s.erase x), edge_step G hx, loss_step G hx]

theorem W_lower (G : SimpleGraph ℕ) (hx : x ∈ s) : T (deg G s x) ≤ W G s := by
  have := E_mono G (nbr_sub G s x)
  have := W_step G hx
  omega


/-- Each of any j omitted edges costs n−2 triples. A pair can cause
at most one double count. No bound on the other omitted edges is needed. -/
theorem loss_floor (hj : e ≤ E G s) :
    e * #s ≤ Z G s + T e + 2 * e := by
  induction s using Finset.strongInductionOn generalizing e with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · simp [he]
    have hstep := loss_step G hx
    have he := edge_step G hx
    have hn := erase_size hx
    let a := deg G s x
    by_cases h : a ≤ e
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have hj' : j ≤ E G (s.erase x) := by dsimp [a] at *; omega
      have hu : j ≤ a*j + E G (nbr G s x) := by
        by_cases ha : a = 0
        · have hd := deg_add G s x
          have heq : nbr G s x = s.erase x := eq_of_subset_of_card_le (nbr_sub G s x)
            (by change deg G s x = 0 at ha; omega)
          rw [ha, zero_mul, zero_add, heq]
          exact hj'
        · exact (Nat.le_mul_of_pos_left j (by omega : 0 < a)).trans (Nat.le_add_right ..)
      have hjn : j * #s = j * #(s.erase x) + j := by rw [← hn, Nat.mul_succ]
      have hi := ih _ (erase_ssubset hx) hj'
      rw [Tadd, add_mul]
      dsimp [a] at *
      linarith
    · have ha : a + 1 ≤ #s := by
        have := deg_add G s x
        dsimp [a]
        omega
      have hd : a+e+3 ≤ 2*#s := by omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (by omega : e ≤ a)
      have hp := Nat.mul_le_mul_left j hd
      change deg G s x = e+j at hj
      dsimp [a] at hp
      rw [hj] at hstep hp
      linarith only [hp, hstep, twice_pairs (e+j), twice_pairs e,
        Nat.zero_le (Z G (s.erase x)), Nat.zero_le (E G (nbr G s x))]

theorem W_upper (G : SimpleGraph ℕ) (s : Finset ℕ) : W G s ≤ T (E G s) := by
  have := loss_floor (G := G) (s := s) le_rfl
  have := accounting G s
  omega

/-- A vertex of missing degree d separates its d incident edges
from the others. The latter can each contribute at most one extra unit. -/
theorem W_vertex (G : SimpleGraph ℕ) (hx : x ∈ s) :
    W G s ≤ T (deg G s x) + T (E G (s.erase x)+1) := by
  rw [Tstep]
  have := W_step G hx
  have := W_upper G (s.erase x)
  omega

theorem W_small_degree (hd : ∀ x ∈ s, deg G s x ≤ d+1) :
    2 * W G s ≤ 3 * E G s * d := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · simp [he, W]
    have h := ih _ (erase_ssubset hx) (fun y hy =>
      (deg_mono G y (erase_subset x s)).trans (hd y (mem_erase.mp hy).2))
    rw [edge_step G hx]
    linarith [W_step G hx, neighbor_drop hx hd, twice_pairs (deg G s x),
      Nat.mul_le_mul_left (deg G s x) (hd x hx)]



/-- There is no integer strictly between consecutive integers. -/
theorem consecutive (a b : ℕ) : (2*b+1)*a ≤ a*a + b*(b+1) := by
  rcases Nat.lt_or_ge b a with h | h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

theorem small_estimate {u v : ℕ} (h : T (v+1) + 2 ≤ u) :
    3*(u+v)*(v-1) ≤ 2*(T u + T (v+1)) := by
  have ht : 2 * T (v+1) = v*v+v := by linarith [twice_pairs (v+1)]
  have he : 3*v ≤ u+1 := by linarith [consecutive v 2]
  by_cases hv : v = 0
  · simp [hv]
  have hv1 : v-1+1 = v := by omega
  have hL := Nat.mul_le_mul_left u he
  have hR := congrArg (fun z => 3*(u+v)*z) hv1
  rcases le_or_gt v 2 with h2 | h2
  · linarith [twice_pairs u, Nat.mul_le_mul_left v h2, Nat.zero_le u]
  · have hu : 6 ≤ u := by omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le he
    have hp : u * (u+1) = u * (3*v+j) := congrArg (u * ·) hj
    linarith [twice_pairs u, consecutive v 3, Nat.mul_le_mul_right j hu]

theorem Tconvex {a b c d : ℕ} (h1 : b ≤ c) (h2 : c ≤ a) (hs : c+d = a+b) :
    T c + T d ≤ T a + T b := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [show d = b+i by omega, Tadd b i, Tadd c i]
  linarith [Nat.mul_le_mul_right i h1]

/-- A gap theorem for the corrected count. For e = u+v missing edges,
the portion from T u up to T (u+1) stops at T u + T (v+1). -/
theorem corrected_cap {u v : ℕ} (he : E G s = u+v) (hw : W G s < T (u+1)) :
    W G s ≤ T u + T (v+1) := by
  rw [Tstep] at hw
  by_cases hg : T (v+1) + 2 ≤ u
  · by_cases h : ∀ x ∈ s, deg G s x ≤ v
    · have hb := W_small_degree (d := v-1) (G := G) (s := s) (fun x hx =>
        (h x hx).trans (by omega))
      rw [he] at hb
      have := small_estimate hg
      omega
    · push Not at h
      obtain ⟨x, hx, hd⟩ := h
      have hu : deg G s x ≤ u := by
        by_contra! h
        have hm := (Tmono h).trans (W_lower G hx)
        rw [Tstep] at hm
        omega
      apply (W_vertex G hx).trans
      apply Tconvex hd hu
      have := edge_step G hx
      omega
  · omega

#print axioms corrected_cap


/-- For a desired correction w in the u-th triangular interval,
this is the exact test at the least possible edge budget e. -/
def Fits (e u w : ℕ) : Prop := u ≤ e ∧ w ≤ T u + T (e-u+1)

/-- Failing the test leaves too little room for the next edge budget. -/
theorem next_budget {u : ℕ} (hlo : T u ≤ w) (hhi : w < T (u+1))
    (h : ¬ Fits e u w) : T (e+1) ≤ 2*w := by
  rcases Nat.lt_or_ge e u with hlt | hle
  · exact (Tmono hlt).trans (by omega)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hr : T u + T (v+1) + 1 ≤ w := by
    by_contra! hn
    exact h ⟨hle, by rw [Nat.add_sub_cancel_left]; omega⟩
  rw [Tstep] at hhi
  have hu : 2*(v+1) ≤ u+1 := by
    linarith [twice_pairs (v+1), consecutive v 1]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show v+1 ≤ u by omega)
  have hj' : v+1 ≤ j+1 := by omega
  rw [add_assoc, Tadd]
  rw [hj] at hr ⊢
  linarith [twice_pairs (v+1+j), twice_pairs (v+1), consecutive j 1]

theorem necessity {u : ℕ} (he : 0 < e)
    (hz : Z G s + w = e*(#s-2)) (hw : w < #s-2)
    (hlo : T u ≤ w) (hhi : w < T (u+1)) : Fits e u w := by
  have hs : #s-2+2 = #s := by omega
  have ha := accounting G s
  have hprod : E G s * (#s-2) + 2 * E G s = E G s * #s := by
    rw [mul_comm 2, ← mul_add, hs]
  have hle : e ≤ E G s := by
    by_contra! h
    have := Nat.mul_le_mul_right (#s-2) (show E G s + 1 ≤ e by omega)
    rw [add_mul, one_mul] at this
    omega
  rcases hle.eq_or_lt with heq | hgt
  · rw [← heq] at hprod ha
    have hW : W G s = w := by omega
    have hu : u ≤ e := by
      by_contra! h
      have hb := W_upper G s
      rw [hW, ← heq] at hb
      exact (Tstrict he h).not_ge (hlo.trans hb)
    refine ⟨hu, ?_⟩
    rw [← hW] at hhi ⊢
    exact corrected_cap (by omega) hhi
  · by_contra h
    have hh := next_budget hlo hhi h
    have hf := loss_floor hgt
    have hmul : (e+1)*(#s-2+2) = (e+1)*#s := by rw [hs]
    linarith

#print axioms necessity


/-- Extend the induced graph by making n adjacent to precisely R
among the old vertices. -/
def join (G : SimpleGraph ℕ) (n : ℕ) (R : Finset ℕ) : SimpleGraph ℕ where
  Adj i j := (i ≠ n ∧ j ≠ n ∧ G.Adj i j) ∨
    (i = n ∧ j ≠ n ∧ j ∈ R) ∨ (j = n ∧ i ≠ n ∧ i ∈ R)
  symm := by
    constructor
    rintro i j (⟨a, b, h⟩ | h | h)
    · exact .inl ⟨b, a, h.symm⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  loopless := by
    constructor
    rintro i (⟨_, _, h⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩)
    · exact h.ne rfl
    · exact b a
    · exact b a

variable {R : Finset ℕ}

theorem join_old (G : SimpleGraph ℕ) (R : Finset ℕ) (hs : n ∉ s) (r : ℕ) :
    cl (join G n R) s r = cl G s r := by
  ext t
  rw [mem_cl, mem_cl]
  have h (ht : t ⊆ s) {i j : ℕ} (hi : i ∈ (t : Set ℕ)) (hj : j ∈ (t : Set ℕ)) :
      (join G n R).Adj i j ↔ G.Adj i j := by
    have a : i ≠ n := fun he => hs (he ▸ ht hi)
    have b : j ≠ n := fun he => hs (he ▸ ht hj)
    simp [join, a, b]
  exact ⟨fun ⟨ht, c⟩ => ⟨ht, fun _ a _ b u => (h ht a b).mp (c.isClique a b u), c.card_eq⟩,
    fun ⟨ht, c⟩ => ⟨ht, fun _ a _ b u => (h ht a b).mpr (c.isClique a b u), c.card_eq⟩⟩

theorem join_nbr (G : SimpleGraph ℕ) (R : Finset ℕ) (hs : n ∉ s) :
    nbr (join G n R) (insert n s) n = s ∩ R := by
  ext y
  by_cases h : y = n
  · simp [h, hs]
  · simp [h, join]

theorem join_data (G : SimpleGraph ℕ) (hR : R ⊆ range n) (hd : #R+d=n) :
    E (join G n R) (range (n+1)) = E G (range n) + d ∧
    W (join G n R) (range (n+1)) + E G R = W G (range n) + T d + E G (range n) := by
  let H := join G n R
  have hx : n ∈ range (n+1) := mem_range.mpr (by omega)
  have her : (range (n+1)).erase n = range n := by
    rw [range_add_one, erase_insert notMem_range_self]
  have hn : nbr H (range (n+1)) n = R := by
    rw [range_add_one, join_nbr G R notMem_range_self, inter_eq_right.mpr hR]
  have hg : deg H (range (n+1)) n = d := by
    have hh := deg_add H (range (n+1)) n
    rw [hn, her, card_range] at hh
    omega
  have he : E H (range n) = E G (range n) := by
    unfold E
    rw [join_old G R notMem_range_self]
  have hw : W H (range n) = W G (range n) := by
    unfold W Z
    rw [he, join_old G R notMem_range_self]
  have hsub : E H R = E G R := by
    unfold E
    rw [join_old G R (fun hm => notMem_range_self (hR hm))]
  have he' := edge_step H hx
  have hw' := W_step H hx
  rw [her, he, hg] at he'
  rw [her, he, hw, hn, hg, hsub] at hw'
  exact ⟨he', hw'⟩

theorem top_cl (s : Finset ℕ) (k : ℕ) : #(cl ⊤ s k) = (#s).choose k := by
  have h : cl ⊤ s k = s.powersetCard k := by
    ext t
    rw [mem_cl, mem_powersetCard, SimpleGraph.isNClique_iff]
    simp only [SimpleGraph.IsClique.top, true_and]
  rw [h, card_powersetCard]

theorem E_top (s : Finset ℕ) : E ⊤ s = 0 := by simp [E, top_cl, T]

theorem star_data (hR : R ⊆ range n) (hd : #R+d=n) :
    E (join ⊤ n R) (range (n+1)) = d ∧ W (join ⊤ n R) (range (n+1)) = T d := by
  have hw : W ⊤ (range n) = 0 := by simp [W, E_top]
  simpa only [hw, E_top, zero_add, add_zero] using join_data ⊤ hR hd


theorem as_ok (hE : E G (range n) = e) (hW : W G (range n) = w) : Ok n e w := by
  subst e w
  have he := edge G (range n)
  have hz := tri G (range n)
  have hw := accounting G (range n)
  rw [card_range] at he hz hw
  exact ⟨G, he, by omega⟩

theorem one_star (u : ℕ) : Ok (u+1) u (T u) := by
  obtain ⟨he, hw⟩ := star_data (empty_subset (range u)) (d := u) (by simp)
  exact as_ok he hw

/-- Two centers miss u and v neighbors, with exactly b common leaves.
In the second center's neighborhood only u−b edges are missing. -/
theorem two_stars {u v b : ℕ} (hb : b ≤ v) (hv : v ≤ u) :
    Ok (u+(v-b)+2) (u+v) (T u + T v + b) := by
  let m := u+(v-b)
  let R := range m \ range u
  let H := join ⊤ m R
  have hu : u ≤ m := by dsimp [m]; omega
  have hr : #R+u=m := by
    simpa [R] using card_sdiff_add_card_eq_card (range_mono hu)
  obtain ⟨he, hw⟩ := star_data (show R ⊆ range m from sdiff_subset) hr
  let S := insert m (range (u-b))
  have hm : m ∉ range (u-b) := by rw [mem_range]; omega
  have hs : S ⊆ range (m+1) := by
    rw [range_add_one]
    exact insert_subset_insert m (range_mono (by omega))
  have hs' : #S + v = m+1 := by
    dsimp only [S]
    rw [card_insert_of_notMem hm, card_range]
    dsimp [m]
    omega
  have hnil : range (u-b) ∩ R = ∅ := by
    ext i
    simp [R]
    omega
  have hcount : E H S = u-b := by
    have hm' : m ∈ S := mem_insert_self ..
    have hne : nbr H S m = ∅ := (join_nbr ⊤ R hm).trans hnil
    have her : S.erase m = range (u-b) := erase_insert hm
    have hde := deg_add H S m
    rw [hne, her, card_empty, add_zero, card_range] at hde
    rw [edge_step H hm', her, hde]
    have hz : E H (range (u-b)) = 0 := by
      unfold E
      rw [join_old ⊤ R hm]
      exact E_top _
    rw [hz, zero_add]
  obtain ⟨he', hw'⟩ := join_data H hs hs'
  rw [he] at he'
  rw [hcount, he, hw] at hw'
  have hW : W (join H (m+1) S) (range (m+1+1)) = T u + T v + b := by omega
  exact as_ok he' hW

theorem add_matching (h : Ok n e w) (r : ℕ) : Ok (n+2*r) (e+r) w := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [Nat.mul_succ, ← add_assoc]
    exact (attach_leaf (fresh ih)).2.forget

/-- Select the least v with r ≤ T(v+1), then share r−T(v) leaves. -/
theorem decompose {r u p : ℕ} (hr : r < u) (hp : r ≤ T (p+1)) :
    ∃ v b, v ≤ p ∧ v ≤ u ∧ b ≤ v ∧ r = T v + b := by
  have hex : ∃ j : ℕ, r ≤ T (j+1) := ⟨p, hp⟩
  let v := Nat.find hex
  have hv : v ≤ p := Nat.find_min' hex hp
  have hv' : r ≤ T (v+1) := Nat.find_spec hex
  have hlo : T v ≤ r := by
    by_cases h : v = 0
    · simp [h, T]
    · have hl : ¬r ≤ T (v-1+1) := Nat.find_min hex (show v-1 < v by omega)
      rw [show v-1+1 = v by omega] at hl
      omega
  have hu : v ≤ u := by
    have h : r ≤ T (u+1) := by rw [Tstep]; omega
    exact Nat.find_min' hex h
  rw [Tstep] at hv'
  exact ⟨v, r - T v, hv, hu, by omega, by omega⟩

theorem build {u : ℕ} (hlo : T u ≤ w) (hhi : w < T (u+1))
    (hf : Fits e u w) (hn : 2*e ≤ n) : Ok n e w := by
  obtain ⟨hue, hw⟩ := hf
  rw [Tstep] at hhi
  obtain ⟨v, b, hv, hvu, hb, hr⟩ :=
    decompose (show w - T u < u by omega) (show w-T u ≤ T (e-u+1) by omega)
  have hw' : w = T u + T v + b := by omega
  by_cases hv0 : v = 0
  · have hb0 : b = 0 := by omega
    rw [hv0, hb0, show T 0 = 0 by rfl, add_zero, add_zero] at hw'
    have h := pad (add_matching (one_star u) (e-u)) (m := n) (by omega)
    rwa [Nat.add_sub_of_le hue, ← hw'] at h
  · have h := pad (add_matching (two_stars hb hvu) (e-(u+v))) (m := n) (by omega)
    rwa [Nat.add_sub_of_le (show u+v ≤ e by omega), ← hw'] at h

#print axioms build


section Formula

/-- Index of the triangular interval containing w. -/
def index (w : ℕ) : ℕ := (Nat.sqrt (8*w+1)+1)/2

theorem index_bounds (w : ℕ) : T (index w) ≤ w ∧ w < T (index w+1) := by
  let q := Nat.sqrt (8*w+1)
  let u := index w
  have h1 : 2*u ≤ q+1 := by dsimp [u, q, index]; omega
  have h2 : q ≤ 2*u := by dsimp [u, q, index]; omega
  have hq : q*q ≤ 8*w+1 := Nat.sqrt_le _
  have hq' : 8*w+1 < (q+1)*(q+1) := Nat.lt_succ_sqrt _
  have hh : 0 < q := Nat.sqrt_pos.mpr (by omega)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h1
  have h3 : (2*u)*(2*u) + 2*q + 1 ≤ (q+1)*(q+1) + 4*u := by
    have he : (2*u+j)*(2*u+j) = (q+1)*(q+1) := by rw [← hj]
    have hu : 1 ≤ u := by omega
    linarith [Nat.mul_le_mul_right j hu, Nat.zero_le (j*j)]
  change T u ≤ w ∧ w < T (u+1)
  constructor
  · linarith [twice_pairs u]
  · linarith [Nat.mul_le_mul (Nat.add_le_add_right h2 1) (Nat.add_le_add_right h2 1),
      twice_pairs (u+1)]

/-- The smallest edge budget compatible with the deficit D. -/
def budget (n D : ℕ) : ℕ := (D-1)/(n-2)+1

def excess (n D : ℕ) : ℕ := budget n D * (n-2) - D

theorem budget_spec {D : ℕ} (hn : 3 ≤ n) (hD : 0 < D) :
    0 < budget n D ∧ D + excess n D = budget n D * (n-2) ∧ excess n D < n-2 := by
  have h := Nat.mod_add_div (D-1) (n-2)
  have hr := Nat.mod_lt (D-1) (show 0 < n-2 by omega)
  refine ⟨Nat.succ_pos _, ?_⟩
  unfold excess budget
  rw [add_mul, one_mul, mul_comm ((D-1)/(n-2))]
  omega

theorem budget_size {D : ℕ} (hn : 3 ≤ n) (hD : 0 < D) (h : D ≤ T (n-1)) :
    2 * budget n D ≤ n := by
  obtain ⟨_, he, hw⟩ := budget_spec hn hD
  have ht : 2 * T (n-1) = (n-1)*(n-2) := by
    have hh : n-2+1 = n-1 := by omega
    have := congrArg ((n-1) * ·) hh
    linarith [twice_pairs (n-1)]
  by_contra! hf
  have h1 : n-1+2 ≤ 2 * budget n D := by omega
  linarith [Nat.mul_le_mul_right (n-2) h1]

theorem test_near {D : ℕ} (hn : 3 ≤ n) (hD : 0 < D) (h : D ≤ T (n-1))
    (hk : k+D = n.choose 3) :
    Realizes n k ↔ Fits (budget n D) (index (excess n D)) (excess n D) := by
  obtain ⟨he, hz, hw⟩ := budget_spec hn hD
  obtain ⟨hlo, hhi⟩ := index_bounds (excess n D)
  constructor
  · intro ha
    obtain ⟨G, hG⟩ := realizes_iff.mp ha
    have ht := tri G (range n)
    rw [card_range, hG] at ht
    have hZ : Z G (range n) = D := by omega
    apply necessity (G := G) (s := range n) he _ _ hlo hhi
    · rw [card_range, hZ]
      exact hz
    · simpa
  · intro hf
    have hp := build hlo hhi hf (budget_size hn hD h)
    have hprod : budget n D * n = budget n D * (n-2) + 2*budget n D := by
      rw [mul_comm 2, ← mul_add, show n-2+2 = n by omega]
    exact hp.realizes (by omega)

private theorem same_cliques (H : SimpleGraph (Fin n)) {i j : DecidableRel H.Adj} :
    @SimpleGraph.cliqueFinset _ H _ _ i 3 = @SimpleGraph.cliqueFinset _ H _ _ j 3 := by
  rw [Subsingleton.elim i j]

/-- Pad a finite graph by isolated vertices. -/
theorem lift_order {m : ℕ} (h : Realizes m k) (hle : m ≤ n) : Realizes n k := by
  obtain ⟨G, hG⟩ := h
  have hc := G.cliqueFinset_map (Fin.castLEEmb hle) (show 3 ≠ 1 by omega)
  refine ⟨G.map (Fin.castLEEmb hle), ?_⟩
  refine Eq.trans ?_ ((congrArg Finset.card hc).trans ((card_map _).trans hG))
  exact congrArg Finset.card (same_cliques _)

theorem below (hn : 1 ≤ n) (hk : k ≤ (n-1).choose 3) : Realizes n k := by
  have ha := (window k).2
  have hb := base_le hk
  exact lift_order (attained k) (by omega)


end Formula


/-- An exact description of the support of the n-th row. -/
theorem support (n k : ℕ) :
    Realizes n k ↔ k ≤ n.choose 3 ∧
      (k = n.choose 3 ∨ k ≤ (n-1).choose 3 ∨
        Fits (budget n (n.choose 3 - k)) (index (excess n (n.choose 3 - k)))
          (excess n (n.choose 3 - k))) := by
  by_cases hs : k ≤ n.choose 3
  · rcases hs.eq_or_lt with he | hl
    · exact ⟨fun _ => ⟨hs, .inl he⟩, fun _ => he.symm ▸ complete n⟩
    have hn : 3 ≤ n := by
      by_contra! h
      rw [Nat.choose_eq_zero_of_lt h] at hl
      omega
    by_cases h : k ≤ (n-1).choose 3
    · exact ⟨fun _ => ⟨hs, .inr (.inl h)⟩, fun _ => below (by omega) h⟩
    have hq : n.choose 3 = (n-1).choose 3 + T (n-1) := by
      rw [← T3step, show n-1+1 = n by omega]
    have hd : 0 < n.choose 3 - k := by omega
    simpa only [hs, true_and, hl.ne, h, false_or] using
      (test_near (k := k) hn hd (by omega) (by omega))
  · exact ⟨fun h => False.elim (hs h.bound), fun h => False.elim (hs h.1)⟩

/-- Use short integer products in the executable criterion. -/
def pairs (m : ℕ) := m * (m-1) / 2

def triples (m : ℕ) := m * pairs (m-1) / 3

theorem pairs_eq (m : ℕ) : pairs m = T m := (Nat.choose_two_right m).symm

theorem triples_eq (m : ℕ) : triples m = m.choose 3 := by
  cases m with
  | zero => rfl
  | succ m =>
    unfold triples
    rw [Nat.add_sub_cancel, pairs_eq]
    change (m+1) * m.choose 2 / (2+1) = (m+1).choose (2+1)
    rw [Nat.add_one_mul_choose_eq, Nat.mul_div_cancel _ (by omega)]

/-- No graphs or degrees are searched. Only integer arithmetic and one
integer square root occur in the test. -/
def feasible (n k : ℕ) : Bool :=
  let D := triples n - k
  let e := budget n D
  let w := excess n D
  let u := index w
  decide (k ≤ triples n ∧ (k = triples n ∨ k ≤ triples (n-1) ∨
    (u ≤ e ∧ w ≤ pairs u + pairs (e-u+1))))

/-- Ben Golub's triangle spectrum question, including small orders and zero. -/
theorem spectrum (n k : ℕ) : feasible n k = true ↔ Realizes n k := by
  simp only [feasible, decide_eq_true_eq, triples_eq, pairs_eq, support, Fits]

/-- Exact inverse count in A400369 once the triple lower bound is known. -/
theorem inverse (k : ℕ) :
    a k = if feasible (base k) k then base k else base k + 1 := by
  obtain ⟨hl, hu⟩ := window k
  split
  · next h => exact Nat.le_antisymm (minimal ((spectrum _ _).mp h)) hl
  · next h =>
      have hn : a k ≠ base k := by
        intro he
        apply h
        apply (spectrum _ _).mpr
        rw [← he]
        exact attained k
      omega

#print axioms test_near
#print axioms support
#print axioms spectrum
#print axioms inverse

end
end TriangleSpectrum
end
