/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A one-vertex window for the inverse triangle count (OEIS A400369).
  Deleting a forest from a clique lets a single quotient and remainder
  select the desired number of triangles.
-/
module
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TriangleWindow
noncomputable section
open Finset
open scoped Classical

/-- Cliques in the induced graph on a finite vertex set. -/
def cl (G : SimpleGraph ℕ) (s : Finset ℕ) (r : ℕ) : Finset (Finset ℕ) :=
  (s.powersetCard r).filter fun t => G.IsClique (t : Set ℕ)

variable {G : SimpleGraph ℕ} {s t : Finset ℕ} {x n e w d r : ℕ}

theorem mem_cl : t ∈ cl G s r ↔ t ⊆ s ∧ G.IsNClique r t := by
  simp only [cl, mem_filter, mem_powersetCard, SimpleGraph.isNClique_iff]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

theorem cl_bound (G : SimpleGraph ℕ) (s : Finset ℕ) (r : ℕ) :
    #(cl G s r) ≤ (#s).choose r :=
  (card_le_card (filter_subset _ _)).trans_eq (card_powersetCard _ _)

theorem cl_one (G : SimpleGraph ℕ) (s : Finset ℕ) : #(cl G s 1) = #s := by
  have h : cl G s 1 = s.powersetCard 1 := by
    ext t
    rw [mem_cl, mem_powersetCard, SimpleGraph.isNClique_one, card_eq_one]
  rw [h, card_powersetCard, Nat.choose_one_right]

def nbr (G : SimpleGraph ℕ) (s : Finset ℕ) (x : ℕ) : Finset ℕ :=
  s.filter (G.Adj x)

@[simp] theorem mem_nbr : n ∈ nbr G s x ↔ n ∈ s ∧ G.Adj x n := mem_filter

/-- A clique using the added vertex is determined by its remaining vertices. -/
theorem split_cl (G : SimpleGraph ℕ) (hx : x ∉ s) (r : ℕ) :
    #(cl G (insert x s) (r + 1)) = #(cl G s (r + 1)) + #(cl G (nbr G s x) r) := by
  let C := cl G (insert x s) (r + 1)
  have away : C.filter (fun t => x ∉ t) = cl G s (r + 1) := by
    ext t
    simp only [C, mem_filter, mem_cl]
    refine ⟨fun ⟨⟨h, c⟩, a⟩ => ⟨fun z hz => ?_, c⟩,
      fun ⟨h, c⟩ => ⟨⟨h.trans (subset_insert _ _), c⟩, fun a => hx (h a)⟩⟩
    exact (mem_insert.mp (h hz)).resolve_left fun he => a (he ▸ hz)
  have through : #(C.filter (fun t => x ∈ t)) = #(cl G (nbr G s x) r) := by
    refine card_bij' (fun t _ => t.erase x) (fun u _ => insert x u) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨⟨h, c⟩, a⟩ := (show (t ⊆ insert x s ∧ G.IsNClique (r+1) t) ∧ x ∈ t by
        simpa only [C, mem_filter, mem_cl] using ht)
      refine mem_cl.mpr ⟨?_, c.erase_of_mem a⟩
      intro z hz
      obtain ⟨hne, hz⟩ := mem_erase.mp hz
      exact mem_nbr.mpr ⟨(mem_insert.mp (h hz)).resolve_left hne, c.isClique a hz hne.symm⟩
    · intro u hu
      obtain ⟨h, c⟩ := mem_cl.mp hu
      exact mem_filter.mpr ⟨mem_cl.mpr ⟨insert_subset_insert x (h.trans (filter_subset _ _)),
        c.insert (fun _ hy => (mem_nbr.mp (h hy)).2)⟩, mem_insert_self ..⟩
    · exact fun _ ht => insert_erase (mem_filter.mp ht).2
    · exact fun _ hu => erase_insert (fun h => hx (mem_nbr.mp ((mem_cl.mp hu).1 h)).1)
  rw [← away, ← through, add_comm (#_) (#_)]
  exact (card_filter_add_card_filter_not (s := C) (fun t => x ∈ t)).symm



/-- Add vertex n, adjacent to every old vertex except possibly x.
Taking x = n makes the new vertex universal. -/
def extend (G : SimpleGraph ℕ) (n x : ℕ) : SimpleGraph ℕ where
  Adj i j := (i ≠ n ∧ j ≠ n ∧ G.Adj i j) ∨
    (i = n ∧ j ≠ n ∧ j ≠ x) ∨ (j = n ∧ i ≠ n ∧ i ≠ x)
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

theorem old_adj {i j : ℕ} (hi : i ≠ n) (hj : j ≠ n) :
    (extend G n x).Adj i j ↔ G.Adj i j := by simp [extend, hi, hj]

theorem old_cl (G : SimpleGraph ℕ) (x r : ℕ) (hs : s ⊆ range n) :
    cl (extend G n x) s r = cl G s r := by
  ext t
  rw [mem_cl, mem_cl]
  have lt (h : t ⊆ s) {i : ℕ} (hi : i ∈ (t : Set ℕ)) :=
    (mem_range.mp (hs (h hi))).ne
  exact ⟨fun ⟨h, c⟩ => ⟨h, fun _ a _ b u => (old_adj (lt h a) (lt h b)).mp
    (c.isClique a b u), c.card_eq⟩, fun ⟨h, c⟩ =>
    ⟨h, fun _ a _ b u => (old_adj (lt h a) (lt h b)).mpr (c.isClique a b u), c.card_eq⟩⟩

theorem new_nbr (G : SimpleGraph ℕ) (n x : ℕ) :
    nbr (extend G n x) (range n) n = (range n).erase x := by
  ext i
  simp [extend]
  omega

theorem old_nbr (G : SimpleGraph ℕ) (hx : x < n) :
    nbr (extend G n x) (range (n+1)) x = nbr G (range n) x := by
  ext i
  simp [extend, hx.ne]
  exact ⟨fun ⟨hi, hne, h⟩ => ⟨by omega, h⟩,
    fun ⟨hi, h⟩ => ⟨by omega, hi.ne, h⟩⟩

theorem split_new (G : SimpleGraph ℕ) (n x r : ℕ) :
    #(cl (extend G n x) (range (n+1)) (r+1)) =
      #(cl G (range n) (r+1)) + #(cl G ((range n).erase x) r) := by
  rw [range_add_one, split_cl _ notMem_range_self, new_nbr,
    old_cl _ _ _ (Subset.refl _), old_cl _ _ _ (erase_subset _ _)]

theorem split_old (G : SimpleGraph ℕ) (hx : x ∈ s) (r : ℕ) :
    #(cl G s (r+1)) = #(cl G (s.erase x) (r+1)) + #(cl G (nbr G s x) r) := by
  have h : nbr G (s.erase x) x = nbr G s x := by
    ext i
    simp only [mem_nbr, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
  simpa only [h, insert_erase hx] using split_cl G (notMem_erase x s) r



/- e counts deleted edges and w counts pairs with a common endpoint.
The equalities avoid truncated subtraction. -/
def Good (G : SimpleGraph ℕ) (n e w : ℕ) : Prop :=
  #(cl G (range n) 2) + e = n.choose 2 ∧
  #(cl G (range n) 3) + e * n = n.choose 3 + w + 2 * e

def Ok (n e w : ℕ) : Prop := ∃ G, Good G n e w

/-- x has d missing neighbors among the other vertices. -/
def Mark (n e w d : ℕ) : Prop :=
  ∃ G x, Good G n e w ∧ x < n ∧ #(nbr G (range n) x) + d + 1 = n

theorem Mark.forget (h : Mark n e w d) : Ok n e w := by
  obtain ⟨G, _, g, _⟩ := h
  exact ⟨G, g⟩

theorem fresh (h : Ok n e w) : Mark (n+1) e w 0 := by
  obtain ⟨G, hE, hT⟩ := h
  refine ⟨extend G n n, n, ⟨?_, ?_⟩, Nat.lt_succ_self n, ?_⟩
  · rw [split_new G n n 1, erase_eq_of_notMem notMem_range_self, cl_one, card_range,
      Nat.choose_succ_succ n 1, Nat.choose_one_right]
    change #(cl G (range n) 2) + n + e = n + n.choose 2
    omega
  · rw [split_new G n n 2, erase_eq_of_notMem notMem_range_self,
      Nat.choose_succ_succ n 2]
    linarith
  · have h : nbr (extend G n n) (range (n+1)) n = range n := by
      ext i
      simp [extend]
      omega
    rw [h, card_range, add_zero]

/-- Delete a single edge to the new vertex. Its old endpoint contributes
d new pairs. Keep that endpoint marked, or move the mark to the new leaf. -/
theorem attach_leaf (h : Mark n e w d) :
    Mark (n+1) (e+1) (w+d) (d+1) ∧ Mark (n+1) (e+1) (w+d) 1 := by
  obtain ⟨G, x, ⟨hE, hT⟩, hx, hxdeg⟩ := h
  have hx' := mem_range.mpr hx
  have g : Good (extend G n x) (n+1) (e+1) (w+d) := by
    constructor
    · rw [split_new G n x 1, cl_one, card_erase_of_mem hx', card_range,
        Nat.choose_succ_succ n 1, Nat.choose_one_right]
      change #(cl G (range n) 2) + (n-1) + (e+1) = n + n.choose 2
      omega
    · have hs := split_old G hx' 1
      rw [cl_one] at hs
      rw [split_new G n x 2, Nat.choose_succ_succ n 2]
      linarith
  refine ⟨⟨_, x, g, by omega, ?_⟩, ⟨_, n, g, by omega, ?_⟩⟩
  · rw [old_nbr G hx]
    omega
  · have h : nbr (extend G n x) (range (n+1)) n = (range n).erase x := by
      ext i
      simp [extend]
      omega
    rw [h, card_erase_of_mem hx', card_range]
    omega

theorem pad (h : Ok n e w) {m : ℕ} (hn : n ≤ m) : Ok m e w := by
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact (fresh ih).forget

theorem start : Mark 2 1 0 1 := by
  have h : Ok 0 0 0 := by
    refine ⟨⊥, ?_⟩
    simp [Good, cl]
  exact (attach_leaf (fresh h)).2


/-- Repetition preserves a marked leaf. -/
theorem repeat_step (a b c : ℕ)
    (step : ∀ {i j k : ℕ}, Mark i j k 1 → Mark (i+a) (j+b) (k+c) 1)
    (h : Mark n e w 1) (q : ℕ) :
    Mark (n+a*q) (e+b*q) (w+c*q) 1 := by
  induction q with
  | zero => simpa
  | succ q ih => simpa only [Nat.mul_succ, ← add_assoc] using step ih

theorem path_step (h : Mark n e w 1) : Mark (n+1) (e+1) (w+1) 1 :=
  (attach_leaf h).2

theorem separate_edge (h : Mark n e w 1) : Mark (n+2) (e+1) (w+0) 1 :=
  (attach_leaf (fresh h.forget)).2

theorem two_leaves (h : Mark n e w 1) : Mark (n+2) (e+2) (w+3) 1 :=
  (attach_leaf (attach_leaf h).1).2

theorem three_leaves (h : Mark n e w 1) : Mark (n+3) (e+3) (w+6) 1 :=
  (attach_leaf (attach_leaf (attach_leaf h).1).1).2

/-- Delete b+1 nonempty disjoint paths, then extend one of them by v edges. -/
theorem paths (b v : ℕ) : Ok (2 + 2*b + v) (1 + b + v) v := by
  have h := repeat_step 2 1 0 separate_edge start b
  simpa using (repeat_step 1 1 1 path_step h v).forget

/-- In a tree built from one edge, successive batches of three, two and one
leaves contribute six, three and one pairs of incident edges. -/
theorem tree (q u v : ℕ) :
    Ok (2+3*q+2*u+v) (1+3*q+2*u+v) (6*q+3*u+v) := by
  have h := repeat_step 3 3 6 three_leaves start q
  have h' := repeat_step 2 2 3 two_leaves h u
  simpa using (repeat_step 1 1 1 path_step h' v).forget



section Realizations

variable {m k : ℕ}

/-- Mathlib's ordinary triangles on n labelled vertices. -/
def Realizes (n k : ℕ) : Prop := ∃ H : SimpleGraph (Fin n), #(H.cliqueFinset 3) = k

/-- Restricting to the initial segment counts exactly the same cliques. -/
theorem finite_count (G : SimpleGraph ℕ) (n r : ℕ) :
    #((G.comap (Fin.valEmbedding (n := n))).cliqueFinset r) = #(cl G (range n) r) := by
  let f : Fin n ↪ ℕ := Fin.valEmbedding
  refine card_bij (fun t _ => t.map f) ?_ (fun _ _ _ _ he => map_injective f he) ?_
  · intro t ht
    have c := SimpleGraph.mem_cliqueFinset_iff.mp ht
    refine mem_cl.mpr ⟨?_, ?_, (card_map _).trans c.card_eq⟩
    · intro i hi
      obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      exact mem_range.mpr j.isLt
    · intro a ha b hb hab
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
      exact c.isClique hi hj (fun he => hab (congrArg f he))
  · intro t ht
    obtain ⟨hs, c⟩ := mem_cl.mp ht
    have hp : (t : Set ℕ) ⊆ Set.range f := fun i hi => ⟨⟨i, mem_range.mp (hs hi)⟩, rfl⟩
    obtain ⟨u, hu⟩ := subset_range_iff.mp hp
    rw [← map_eq_image f] at hu
    subst t
    refine ⟨u, SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, (card_map f).symm.trans c.card_eq⟩, rfl⟩
    intro i hi j hj hij
    exact c.isClique (mem_map.mpr ⟨i, hi, rfl⟩) (mem_map.mpr ⟨j, hj, rfl⟩)
      (fun h => hij (f.injective h))

theorem realizes_iff : Realizes n k ↔ ∃ G, #(cl G (range n) 3) = k := by
  constructor
  · rintro ⟨H, h⟩
    refine ⟨H.map Fin.valEmbedding, ?_⟩
    rw [← finite_count]
    exact (congrArg (fun J : SimpleGraph (Fin n) => #(J.cliqueFinset 3))
      (SimpleGraph.comap_map_eq Fin.valEmbedding H)).trans h
  · rintro ⟨G, h⟩
    exact ⟨_, (finite_count G n 3).trans h⟩

theorem Realizes.bound (h : Realizes n k) : k ≤ n.choose 3 := by
  obtain ⟨G, rfl⟩ := realizes_iff.mp h
  simpa using cl_bound G (range n) 3

theorem complete (n : ℕ) : Realizes n (n.choose 3) := by
  have c : cl ⊤ (range n) 3 = (range n).powersetCard 3 := by
    ext t
    rw [mem_cl, mem_powersetCard, SimpleGraph.isNClique_iff]
    simp only [SimpleGraph.IsClique.top, true_and]
  exact realizes_iff.mpr ⟨⊤, by rw [c, card_powersetCard, card_range]⟩

theorem Ok.realizes (h : Ok n e w) (he : k + e*n = n.choose 3 + w + 2*e) :
    Realizes n k := by
  obtain ⟨G, _, ht⟩ := h
  exact realizes_iff.mpr ⟨G, Nat.add_right_cancel (ht.trans he.symm)⟩

theorem twice_pairs (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    linarith

theorem two_steps (n : ℕ) : (n+2).choose 3 = n.choose 3 + n*n := by
  rw [Nat.choose_succ_succ (n+1) 2, Nat.choose_succ_succ n 2,
    Nat.choose_succ_succ n 1, Nat.choose_one_right]
  linarith [twice_pairs n]

end Realizations


variable {m k : ℕ}

/-- Turn the quotient and remainder of the triangle deficit into a forest. -/
theorem forest {a b : ℕ} (hb : b < m-2) (ha : a < m) (hlo : m ≤ 2*a)
    (h : (m+1).choose 3 = k + (m-2)*a + b + 1) : Realizes (m+1) k := by
  have hm : m-2+2 = m := by omega
  have hprod : (m-2)*a + 2*a = m*a := by rw [← add_mul, hm]
  by_cases hsmall : a+b < m
  · let v := a-b-1
    have hv : 1+b+v = a := by dsimp [v]; omega
    have p := pad (paths b v) (m := m+1) (by omega)
    rw [hv] at p
    exact p.realizes (by linarith)
  · let s := m-2-b
    let q := s/3
    let u := s%3
    have hs : 3*q+u+b+2 = m := by
      have hd : u+3*q = s := Nat.mod_add_div s 3
      dsimp [s] at hd
      omega
    have hu : u < 3 := Nat.mod_lt s (by omega)
    let v := a-3*q-2*u
    have hv : 3*q+2*u+v = a := by dsimp [v]; omega
    have p := pad (tree q u v) (m := m+1) (by omega)
    rw [show 1+3*q+2*u+v = a+1 by omega] at p
    exact p.realizes (by linarith)

/-- The full open interval between consecutive tetrahedral numbers
can be realized with just one more vertex. -/
theorem between (hm : 3 ≤ m) (hl : (m-1).choose 3 < k) (hr : k < m.choose 3) :
    Realizes (m+1) k := by
  let D := (m+1).choose 3 - k - 1
  have h : (m+1).choose 3 = m.choose 2 + m.choose 3 := Nat.choose_succ_succ m 2
  have hD : m.choose 2 ≤ D := by
    dsimp [D]
    omega
  have htop : (m+1).choose 3 = (m-1).choose 3 + (m-1)*(m-1) := by
    simpa only [show m-1+2 = m+1 by omega] using two_steps (m-1)
  let a := D / (m-2)
  let b := D % (m-2)
  have hb : b < m-2 := Nat.mod_lt D (by omega)
  have hd : b + (m-2)*a = D := Nat.mod_add_div D (m-2)
  have hprod : (m-2)*m+1 = (m-1)*(m-1) := by
    have h1 : m-1+1 = m := by omega
    have h2 : m-2+2 = m := by omega
    nlinarith
  have ha : a < m := by
    by_contra! h
    have := Nat.mul_le_mul_left (m-2) h
    dsimp [D] at hd
    omega
  have hlo : m ≤ 2*a := by
    by_contra! h
    have hu := Nat.mul_le_mul_left (m-2) (show 2*a ≤ m-1 by omega)
    have h1 : m-1+1 = m := by omega
    have h2 : m-2+2 = m := by omega
    nlinarith [twice_pairs m]
  apply forest hb ha hlo
  dsimp [D] at hd
  omega


theorem capacity (k : ℕ) : ∃ m : ℕ, k ≤ m.choose 3 := by
  refine ⟨k+2, ?_⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [show k.succ + 2 = (k+2)+1 by omega, Nat.choose_succ_succ (k+2) 2]
    have hp : 0 < (k+2).choose 2 := Nat.choose_pos (by omega)
    exact Nat.add_le_add ih hp |>.trans_eq (Nat.add_comm _ _)

/-- Least order allowed by the number of triples alone. -/
def base (k : ℕ) : ℕ := Nat.find (capacity k)

theorem base_le (h : k ≤ m.choose 3) : base k ≤ m :=
  Nat.find_min' (capacity k) h

theorem base_bound (k : ℕ) : k ≤ (base k).choose 3 := Nat.find_spec (capacity k)

theorem base_pos (hk : 0 < k) : 3 ≤ base k := by
  by_contra! h
  have h' := base_bound k
  rw [Nat.choose_eq_zero_of_lt h] at h'
  omega

theorem exists_close (k : ℕ) : ∃ n, Realizes n k ∧ n ≤ base k + 1 := by
  rcases (base_bound k).eq_or_lt with he | ht
  · exact ⟨base k, (congrArg (Realizes (base k)) he).mpr (complete _), by omega⟩
  · have hk : 0 < k := by
      by_contra! h
      have h0 := base_le (m := 0) (by omega : k ≤ Nat.choose 0 3)
      rw [Nat.choose_eq_zero_of_lt (by omega : base k < 3)] at ht
      omega
    have hm := base_pos hk
    have hl : (base k - 1).choose 3 < k := by
      by_contra! h
      have := base_le h
      omega
    exact ⟨_, between hm hl ht, le_rfl⟩

theorem exists_realization (k : ℕ) : ∃ n, Realizes n k := by
  obtain ⟨n, h, _⟩ := exists_close k
  exact ⟨n, h⟩

/-- Minimum order of a finite simple graph with exactly k triangles. -/
def a (k : ℕ) : ℕ := Nat.find (exists_realization k)

theorem attained (k : ℕ) : Realizes (a k) k := Nat.find_spec (exists_realization k)

theorem minimal (h : Realizes n k) : a k ≤ n := Nat.find_min' (exists_realization k) h

theorem window (k : ℕ) : base k ≤ a k ∧ a k ≤ base k + 1 := by
  obtain ⟨n, h, hn⟩ := exists_close k
  exact ⟨base_le (attained k).bound, (minimal h).trans hn⟩

/-- The conjectured one-sided bound, including the zero extension. -/
theorem A400369 (h : k < n) : a k ≤ a n + 1 :=
  (window k).2.trans (Nat.add_le_add_right (base_le (h.le.trans (attained n).bound)) 1)


/-- A missing edge rules out all m−2 triples containing that edge. -/
theorem gap (hm : 2 ≤ m) (h : Realizes m k) (hlt : k < m.choose 3) :
    k + (m-2) ≤ m.choose 3 := by
  obtain ⟨G, rfl⟩ := realizes_iff.mp h
  have hn : ¬ G.IsClique (range m : Finset ℕ) := by
    intro hall
    have he : cl G (range m) 3 = (range m).powersetCard 3 := by
      ext t
      rw [mem_cl, mem_powersetCard]
      exact ⟨fun h => ⟨h.1, h.2.card_eq⟩,
        fun h => ⟨h.1, hall.subset (coe_subset.mpr h.1), h.2⟩⟩
    rw [he, card_powersetCard, card_range] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨x, y, hxy, hmiss⟩ := G.not_isClique_iff.mp hn
  have hx : x.val ∈ range m := x.property
  have hy : y.val ∈ (range m).erase x.val :=
    mem_erase.mpr ⟨fun h => hxy (Subtype.ext h.symm), y.property⟩
  have sub : nbr G (range m) x.val ⊆ ((range m).erase x.val).erase y.val := by
    intro z hz
    obtain ⟨hz, hadj⟩ := mem_nbr.mp hz
    exact mem_erase.mpr ⟨fun he => hmiss (he ▸ hadj), mem_erase.mpr ⟨hadj.ne.symm, hz⟩⟩
  have hN := card_le_card sub
  rw [card_erase_of_mem hy, card_erase_of_mem hx, card_range] at hN
  have hE := (cl_bound G _ 2).trans (Nat.choose_le_choose 2 hN)
  have hT := cl_bound G ((range m).erase x.val) 3
  rw [card_erase_of_mem hx, card_range] at hT
  have h1 : m.choose 3 = (m-1).choose 2 + (m-1).choose 3 := by
    simpa only [Nat.succ_eq_add_one, show m-1+1 = m by omega] using Nat.choose_succ_succ (m-1) 2
  have h2 : (m-1).choose 2 = (m-2) + (m-2).choose 2 := by
    simpa only [Nat.succ_eq_add_one, show m-2+1 = m-1 by omega, Nat.choose_one_right]
      using Nat.choose_succ_succ (m-2) 1
  rw [split_old G hx 2]
  exact (Nat.add_le_add_right (Nat.add_le_add hT hE) (m-2)).trans_eq (by
    change (m-1).choose 3 + (m-2).choose 2 + (m-2) = m.choose 3
    omega)

/-- The drop by one occurs at every tetrahedral number from four on. -/
theorem sharp (hm : 4 ≤ m) : a (m.choose 3 - 1) = m+1 ∧ a (m.choose 3) = m := by
  have h1 : m.choose 3 = (m-1).choose 2 + (m-1).choose 3 := by
    simpa only [Nat.succ_eq_add_one, show m-1+1 = m by omega] using Nat.choose_succ_succ (m-1) 2
  have h2 : 3 ≤ (m-1).choose 2 := Nat.choose_le_choose 2 (show 3 ≤ m-1 by omega)
  have hl : m.choose 3 - 1 < m.choose 3 := by omega
  have ha := minimal (complete m)
  have hb := A400369 hl
  have hc : m ≤ a (m.choose 3 - 1) := by
    by_contra! h
    have := (attained _).bound.trans (Nat.choose_le_choose 3
      (show a (m.choose 3 - 1) ≤ m-1 by omega))
    omega
  have hd : a (m.choose 3 - 1) ≠ m := by
    intro he
    have h := attained (m.choose 3 - 1)
    rw [he] at h
    have := gap (by omega) h hl
    omega
  omega

#print axioms attained
#print axioms minimal
#print axioms window
#print axioms A400369
#print axioms gap
#print axioms sharp

end
end TriangleWindow
end
