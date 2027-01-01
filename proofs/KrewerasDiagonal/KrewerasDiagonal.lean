/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A398472. Diagonals of the triangular array of Kreweras prefixes.
  The last-letter decomposition gives rationality and the exact pole.
-/
module
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
namespace KrewerasDiagonal
noncomputable section

inductive Letter where
  | A | B | C
deriving DecidableEq, Fintype

open Letter
abbrev Word := List Letter

def Lead (w : Word) : Prop := w.count B ≤ w.count A ∧ w.count C ≤ w.count A

def Valid (w : Word) : Prop := ∀ v : Word, v <+: w → Lead v

def down (w : Word) := w.count B + w.count C

def words (k d : ℕ) : Set Word := {w | Valid w ∧ w.count A = k ∧ down w = d}

def D (k d : ℕ) := (words k d).ncard

variable {w : Word} {k d t : ℕ}

theorem length_eq (w : Word) : w.length = w.count A + down w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold down at *
    cases a <;> simp <;> omega

theorem mem : w ∈ words k d ↔ Valid w ∧ w.count A = k ∧ down w = d := Iff.rfl

theorem Valid.lead (h : Valid w) : Lead w := h w (List.prefix_refl _)



theorem valid_snoc (a : Letter) : Valid (w ++ [a]) ↔ Valid w ∧ Lead (w ++ [a]) := by
  refine ⟨fun h => ⟨fun v hv => h v (hv.trans (List.prefix_append _ _)), h.lead⟩, ?_⟩
  rintro ⟨hw, h⟩ v hv
  rcases List.prefix_or_prefix_of_prefix hv (List.prefix_append w [a]) with p | p
  · exact hw v p
  · by_cases he : v.length = w.length
    · have hvw := p.eq_of_length he.symm
      exact hvw ▸ hw.lead
    · have ha := p.length_le
      have hb := hv.length_le
      rw [List.length_append, List.length_singleton] at hb
      have eq := hv.eq_of_length (by rw [List.length_append, List.length_singleton]; omega)
      rw [eq]
      exact h

theorem snocA (w : Word) : w ++ [A] ∈ words (k+1) d ↔ w ∈ words k d := by
  rw [mem, valid_snoc, mem]
  simp [down, Lead]
  intro _ _ hw
  exact ⟨hw.lead.1.trans (Nat.le_succ _), hw.lead.2.trans (Nat.le_succ _)⟩

theorem snocB (w : Word) :
    w ++ [B] ∈ words k (d+1) ↔ w ∈ words k d ∧ w.count B < k := by
  simp [mem, valid_snoc, down, Lead]
  constructor
  · rintro ⟨⟨hw, h1, h2⟩, h3, h4⟩
    refine ⟨⟨hw, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨hw, h3, h4⟩, h1⟩
    exact ⟨⟨hw, by omega, hw.lead.2⟩, by omega, by omega⟩

theorem snocC (w : Word) :
    w ++ [C] ∈ words k (d+1) ↔ w ∈ words k d ∧ w.count C < k := by
  simp [mem, valid_snoc, down, Lead]
  constructor
  · rintro ⟨⟨hw, h1, h2⟩, h3, h4⟩
    refine ⟨⟨hw, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨hw, h3, h4⟩, h1⟩
    exact ⟨⟨hw, hw.lead.1, by omega⟩, by omega, by omega⟩

theorem finite_length (n : ℕ) : {w : Word | w.length = n}.Finite := by
  induction n with
  | zero =>
    have h : {w : Word | w.length = 0} = {[]} := by ext; simp
    rw [h]
    exact Set.finite_singleton _
  | succ n ih =>
    apply ((Set.finite_univ (α := Letter)).prod ih |>.image (fun p => p.1 :: p.2)).subset
    rintro (_ | ⟨a,w⟩) h
    · simp at h
    exact ⟨(a,w), ⟨Set.mem_univ _, by simpa using h⟩, rfl⟩

theorem finite_words (k d : ℕ) : (words k d).Finite := by
  apply (finite_length (k+d)).subset
  intro w hw
  show w.length = k+d
  rw [length_eq, hw.2.1, hw.2.2]


theorem lead_bound (hw : w ∈ words k d) : w.count B ≤ k ∧ w.count C ≤ k := by
  simpa only [hw.2.1] using (show w.count B ≤ w.count A ∧ w.count C ≤ w.count A
    from (mem.mp hw).1.lead)

theorem zero_of_short (h : 2*k < d) : D k d = 0 := by
  apply (Set.ncard_eq_zero (finite_words _ _)).mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hb, hc⟩ := lead_bound hw
  have hd : w.count B + w.count C = d := hw.2.2
  omega

def ending (a : Letter) (S : Set Word) := (fun w => w ++ [a]) '' S

theorem ending_disjoint {a b : Letter} (h : a ≠ b) (S R : Set Word) :
    Disjoint (ending a S) (ending b R) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨v, _, rfl⟩ ⟨u, _, he⟩
  have hs : u.length = v.length := by simpa using congrArg List.length he
  exact h (by simpa using (List.append_inj_right he hs).symm)

theorem ending_size (a : Letter) (S : Set Word) : (ending a S).ncard = S.ncard :=
  Set.ncard_image_of_injective _ (fun _ _ => List.append_cancel_right)

def room (a : Letter) (k d : ℕ) := {w ∈ words k d | w.count a < k}

theorem finite_room (a : Letter) (k d : ℕ) : (room a k d).Finite :=
  (finite_words k d).subset fun _ h => h.1

/-- The three choices for the last letter, with the exact boundary tests. -/
theorem split_words (k d : ℕ) :
    words (k+1) (d+1) = ending A (words k (d+1)) ∪
      (ending B (room B (k+1) d) ∪ ending C (room C (k+1) d)) := by
  ext w
  constructor
  · induction w using List.reverseRecOn with
    | nil => simp [mem]
    | append_singleton w a _ =>
      intro h
      cases a with
      | A => exact .inl ⟨w, (snocA _).mp h, rfl⟩
      | B => exact .inr (.inl ⟨w, (snocB _).mp h, rfl⟩)
      | C => exact .inr (.inr ⟨w, (snocC _).mp h, rfl⟩)
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact (snocA u).mpr hu
    · exact (snocB u).mpr hu
    · exact (snocC u).mpr hu

theorem split_count (k d : ℕ) :
    D (k+1) (d+1) = D k (d+1) +
      ((room B (k+1) d).ncard + (room C (k+1) d).ncard) := by
  have fa : (ending A (words k (d+1))).Finite := (finite_words _ _).image _
  have fb : (ending B (room B (k+1) d)).Finite := (finite_room _ _ _).image _
  have fc : (ending C (room C (k+1) d)).Finite := (finite_room _ _ _).image _
  have hab := ending_disjoint (show A ≠ B by simp) (words k (d+1)) (room B (k+1) d)
  have hac := ending_disjoint (show A ≠ C by simp) (words k (d+1)) (room C (k+1) d)
  have hbc := ending_disjoint (show B ≠ C by simp) (room B (k+1) d) (room C (k+1) d)
  unfold D
  rw [split_words, Set.ncard_union_eq (Disjoint.union_right hab hac) fa (fb.union fc),
    Set.ncard_union_eq hbc fb fc, ending_size, ending_size, ending_size]

theorem stable (h : d ≤ k) : D (k+1) (d+1) = D k (d+1) + 2*D (k+1) d := by
  have b : room B (k+1) d = words (k+1) d := by
    refine Set.Subset.antisymm (fun _ hw => hw.1) (fun w hw => ⟨hw, ?_⟩)
    have : w.count B + w.count C = d := hw.2.2
    omega
  have c : room C (k+1) d = words (k+1) d := by
    refine Set.Subset.antisymm (fun _ hw => hw.1) (fun w hw => ⟨hw, ?_⟩)
    have : w.count B + w.count C = d := hw.2.2
    omega
  rw [split_count, b, c, two_mul]
  rfl



/-- At distance one from a balanced endpoint, exactly one down-step is legal. -/
theorem one_left (r : ℕ) : D (r+1) (2*(r+1)) = D (r+1) (2*r+1) := by
  have hunion : room B (r+1) (2*r+1) ∪ room C (r+1) (2*r+1) = words (r+1) (2*r+1) := by
    ext w
    refine ⟨fun h => h.elim (fun h => h.1) (fun h => h.1), fun hw => ?_⟩
    have hs : w.count B + w.count C = 2*r+1 := hw.2.2
    rcases lt_or_ge (w.count B) (r+1) with h | h
    · exact .inl ⟨hw, h⟩
    · exact .inr ⟨hw, by omega⟩
  have hdis : Disjoint (room B (r+1) (2*r+1)) (room C (r+1) (2*r+1)) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨hw,hb⟩ ⟨_,hc⟩
    have hs : w.count B + w.count C = 2*r+1 := hw.2.2
    omega
  rw [show 2*(r+1) = 2*r+1+1 by omega, split_count, zero_of_short (by omega),
    zero_add, ← Set.ncard_union_eq hdis (finite_room _ _ _) (finite_room _ _ _), hunion]
  rfl

/-- Kreweras words, the balanced-walk interpretation of A006335. -/
def excursions (r : ℕ) : Set Word :=
  {w | Valid w ∧ w.count A = r ∧ w.count B = r ∧ w.count C = r}

def K (r : ℕ) := (excursions r).ncard

theorem balanced (r : ℕ) : words r (2*r) = excursions r := by
  ext w
  constructor
  · intro hw
    obtain ⟨hb,hc⟩ := lead_bound hw
    have hs : w.count B + w.count C = 2*r := hw.2.2
    exact ⟨hw.1, hw.2.1, by omega, by omega⟩
  · rintro ⟨hw,ha,hb,hc⟩
    exact ⟨hw, ha, by unfold down; omega⟩

theorem excursion_exists (r : ℕ) : (excursions r).Nonempty := by
  induction r with
  | zero =>
    refine ⟨[], ?_, rfl, rfl, rfl⟩
    intro v hv
    have he : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hv.length_le)
    simp [he, Lead]
  | succ r ih =>
    obtain ⟨w,hw,ha,hb,hc⟩ := ih
    have hv : w ∈ words r (2*r) := by rw [balanced]; exact ⟨hw,ha,hb,hc⟩
    have h1 := (snocA w).mpr hv
    have h2 := (snocB _).mpr ⟨h1, by simp [hb]⟩
    have h3 := (snocC _).mpr ⟨h2, by simp [hc]⟩
    rw [show 2*r+1+1 = 2*(r+1) by omega, balanced] at h3
    exact ⟨_, h3⟩

theorem K_pos (r : ℕ) : 0 < K r := by
  have h := finite_words r (2*r)
  rw [balanced] at h
  exact (Set.ncard_pos h).mpr (excursion_exists r)

def start (d : ℕ) := (d+1)/2

theorem first (d : ℕ) : D (start d) d = K (start d) := by
  have h (n : ℕ) : D n (2*n) = K n := by rw [D, balanced]; rfl
  by_cases he : d = 2*start d
  · exact (congrArg (D (start d)) he).trans (h _)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 1 ≤ start d by unfold start at *; omega)
  have hd : d = 2*r+1 := by unfold start at *; omega
  rw [hr, add_comm 1, hd, ← one_left, h]

theorem first_nonzero (d : ℕ) : 0 < D (start d) d ∧ ∀ k < start d, D k d = 0 := by
  rw [first]
  exact ⟨K_pos _, fun _ hk => zero_of_short (by unfold start at hk; omega)⟩



theorem only_A (k : ℕ) : D k 0 = 1 := by
  have he : words k 0 = {List.replicate k A} := by
    ext w
    rw [Set.mem_singleton_iff]
    constructor
    · intro hw
      have hl := length_eq w
      rw [hw.2.1, hw.2.2, add_zero] at hl
      exact List.eq_replicate_iff.mpr ⟨hl, fun a ha => (List.count_eq_length.mp
        (show w.count A = w.length by rw [hl, hw.2.1]) a ha).symm⟩
    · rintro rfl
      refine ⟨?_, by simp, by simp [down, List.count_replicate]⟩
      intro v hv
      rw [(List.prefix_replicate_iff.mp hv).2]
      simp [Lead, List.count_replicate]
  rw [D, he, Set.ncard_singleton]

private theorem x_shift (s : PowerSeries ℤ) (k : ℕ) :
    PowerSeries.coeff (k+1) (PowerSeries.X*s) = PowerSeries.coeff k s := by
  simp

open PowerSeries

/-- A diagonal before removing the initial zeros. -/
def F (d : ℕ) : PowerSeries ℤ := mk fun k => (D k d : ℤ)

/-- The first nonzero term has exponent zero in the shifted series. -/
def series (d : ℕ) : PowerSeries ℤ := mk fun n => (D (n+start d) d : ℤ)

def barrier (d : ℕ) := 2 * F d - (1-X) * F (d+1)

theorem barrier_zero (h : d < k) : coeff k (barrier d) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have he : (D (k+1) (d+1) : ℤ) = D k (d+1) + 2 * (D (k+1) d : ℤ) := by
    exact_mod_cast stable (show d ≤ k by omega)
  rw [barrier, two_mul, sub_mul, one_mul, map_sub, map_add, map_sub, x_shift]
  simp only [F, coeff_mk]
  linarith

theorem finite_series {f : PowerSeries ℤ} (m : ℕ) (h : ∀ n, m ≤ n → coeff n f = 0) :
    ((trunc m f : Polynomial ℤ) : PowerSeries ℤ) = f := by
  ext n
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  · exact (h _ (by omega)).symm

theorem barrier_poly (d : ℕ) :
    ∃ p : Polynomial ℤ, (p : PowerSeries ℤ) = barrier d :=
  ⟨_, finite_series (d+1) (fun _ h => barrier_zero h)⟩

theorem F_zero : (1-X) * F 0 = (1 : PowerSeries ℤ) := by
  rw [sub_mul, one_mul]
  ext n
  cases n with
  | zero => simp [F, only_A]
  | succ n => rw [map_sub, x_shift]; simp [F, only_A, coeff_one]

theorem numerator (d : ℕ) :
    ∃ p : Polynomial ℤ, (p : PowerSeries ℤ) = (1-X)^(d+1) * F d ∧ p.eval 1 = 2^d := by
  induction d with
  | zero => exact ⟨1, by simpa using F_zero.symm, by simp⟩
  | succ d ih =>
    obtain ⟨p, hp, he⟩ := ih
    obtain ⟨q, hq⟩ := barrier_poly d
    refine ⟨p+p - (1-Polynomial.X)^(d+1)*q, ?_, ?_⟩
    · rw [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, hp, hq, barrier]
      ring
    · simp [he, pow_succ, mul_two]

theorem shift (d : ℕ) : X^(start d) * series d = F d := by
  ext n
  rw [coeff_X_pow_mul']
  by_cases h : start d ≤ n
  · simp [h, series, F, Nat.sub_add_cancel h]
  · simp [h, F, (first_nonzero d).2 n (by omega)]


/-- If multiplying a series by a power of X produces a polynomial,
remove that power without changing the evaluation at 1. -/
theorem remove_shift {s : PowerSeries ℤ} {p : Polynomial ℤ} {r : ℕ}
    (h : (p : PowerSeries ℤ) = X^r * s) :
    ∃ q : Polynomial ℤ, (q : PowerSeries ℤ) = s ∧ q.eval 1 = p.eval 1 := by
  let q := trunc (p.natDegree+1) s
  have hq : (q : PowerSeries ℤ) = s := by
    apply finite_series
    intro n hn
    rw [← coeff_X_pow_mul s r n, ← h, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hp : p = Polynomial.X^r * q := by
    apply Polynomial.coe_injective ℤ
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, hq, h]
  exact ⟨q, hq, by rw [hp]; simp⟩

theorem rational (d : ℕ) :
    ∃ q : Polynomial ℤ, (q : PowerSeries ℤ) = (1-X)^(d+1) * series d ∧ q.eval 1 = 2^d := by
  obtain ⟨p, hp, he⟩ := numerator d
  have hh : (p : PowerSeries ℤ) = X^(start d) * ((1-X)^(d+1) * series d) := by
    rw [hp, ← shift]
    ring
  obtain ⟨q, hq, h⟩ := remove_shift hh
  exact ⟨q, hq, h.trans he⟩

/-- The pole order cannot be reduced. -/
theorem exact_order {r : ℕ} (hr : r < d+1) (p : Polynomial ℤ) :
    (p : PowerSeries ℤ) ≠ (1-X)^r * series d := by
  intro hp
  obtain ⟨q, hq, he⟩ := rational d
  have hh : q = (1-Polynomial.X)^(d+1-r) * p := by
    apply Polynomial.coe_injective ℤ
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, hp, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr.le, hq]
  have hzero : q.eval 1 = 0 := by
    rw [hh, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, sub_self, zero_pow (by omega), zero_mul]
  exact (pow_ne_zero d (show (2:ℤ) ≠ 0 by omega)) (he.symm.trans hzero)

/-- Original triangular array indexed by length and the number of A's. -/
def entry (n k : ℕ) := {w : Word | Valid w ∧ w.length = n ∧ w.count A = k}.ncard

theorem diagonal_entry (k d : ℕ) : entry (k+d) k = D k d := by
  unfold entry D
  apply congrArg Set.ncard
  ext w
  rw [Set.mem_ofPred_eq, mem, length_eq]
  exact ⟨fun ⟨h, ha, hb⟩ => ⟨h, hb, by omega⟩, fun ⟨h, ha, hb⟩ => ⟨h, by omega, ha⟩⟩

theorem diagonal_coeff (d i : ℕ) :
    coeff i (series d) = (entry (i+start d+d) (i+start d) : ℤ) := by
  rw [series, coeff_mk, diagonal_entry]

/-- The m-th diagonal, numbered from the main diagonal m=1. -/
theorem A398472 (m : ℕ) (hm : 1 ≤ m) :
    coeff 0 (series (m-1)) = (K (m/2) : ℤ) ∧
    0 < K (m/2) ∧
    (∀ k < m/2, entry (k+(m-1)) k = 0) ∧
    ∃ p : Polynomial ℤ, (p : PowerSeries ℤ) = (1-X)^m * series (m-1) ∧
      p.eval 1 = 2^(m-1) := by
  have h : start (m-1) = m/2 := by unfold start; omega
  refine ⟨?_, K_pos _, fun k hk => ?_, ?_⟩
  · rw [series, coeff_mk, zero_add, first, h]
  · rw [diagonal_entry]
    exact (first_nonzero (m-1)).2 k (by omega)
  · obtain ⟨p, hp, he⟩ := rational (m-1)
    rw [Nat.sub_add_cancel hm] at hp
    exact ⟨p, hp, he⟩

#print axioms split_count
#print axioms one_left
#print axioms balanced
#print axioms diagonal_coeff
#print axioms A398472
#print axioms exact_order

end
end KrewerasDiagonal
end
