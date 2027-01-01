/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Complete directed induced paths on the two-row ladder (A213274).
  Lists are read from the blocked terminal vertex back to the start.
  A column with two vertices is coded by true. It forces its neighbors to be single.
-/
module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace LadderPaths
open List

abbrev V := ℕ × Bool
abbrev Walk := List V
abbrev Bits := List Bool

variable {x y n m d k : ℕ} {b c : Bool} {p q : Walk} {u v : V} {s t : Bits}

def Adj (u v : V) :=
  (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ ((u.1+1 = v.1 ∨ v.1+1 = u.1) ∧ u.2 = v.2)

def Apart (u v : V) := u ≠ v ∧ ¬ Adj u v

theorem apart_iff : Apart u v ↔
    u.1 ≠ v.1 ∧ ((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) → u.2 ≠ v.2) := by
  unfold Apart Adj
  constructor
  · rintro ⟨h,g⟩
    refine ⟨fun he => ?_,fun ha hb => g (.inr ⟨ha,hb⟩)⟩
    exact h (Prod.ext he (by_contra fun hn => g (.inl ⟨he,hn⟩)))
  · rintro ⟨h,g⟩
    exact ⟨fun he => h (congrArg Prod.fst he),
      fun he => he.elim (fun hf => h hf.1) (fun hf => g hf.1 hf.2)⟩

theorem near (h : Adj u v) : u.1 ≤ v.1+1 ∧ v.1 ≤ u.1+1 := by
  unfold Adj at h
  omega

def Clean : Walk → Prop
  | [] => True
  | [_] => True
  | u::v::t => Adj u v ∧ (∀ z ∈ t, Apart u z) ∧ Clean (v::t)

def Inside (n : ℕ) (p : Walk) := ∀ z ∈ p, z.1 < n

def Complete (n : ℕ) (p : Walk) :=
  Clean p ∧ Inside n p ∧ ∀ z : V, z.1 < n → ¬ Clean (z::p)

abbrev Up (p : Walk) := p.Pairwise (fun a b => a.1 ≤ b.1)
abbrev Down (p : Walk) := p.Pairwise (fun a b => b.1 ≤ a.1)

theorem clean_tail (h : Clean (u::p)) : Clean p := by
  cases p with
  | nil => exact True.intro
  | cons v p => exact h.2.2

/-- If the suffix could only go back, it must remain in its first column.
Otherwise its first horizontal move would form a repetition or a chord. -/
theorem flat (h : Clean (u::v::p))
    (hdir : ∀ z ∈ p, z.1 ≤ v.1+1 → v.1 ≤ z.1+1 → z.1 = v.1 ∨ z.1 = u.1) :
    ∀ z ∈ v::p, z.1 = v.1 := by
  cases p with
  | nil => simp
  | cons z p =>
    have hz := near h.2.2.1
    have he := (hdir z (by simp) hz.2 hz.1).resolve_right
      (apart_iff.mp (h.2.1 z (by simp))).1.symm
    cases p with
    | nil => simp [he]
    | cons a p =>
      have ha := near h.2.2.2.2.1
      have hh := hdir a (by simp) (by omega) (by omega)
      exact (hh.elim (apart_iff.mp (h.2.2.2.1 a (by simp))).1.symm
        (apart_iff.mp (h.2.1 a (by simp))).1.symm).elim

theorem orientation (h : Clean p) : Up p ∨ Down p := by
  induction p with
  | nil => simp [Up]
  | cons u p ih =>
    specialize ih (clean_tail h)
    cases p with
    | nil => simp [Up]
    | cons v p =>
      have had := near h.1
      rcases ih with hu|hd
      · have hv := (pairwise_cons.mp hu).1
        by_cases hle : u.1 ≤ v.1
        · left
          refine pairwise_cons.mpr ⟨?_,hu⟩
          intro z hz
          rcases mem_cons.mp hz with rfl|hz
          · exact hle
          · exact hle.trans (hv z hz)
        · have he := flat h (fun z hz _ _ => by have := hv z hz; omega)
          right
          refine pairwise_cons.mpr ⟨fun z hz => by rw [he z hz]; omega,?_⟩
          exact hu.imp_of_mem (fun ha hb _ => by rw [he _ ha,he _ hb])
      · have hv := (pairwise_cons.mp hd).1
        by_cases hle : v.1 ≤ u.1
        · right
          refine pairwise_cons.mpr ⟨?_,hd⟩
          intro z hz
          rcases mem_cons.mp hz with rfl|hz
          · exact hle
          · exact (hv z hz).trans hle
        · have he := flat h (fun z hz _ _ => by have := hv z hz; omega)
          left
          refine pairwise_cons.mpr ⟨fun z hz => by rw [he z hz]; omega,?_⟩
          exact hd.imp_of_mem (fun ha hb _ => by rw [he _ ha,he _ hb])

def reflect (n : ℕ) (u : V) : V := (n-1-u.1,u.2)

theorem twice (hu : u.1 < n) : reflect n (reflect n u) = u := by
  apply Prod.ext
  · simp only [reflect]; omega
  · rfl

theorem refl_adj (hu : u.1 < n) (hv : v.1 < n) :
    Adj (reflect n u) (reflect n v) ↔ Adj u v := by
  simp only [Adj,reflect]
  have h : n-1-u.1 = n-1-v.1 ↔ u.1 = v.1 := by omega
  have h' : n-1-u.1+1 = n-1-v.1 ∨ n-1-v.1+1 = n-1-u.1 ↔
      u.1+1 = v.1 ∨ v.1+1 = u.1 := by omega
  rw [h,h']

theorem refl_apart (hu : u.1 < n) (hv : v.1 < n) :
    Apart (reflect n u) (reflect n v) ↔ Apart u v := by
  have he : reflect n u = reflect n v ↔ u = v :=
    ⟨fun hh => by rw [← twice hu,hh,twice hv],congrArg _⟩
  rw [Apart,Apart,ne_eq,he,refl_adj hu hv]


theorem refl_inside (h : Inside n p) : Inside n (p.map (reflect n)) := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  have := h v hv
  simp only [reflect]; omega

theorem refl_twice (h : Inside n p) : (p.map (reflect n)).map (reflect n) = p := by
  rw [List.map_map]
  exact (List.map_congr_left (fun z hz => twice (h z hz))).trans (List.map_id _)

theorem refl_clean (h : Inside n p) : Clean (p.map (reflect n)) ↔ Clean p := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    cases p with
    | nil => rfl
    | cons v p =>
      have hu := h u (by simp)
      have hv := h v (by simp)
      have ht : Inside n (v::p) := fun z hz => h z (mem_cons_of_mem _ hz)
      rw [List.map_cons,List.map_cons,Clean,Clean,refl_adj hu hv]
      have he := ih ht
      rw [List.map_cons] at he
      rw [he,List.forall_mem_map]
      exact and_congr_right' (and_congr_left' (forall_congr' fun z => forall_congr'
        fun hz => refl_apart hu (h z (by simp [hz]))))

theorem refl_complete (h : Complete n p) : Complete n (p.map (reflect n)) := by
  refine ⟨(refl_clean h.2.1).mpr h.1,refl_inside h.2.1,?_⟩
  intro u hu hh
  have hi : Inside n (u::p.map (reflect n)) := by
    rw [Inside,forall_mem_cons]; exact ⟨hu,refl_inside h.2.1⟩
  have hc := (refl_clean hi).mpr hh
  rw [List.map_cons,refl_twice h.2.1] at hc
  exact h.2.2 (reflect n u) (by simp only [reflect]; omega) hc

theorem refl_up (h : Inside n p) : Up (p.map (reflect n)) ↔ Down p := by
  rw [Up,pairwise_map]
  constructor
  · intro hd
    exact hd.imp_of_mem (fun ha hb hc => by
      have := h _ ha; have := h _ hb; simp only [reflect] at hc; omega)
  · intro hd
    exact hd.imp (fun hc => by simp only [reflect]; omega)

theorem unique_dir (h : Clean p) (hk : 3 ≤ p.length) (hu : Up p) : ¬ Down p := by
  intro hd
  obtain _|⟨u,_|⟨v,_|⟨z,p⟩⟩⟩ := p <;> simp at hk
  have := (pairwise_cons.mp hu).1 z (by simp)
  have := (pairwise_cons.mp hd).1 z (by simp)
  exact (apart_iff.mp (h.2.1 z (by simp))).1 (by omega)

/-- Starting at (x,b), visit one or two vertices per successive column. -/
def run (x : ℕ) (b : Bool) : Bits → Walk
  | [] => []
  | false::s => (x,b)::run (x+1) b s
  | true::s => (x,b)::(x,!b)::run (x+1) (!b) s

theorem run_length (x : ℕ) (b : Bool) (s : Bits) :
    (run x b s).length = s.length + s.count true := by
  induction s generalizing x b with
  | nil => simp [run]
  | cons a s ih => cases a <;> simp [run,ih] <;> omega

theorem run_bound (hz : u ∈ run x b s) : x ≤ u.1 := by
  induction s generalizing x b with
  | nil => simp [run] at hz
  | cons a s ih =>
    cases a with
    | false =>
      rw [run] at hz
      rcases mem_cons.mp hz with rfl|hz
      · exact le_rfl
      · exact (Nat.le_succ _).trans (ih hz)
    | true =>
      rw [run] at hz
      simp only [mem_cons] at hz
      rcases hz with rfl|rfl|hz
      · exact le_rfl
      · exact le_rfl
      · exact (Nat.le_succ _).trans (ih hz)

theorem run_up (x : ℕ) (b : Bool) (s : Bits) : Up (run x b s) := by
  induction s generalizing x b with
  | nil => simp [run,Up]
  | cons a s ih =>
    have hf (c : Bool) : Up ((x,c)::run (x+1) c s) :=
      pairwise_cons.mpr ⟨fun _ h => (Nat.le_succ _).trans (run_bound h),ih ..⟩
    cases a with
    | false => exact hf b
    | true =>
      rw [run]
      refine pairwise_cons.mpr ⟨?_,hf (!b)⟩
      intro z hz
      rcases mem_cons.mp hz with rfl|hz
      · exact le_rfl
      · exact (Nat.le_succ _).trans (run_bound hz)

theorem run_inside (hx : x ≤ n) : Inside n (run x b s) ↔ x+s.length ≤ n := by
  induction s generalizing x b with
  | nil => simp [run,Inside,hx]
  | cons a s ih =>
    cases a <;> simp only [run,Inside,forall_mem_cons,length_cons]
    · constructor
      · rintro ⟨h,ht⟩; have := (ih (b := b) h).mp ht; omega
      · intro h; exact ⟨by omega,(ih (b := b) (Nat.lt_of_succ_le (by omega))).mpr (by omega)⟩
    · constructor
      · rintro ⟨h,_,ht⟩; have := (ih (b := !b) h).mp ht; omega
      · intro h; exact ⟨by omega,by omega,(ih (b := !b) (Nat.lt_of_succ_le (by omega))).mpr (by omega)⟩

theorem run_head (h : s ≠ []) : (x,b) ∈ run x b s := by
  cases s with
  | nil => contradiction
  | cons a s => cases a <;> simp [run]

theorem run_inj (x : ℕ) (b : Bool) : Function.Injective (run x b) := by
  intro s
  induction s generalizing x b with
  | nil =>
    intro t he
    have hh := congrArg List.length he
    rw [run_length,run_length] at hh
    exact (List.length_eq_zero_iff.mp (by simp at hh; omega)).symm
  | cons a s ih =>
    intro t he
    cases t with
    | nil =>
      have hh := congrArg List.length he
      simp [run_length] at hh
    | cons d t =>
      have same : a = d := by
        have hv (i : Bool) (l : Bits) : (x,!b) ∈ run x b (i::l) ↔ i = true := by
          cases i with
          | true => simp [run]
          | false =>
            have hn : (x,!b) ∉ run (x+1) b l := by
              intro hh
              have : x+1 ≤ x := run_bound hh
              omega
            simp [run,hn]
        exact Bool.eq_iff_iff.mpr (by rw [← hv a s,he,hv])
      subst d
      cases a <;> simp only [run,List.cons.injEq,true_and] at he <;>
        exact congrArg _ (ih _ _ he)

theorem represent (hc : Clean ((x,b)::p)) (hu : Up ((x,b)::p)) :
    ∃ s, run x b s = (x,b)::p := by
  induction p generalizing x b with
  | nil => exact ⟨[false],rfl⟩
  | cons v p ih =>
    rcases v with ⟨y,c⟩
    obtain ⟨s,hs⟩ := ih (clean_tail hc) (pairwise_cons.mp hu).2
    have hxy : x ≤ y := (pairwise_cons.mp hu).1 (y,c) (by simp)
    have ha : (x = y ∧ b ≠ c) ∨ ((x+1=y ∨ y+1=x) ∧ b=c) := hc.1
    rcases ha with ⟨rfl,hb⟩|⟨ha,rfl⟩
    · obtain rfl := Bool.eq_not_of_ne (Ne.symm hb)
      cases s with
      | nil => simp [run] at hs
      | cons a s =>
        cases a with
        | false =>
          rw [run,List.cons.injEq] at hs
          exact ⟨true::s,by rw [run,hs.2]⟩
        | true =>
          rw [run,List.cons.injEq] at hs
          have hmem : (x,!(!b)) ∈ p := hs.2 ▸ mem_cons_self
          exact ((apart_iff.mp (hc.2.1 _ hmem)).1 rfl).elim
    · obtain rfl : x+1 = y := by omega
      exact ⟨false::s,by rw [run,hs]⟩

def Free : Bits → Prop
  | [] => True
  | a::_ => a = false

def Sparse : Bits → Prop
  | [] => True
  | false::s => Sparse s
  | true::s => Free s ∧ Sparse s

theorem far (hz : u ∈ run (x+2) b s) : Apart (x,c) u := by
  have := run_bound hz
  rw [apart_iff]
  simp only
  omega

/-- The next column starts in the same row. Only its first vertex can be a neighbor. -/
theorem single_iff (x : ℕ) (b : Bool) (s : Bits) :
    Clean ((x,b)::run (x+1) b s) ↔ Clean (run (x+1) b s) := by
  refine ⟨clean_tail,?_⟩
  intro hc
  have had : Adj (x,b) (x+1,b) := .inr ⟨.inl rfl,rfl⟩
  cases s with
  | nil => exact True.intro
  | cons a s =>
    cases a with
    | false =>
      rw [run] at hc ⊢
      exact ⟨had,fun _ hz => far hz,hc⟩
    | true =>
      rw [run] at hc ⊢
      refine ⟨had,?_,hc⟩
      intro z hz
      rcases mem_cons.mp hz with rfl|hz
      · simp [apart_iff]
      · exact far hz

theorem clear_iff (x : ℕ) (b : Bool) (s : Bits) :
    (∀ z ∈ run (x+1) (!b) s, Apart (x,b) z) ↔ Free s := by
  cases s with
  | nil => simp [run,Free]
  | cons a s =>
    cases a with
    | false =>
      rw [Free,run,forall_mem_cons]
      exact iff_of_true ⟨by simp [apart_iff],fun _ hz => far hz⟩ rfl
    | true =>
      rw [Free,run,forall_mem_cons,forall_mem_cons]
      simp [apart_iff]

/-- A chord is exactly the obstruction of two consecutive doubled columns. -/
theorem clean_iff (x : ℕ) (b : Bool) (s : Bits) : Clean (run x b s) ↔ Sparse s := by
  induction s generalizing x b with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | false => rw [run,single_iff,Sparse,ih]
    | true =>
      rw [run,Clean,clear_iff,single_iff,ih,Sparse]
      exact and_iff_right (by simp [Adj])

def Jam : Bits → Prop
  | a::c::_ => a = true ∨ c = true
  | _ => False

theorem corner (h : Adj u (0,b)) : u = (0,!b) ∨ u = (1,b) := by
  rcases h with ⟨hx,hb⟩|⟨hx,hb⟩
  · exact .inl (Prod.ext hx (Bool.eq_not_of_ne hb))
  · exact .inr (Prod.ext (by simp only at hx ⊢; omega) hb)

/-- At the boundary an extra vertical step is possible precisely when
the first two columns are both single. -/
theorem endpoint {a : Bool} (hn : 0 < n) (hc : Clean (run 0 b (a::c::s))) :
    (∀ z : V, z.1 < n → ¬ Clean (z::run 0 b (a::c::s))) ↔ Jam (a::c::s) := by
  rw [Jam]
  constructor
  · intro ht
    by_contra! h
    have ha : a = false := by simpa using h.1
    have hd : c = false := by simpa using h.2
    subst a c
    apply ht (0,!b) hn
    have hs := (clean_iff _ _ _).mp hc
    have hh := (clean_iff 0 (!b) (true::false::s)).mpr ⟨rfl,hs⟩
    rw [run,Bool.not_not] at hh
    exact hh
  · intro h z _ hz
    cases a with
    | true =>
      rw [run,Clean] at hz
      rcases corner hz.1 with rfl|rfl
      · exact (hz.2.1 (0,!b) (by simp)).1 rfl
      · have hm := run_head (x := 1) (b := !b) (show c::s ≠ [] by simp)
        exact (apart_iff.mp (hz.2.1 _ (mem_cons_of_mem _ hm))).1 rfl
    | false =>
      have hh := h.resolve_left (by simp)
      subst c
      rw [run,Clean] at hz
      rcases corner hz.1 with rfl|rfl
      · have hf := hz.2.1 (1,!b) (by simp [run])
        exact hf.2 (.inr ⟨.inl rfl,rfl⟩)
      · exact (hz.2.1 (1,b) (run_head (by simp))).1 rfl

theorem head_zero {a : Bool} (h : Complete n (run x b (a::s))) : x = 0 := by
  by_contra hx
  obtain _|x := x
  · contradiction
  have hu : x+1 < n := h.2.1 _ (run_head (by simp))
  exact h.2.2 (x,b) (by simp; omega) ((single_iff _ _ _).mpr h.1)

theorem two_bits (h : 3 ≤ (run x b s).length) : 2 ≤ s.length := by
  have hc : s.count true ≤ s.length := count_le_length
  rw [run_length] at h
  omega

noncomputable def codes (n k : ℕ) : Finset Bits :=
  ((List.finite_length_le Bool n).subset (show
    {s : Bits | s.length ≤ n ∧ Sparse s ∧ Jam s ∧ s.length + s.count true = k} ⊆ _
    from fun _ h => h.1)).toFinset

theorem code_mem : s ∈ codes n k ↔
    s.length ≤ n ∧ Sparse s ∧ Jam s ∧ s.length + s.count true = k := by
  simp [codes]

theorem coded (hs : s ∈ codes n k) (b : Bool) :
    Complete n (run 0 b s) ∧ (run 0 b s).length = k := by
  obtain ⟨hn,hsp,hj,hk⟩ := code_mem.mp hs
  have hc := (clean_iff 0 b s).mpr hsp
  refine ⟨⟨hc,(run_inside (Nat.zero_le _)).mpr (by omega),?_⟩,(run_length ..).trans hk⟩
  obtain _|⟨a,_|⟨c,s⟩⟩ := s
  · contradiction
  · contradiction
  · exact (endpoint (by simp at hn; omega) hc).mpr hj

theorem decode_up (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hc : Complete n p) (hl : p.length = k) (hu : Up p) :
    ∃ b s, s ∈ codes n k ∧ run 0 b s = p := by
  obtain _|⟨⟨x,b⟩,p⟩ := p
  · simp at hl; omega
  obtain ⟨s,hs⟩ := represent hc.1 hu
  rw [← hs] at hc hl
  have ht := two_bits (hl.symm ▸ hk : 3 ≤ (run x b s).length)
  obtain _|⟨a,_|⟨c,s⟩⟩ := s <;> simp at ht
  obtain rfl := head_zero hc
  exact ⟨b,_,code_mem.mpr ⟨by simpa using (run_inside (Nat.zero_le _)).mp hc.2.1,
    (clean_iff ..).mp hc.1,(endpoint (by omega) hc.1).mp hc.2.2,
    (run_length ..).symm.trans hl⟩,hs⟩

def mirror (n : ℕ) (r : Bool) (p : Walk) := if r then p.map (reflect n) else p

theorem reverse_col (hc : Complete n p) (r : Bool) : Complete n (mirror n r p) := by
  unfold mirror; split
  · exact refl_complete hc
  · exact hc

theorem mirror_len (n : ℕ) (r : Bool) (p : Walk) : (mirror n r p).length = p.length := by
  unfold mirror; split <;> simp

theorem mirror_inv (hi : Inside n p) (r : Bool) : mirror n r (mirror n r p) = p := by
  unfold mirror; split
  · exact refl_twice hi
  · rfl

theorem detects (hk : 3 ≤ k) (hs : s ∈ codes n k) (b r : Bool) :
    Up (mirror n r (run 0 b s)) ↔ r = false := by
  obtain ⟨hc,he⟩ := coded hs b
  unfold mirror
  split
  · next hr =>
    rw [refl_up hc.2.1,hr]
    exact iff_of_false (unique_dir hc.1 (by omega) (run_up ..)) (by simp)
  · next hr => exact iff_of_true (run_up ..) (by simpa using hr)

theorem run_row (h : Jam s) (e : run 0 b s = run 0 c t) : b = c ∧ s = t := by
  have first (a : Bool) (l : Bits) (hl : l ≠ []) : (run 0 a l).head? = some (0,a) := by
    obtain _|⟨i,l⟩ := l
    · contradiction
    · cases i <;> rfl
  have hs : s ≠ [] := by rintro rfl; contradiction
  have ht : t ≠ [] := by
    rintro rfl
    have hh := congrArg List.head? e
    rw [first _ _ hs] at hh
    contradiction
  have hb := congrArg List.head? e
  rw [first _ _ hs,first _ _ ht] at hb
  have he : b = c := congrArg Prod.snd (Option.some.inj hb)
  subst c
  exact ⟨rfl,run_inj _ _ e⟩

abbrev Paths (n k : ℕ) := {p : Walk // Complete n p ∧ p.length = k}

noncomputable def build (n k : ℕ) : Bool × Bool × ↥(codes n k) → Paths n k
  | ⟨r,b,s⟩ => ⟨mirror n r (run 0 b s.val),reverse_col (coded s.property b).1 r,
      (mirror_len ..).trans (coded s.property b).2⟩

theorem from_up (hn : 2 ≤ n) (hk : 3 ≤ k) (p : Paths n k)
    (r : Bool) (hu : Up (mirror n r p.val)) : ∃ z, build n k z = p := by
  obtain ⟨b,s,hs,he⟩ := decode_up hn hk (reverse_col p.property.1 r)
    ((mirror_len ..).trans p.property.2) hu
  refine ⟨⟨r,b,s,hs⟩,Subtype.ext ?_⟩
  change mirror n r (run 0 b s) = p.val
  rw [he,mirror_inv p.property.1.2.1]

theorem encoding (hn : 2 ≤ n) (hk : 3 ≤ k) : Function.Bijective (build n k) := by
  constructor
  · rintro ⟨r,b,⟨s,hs⟩⟩ ⟨l,c,⟨t,ht⟩⟩ he
    have hh := congrArg Subtype.val he
    change mirror n r (run 0 b s) = mirror n l (run 0 c t) at hh
    have hr : r = l := by
      have hf : r = false ↔ l = false := by rw [← detects hk hs b,hh,detects hk ht c]
      exact Bool.eq_iff_iff.mpr (by simpa using not_congr hf)
    subst l
    have he' := congrArg (mirror n r) hh
    rw [mirror_inv (coded hs b).1.2.1,mirror_inv (coded ht c).1.2.1] at he'
    obtain ⟨rfl,rfl⟩ := run_row (code_mem.mp hs).2.2.1 he'
    rfl
  · intro p
    rcases orientation p.property.1.1 with hu|hd
    · exact from_up hn hk p false hu
    · exact from_up hn hk p true ((refl_up p.property.1.2.1).mpr hd)

/-- Divide the number of directed paths by two, as in the table. -/
noncomputable def entry (n k : ℕ) := Nat.card (Paths n k) / 2

theorem twice_codes (hn : 2 ≤ n) (hk : 3 ≤ k) :
    entry n k = 2 * (codes n k).card := by
  rw [entry,← Nat.card_congr (Equiv.ofBijective _ (encoding hn hk)),
    Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_coe]
  simp


/- Count sparse column words by the number of doubled columns. -/
open Finset

noncomputable def pack (m : ℕ) (P : Bits → Prop) : Finset Bits :=
  ((List.finite_length_eq Bool m).subset (show {s | s.length = m ∧ P s} ⊆ _
    from fun _ h => h.1)).toFinset

noncomputable def loose (m d : ℕ) := pack m fun s => Sparse s ∧ s.count true = d
noncomputable def free (m d : ℕ) := pack m fun s => Free s ∧ Sparse s ∧ s.count true = d
noncomputable def jammed (m d : ℕ) := pack (m+2) fun s => Jam s ∧ Sparse s ∧ s.count true = d+1

theorem loose_mem : s ∈ loose m d ↔ s.length = m ∧ Sparse s ∧ s.count true = d := by
  simp [loose,pack]

theorem free_mem : s ∈ free m d ↔ s.length = m ∧ Free s ∧ Sparse s ∧ s.count true = d := by
  simp [free,pack]

theorem jammed_mem : s ∈ jammed m d ↔
    s.length = m+2 ∧ Jam s ∧ Sparse s ∧ s.count true = d+1 := by
  simp [jammed,pack]

theorem empty_size (d : ℕ) :
    (loose 0 d).card = Nat.choose 0 d ∧ (free 0 d).card = Nat.choose 0 d := by
  have hh : loose 0 d = free 0 d := by
    ext s
    rw [loose_mem,free_mem]
    cases s <;> simp [Free]
  rw [← hh,and_self]
  by_cases hd : d = 0
  · subst d
    have he : loose 0 0 = {[]} := by ext s; cases s <;> simp [loose_mem,Sparse]
    simp [he]
  · have he : loose 0 d = ∅ := by
      ext s
      cases s <;> simp [loose_mem,Ne.symm hd]
    simp [he,Nat.choose_eq_zero_of_lt (show 0 < d by omega)]

theorem no_double (m : ℕ) : (loose m 0).card = 1 := by
  have he : loose m 0 = {List.replicate m false} := by
    ext s
    rw [loose_mem,Finset.mem_singleton]
    induction m generalizing s with
    | zero => cases s <;> simp [Sparse]
    | succ m ih =>
      cases s with
      | nil => simp
      | cons a s =>
        cases a <;> simp [Sparse,List.replicate_succ,← ih]
  rw [he,card_singleton]

theorem free_succ (m d : ℕ) : (free (m+1) d).card = (loose m d).card := by
  have he : free (m+1) d = (loose m d).image (List.cons false) := by
    ext s
    rw [free_mem,Finset.mem_image]
    cases s with
    | nil => simp
    | cons a s =>
      simp [Free,loose_mem]
      constructor
      · rintro ⟨h,rfl,hs,hd⟩
        exact ⟨⟨h,hs,by simpa using hd⟩,rfl⟩
      · rintro ⟨⟨h,hs,hd⟩,rfl⟩
        exact ⟨h,rfl,hs,by simpa using hd⟩
  rw [he,card_image_of_injective _ List.cons_injective]

theorem add_head {A B : Finset Bits} {f g : Bits → Bits}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ u v, f u ≠ g v) :
    (A.image f ∪ B.image g).card = A.card + B.card := by
  rw [card_union_of_disjoint,card_image_of_injective _ hf,card_image_of_injective _ hg]
  apply Finset.disjoint_left.mpr
  intro s ha hb
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v,_,he⟩ := Finset.mem_image.mp hb
  exact hfg u v he.symm

theorem loose_succ (m d : ℕ) :
    (loose (m+1) (d+1)).card = (loose m (d+1)).card + (free m d).card := by
  have he : loose (m+1) (d+1) =
      (loose m (d+1)).image (List.cons false) ∪ (free m d).image (List.cons true) := by
    ext s
    rw [loose_mem,Finset.mem_union,Finset.mem_image,Finset.mem_image]
    cases s with
    | nil => simp
    | cons a s =>
      cases a <;> simp [loose_mem,free_mem,Sparse,and_assoc]
  rw [he]
  exact add_head List.cons_injective List.cons_injective (by simp)

theorem sparse_count (m d : ℕ) :
    (loose m d).card = (m+1-d).choose d ∧ (free m d).card = (m-d).choose d := by
  induction m generalizing d with
  | zero =>
    rw [(empty_size d).1,(empty_size d).2]
    by_cases hd : d = 0
    · simp [hd]
    · rw [show 0+1-d=0 by omega,show 0-d=0 by omega]; exact ⟨rfl,rfl⟩
  | succ m ih =>
    refine ⟨?_,(free_succ m d).trans (ih d).1⟩
    cases d with
    | zero => rw [no_double,Nat.choose_zero_right]
    | succ d =>
      rw [loose_succ,(ih (d+1)).1,(ih d).2,show m+1-(d+1)=m-d by omega,add_comm]
      by_cases hl : d ≤ m
      · rw [show m.succ+1-(d.succ) = (m-d).succ by omega,Nat.choose_succ_succ]
      · rw [Nat.choose_eq_zero_of_lt (show m-d<d by omega),
          Nat.choose_eq_zero_of_lt (show m-d<d+1 by omega),
          Nat.choose_eq_zero_of_lt (show m.succ+1-d.succ<d+1 by omega)]

theorem jammed_count (m d : ℕ) :
    (jammed m d).card = (m+1-d).choose d + (m-d).choose d := by
  have he : jammed m d =
      (loose m d).image (fun s => true::false::s) ∪
      (free m d).image (fun s => false::true::s) := by
    ext s
    rw [jammed_mem,Finset.mem_union,Finset.mem_image,Finset.mem_image]
    obtain _|⟨a,_|⟨c,s⟩⟩ := s
    · simp [Jam]
    · simp [Jam]
    · cases a <;> simp [Jam,Sparse,Free,loose_mem,free_mem]
      · constructor
        · rintro ⟨hl,rfl,hs,hc⟩
          exact ⟨⟨hl,hs.1,hs.2,by simpa using hc⟩,rfl⟩
        · rintro ⟨⟨hl,hf,hs,hc⟩,rfl⟩
          exact ⟨hl,rfl,⟨hf,hs⟩,by simp [hc]⟩
      · constructor
        · rintro ⟨hl,⟨rfl,hs⟩,hc⟩
          exact ⟨⟨hl,hs,by simpa using hc⟩,rfl⟩
        · rintro ⟨⟨hl,hs,hc⟩,rfl⟩
          exact ⟨hl,⟨rfl,hs⟩,by simpa using hc⟩
  rw [he,add_head _ _ (by simp),(sparse_count m d).1,(sparse_count m d).2]
  all_goals intro u v h; simpa using h


theorem jam_size (h : Jam s) : 2 ≤ s.length ∧ 1 ≤ s.count true := by
  obtain _|⟨a,_|⟨b,s⟩⟩ := s
  · contradiction
  · contradiction
  · exact ⟨by simp, count_pos_iff.mpr (by rw [Jam] at h; simp; tauto)⟩

/-- With length k+3 and d+1 double columns, the occupied width is k−d+2. -/
noncomputable def layer (n k d : ℕ) : Finset Bits :=
  if k-d+2 ≤ n then jammed (k-d) d else ∅

theorem layer_mem : s ∈ layer n k d ↔ k-d+2 ≤ n ∧ s ∈ jammed (k-d) d := by
  unfold layer
  split <;> simp_all

theorem decompose (n k : ℕ) :
    codes n (k+3) = (Finset.range (k+1)).biUnion (layer n k) := by
  ext s
  rw [code_mem,mem_biUnion]
  constructor
  · rintro ⟨hn,hsp,hj,hk⟩
    obtain ⟨hm,hd⟩ := jam_size hj
    exact ⟨s.count true - 1,Finset.mem_range.mpr (by omega),layer_mem.mpr
      ⟨by omega,jammed_mem.mpr ⟨by omega,hj,hsp,by omega⟩⟩⟩
  · rintro ⟨d,hd,hs⟩
    obtain ⟨hn,ht⟩ := layer_mem.mp hs
    obtain ⟨hl,hj,hsp,hc⟩ := jammed_mem.mp ht
    have := Finset.mem_range.mp hd
    exact ⟨by omega,hsp,hj,by omega⟩

def term (k d : ℕ) := (k+1-2*d).choose d + (k-2*d).choose d

theorem exact_count (hn : 2 ≤ n) (k : ℕ) :
    entry n (k+3) =
      2 * ∑ d ∈ Finset.range (k+1), if k-d+2 ≤ n then term k d else 0 := by
  have hd : (↑(Finset.range (k+1)) : Set ℕ).PairwiseDisjoint (layer n k) := by
    intro d _ e _ hne
    apply Finset.disjoint_left.mpr
    intro s hs ht
    have hd := (jammed_mem.mp (layer_mem.mp hs).2).2.2.2
    have he := (jammed_mem.mp (layer_mem.mp ht).2).2.2.2
    omega
  rw [twice_codes hn (by omega),decompose,card_biUnion hd]
  congr 1
  apply sum_congr rfl
  intro d hd'
  have := Finset.mem_range.mp hd'
  unfold layer
  split
  · rw [jammed_count,term,show k-d+1-d = k+1-2*d by omega,show k-d-d = k-2*d by omega]
  · exact card_empty

theorem pair_sum (f : ℕ → ℕ) (m : ℕ) :
    ∑ j ∈ Finset.range (2*m), f j =
      ∑ d ∈ Finset.range m, (f (2*d) + f (2*d+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ,
      add_assoc]

def A097333 (m : ℕ) := ∑ j ∈ Finset.range (m+1), (m-j).choose (j/2)

theorem target (k : ℕ) : A097333 (k+1) = ∑ d ∈ Finset.range (k+1), term k d := by
  let f := fun j => (k+1-j).choose (j/2)
  have hz : ∑ j ∈ Ico (k+2) (2*(k+1)), f j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have := (Finset.mem_Ico.mp hj).1
    exact Nat.choose_eq_zero_of_lt (by omega)
  have hs := sum_range_add_sum_Ico f (show k+2 ≤ 2*(k+1) by omega)
  rw [hz,add_zero,pair_sum] at hs
  refine hs.trans (sum_congr rfl ?_)
  intro d _
  unfold f term
  rw [show 2*d/2=d by omega,show (2*d+1)/2=d by omega,
    show k+1-(2*d+1)=k-2*d by omega]

theorem stable (hn : 2 ≤ n) (k : ℕ) :
    entry n (k+3) = 2*A097333 (k+1) ↔ k+2 ≤ n := by
  rw [exact_count hn,target]
  constructor
  · intro he
    by_contra h
    have hlt : (∑ d ∈ Finset.range (k+1), if k-d+2 ≤ n then term k d else 0) <
        ∑ d ∈ Finset.range (k+1), term k d := by
      apply Finset.sum_lt_sum
      · intro d _
        split <;> omega
      · exact ⟨0,by simp,by simp [h,term]⟩
    omega
  · intro h
    congr 1
    exact sum_congr rfl fun d _ => ite_eq_left (by omega)

def bound (n : ℕ) := (3*n+n%2)/2

theorem term_zero (h : k+1 < 3*d) : term k d = 0 := by
  rw [term,Nat.choose_eq_zero_of_lt (show k+1-2*d < d by omega),
    Nat.choose_eq_zero_of_lt (show k-2*d < d by omega)]

theorem support (hn : 2 ≤ n) (k : ℕ) : 0 < entry n (k+3) ↔ k+3 ≤ bound n := by
  rw [exact_count hn,bound]
  constructor
  · intro he
    by_contra! hl
    have hz : (∑ d ∈ Finset.range (k+1), if k-d+2 ≤ n then term k d else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro d _
      split
      · exact term_zero (by omega)
      · rfl
    rw [hz] at he; omega
  · intro h
    let d := k+2-n
    have hd : d ≤ k := by unfold d; omega
    have hf : k-d+2 ≤ n := by unfold d; omega
    have ht : 3*d ≤ k+1 := by unfold d; omega
    apply Nat.mul_pos (by omega)
    apply Finset.sum_pos' (fun i _ => Nat.zero_le _)
    refine ⟨d,Finset.mem_range.mpr (by omega),?_⟩
    rw [ite_eq_left hf,term]
    exact Nat.add_pos_left (Nat.choose_pos (by omega)) _

theorem maximum (hn : 2 ≤ n) : IsGreatest {j | 0 < entry n j} (bound n) := by
  have hb : 3 ≤ bound n := by unfold bound; omega
  constructor
  · have he := (support hn (bound n-3)).mpr (by omega)
    rwa [Nat.sub_add_cancel hb] at he
  · intro j hj
    change 0 < entry n j at hj
    by_cases h : 3 ≤ j
    · have he := (support hn (j-3)).mp (by rwa [Nat.sub_add_cancel h])
      omega
    · omega

/-- Only one width contributes at the longest length. -/
theorem longest (hn : 2 ≤ n) :
    entry n (bound n) = if n % 2 = 0 then n+2 else 2 := by
  let k := bound n-3
  let d := k+2-n
  have hb : bound n = k+3 := by unfold k bound; omega
  have he : 2*(k+3) = 3*n+n%2 := by rw [← hb,bound]; omega
  have hd : d ≤ k := by unfold d; omega
  have hf : k-d+2 ≤ n := by unfold d; omega
  rw [hb,exact_count hn,Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left hf,term]
    split
    · rw [show k+1-2*d=d+1 by unfold d; omega,show k-2*d=d by unfold d; omega,
        Nat.choose_succ_self_right,Nat.choose_self]
      unfold d
      omega
    · rw [show k+1-2*d=d by unfold d; omega,Nat.choose_self,
        Nat.choose_eq_zero_of_lt (show k-2*d < d by unfold d; omega)]
  · intro e _ hne
    split
    · exact term_zero (by unfold d at hne; omega)
    · rfl

theorem A213274 (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (entry n k = 2 * A097333 (k-2) ↔ k-1 ≤ n) ∧
    (0 < entry n k ↔ k ≤ (3*n+n%2)/2) := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  exact ⟨stable hn j,support hn j⟩

#print axioms orientation
#print axioms clean_iff
#print axioms endpoint
#print axioms encoding
#print axioms jammed_count
#print axioms exact_count
#print axioms maximum
#print axioms longest
#print axioms A213274

end LadderPaths
end
