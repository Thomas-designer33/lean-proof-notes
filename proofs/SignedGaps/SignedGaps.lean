/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Clark Kimberling's three pairs of gap conjectures, OEIS A325444, A325445,
  A325526, A325527, A325530 and A325531. A single recursion on the integers.
-/
module
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace SignedGaps
variable {s : Prop} {t u v x y m : ℤ}

/-- At a nonzero integer both possible predecessors are smaller in absolute value.
At zero the seed may be either truth value. -/
def keep (s : Prop) (t : ℤ) : Prop :=
  if t = 0 then s else ∀ u : ℤ, (2*u = t ∨ 3*u+1 = t) → ¬ keep s u
termination_by t.natAbs
decreasing_by omega

theorem seed (s : Prop) : keep s 0 ↔ s := by rw [keep,ite_eq_left rfl]

theorem rule (ht : t ≠ 0) :
    keep s t ↔ ∀ u : ℤ, (2*u = t ∨ 3*u+1 = t) → ¬ keep s u := by
  rw [keep,ite_eq_right ht]

theorem blocked (ht : t ≠ 0) (hb : ¬ keep s t) :
    ∃ u : ℤ, (2*u = t ∨ 3*u+1 = t) ∧ keep s u := by
  rw [rule ht] at hb
  push Not at hb
  exact hb

theorem first (ht : t ≠ 0) (hb : ¬ keep s t) (h : t % 3 ≠ 1) :
    ∃ u, 2*u = t ∧ keep s u := by
  obtain ⟨u,hu,hg⟩ := blocked ht hb
  exact ⟨u,by omega,hg⟩

theorem second (ht : t ≠ 0) (hb : ¬ keep s t) (h : t % 2 ≠ 0) :
    ∃ u, 3*u+1 = t ∧ keep s u := by
  obtain ⟨u,hu,hg⟩ := blocked ht hb
  exact ⟨u,by omega,hg⟩

theorem double (ht : t ≠ 0) (h : keep s (2*t)) : ¬ keep s t :=
  (rule (by omega)).mp h _ (.inl rfl)

theorem odd_block (hb : ¬ keep s t) (h : t % 2 ≠ 0) : t % 6 = 1 := by
  obtain ⟨u,hu,_⟩ := second (by omega) hb h
  omega

theorem triple_center (ha : ¬ keep s t) (hb : ¬ keep s (t+1))
    (hc : ¬ keep s (t+2)) : t % 6 = 0 := by
  have h1 := odd_block ha
  have h2 := odd_block hb
  have h3 := odd_block hc
  omega

theorem only_half {t : ℤ} (ht : t ≠ 0) (hm : (2*t) % 3 ≠ 1) :
    keep s (2*t) ↔ ¬ keep s t := by
  refine ⟨double ht,fun h => (rule (by omega)).mpr ?_⟩
  intro v hv
  rwa [show v = t by omega]

/-- Repeated division by two couples m and 3m when m is divisible by three. -/
theorem scale (s : Prop) (t : ℤ) (hm : t % 3 = 0) :
    keep s t ↔ keep s (3*t) := by
  induction t using WellFounded.induction (measure Int.natAbs).wf with
  | h t ih =>
    by_cases hz : t = 0
    · simp [hz]
    by_cases he : t % 2 = 0
    · let v := t / 2
      have eq : t = 2*v := by unfold v; omega
      have eq' : 3*t = 2*(3*v) := by omega
      have hh := ih v (show v.natAbs < t.natAbs by omega) (by omega)
      rw [eq',eq,only_half (by omega) (by omega),only_half (by omega) (by omega),hh]
    constructor
    · intro _
      by_contra hb
      obtain ⟨_,h,_⟩ := first (by omega) hb (by omega)
      omega
    · intro _
      by_contra hb
      obtain ⟨_,h,_⟩ := first (by omega) hb (by omega)
      omega

/-- Three successive even numbers away from zero cannot all be kept. -/
theorem three_even (s : Prop) (a : ℤ)
    (ha : a ≠ 0) (hb : a+1 ≠ 0) (hc : a+2 ≠ 0)
    (hp : keep s (2*a)) (hq : keep s (2*(a+1))) (hr : keep s (2*(a+2))) : False := by
  have hn := double ha hp
  have hn' := double hb hq
  have hn'' := double hc hr
  have hd := triple_center hn hn' hn''
  let m := a/6
  have he : a = 6*m := by unfold m; omega
  obtain ⟨u,hu,hu'⟩ := second hb hn' (by omega)
  have hv : ¬ keep s (4*m+1) :=
    (rule (by omega)).mp hr _ (.inr (by omega))
  have hm := odd_block hv (by omega)
  have hu'' := (scale s u (by omega)).mp hu'
  exact hn (by rwa [show a = 3*u by omega])

theorem no_six (s : Prop) (x : ℤ) (h : ∀ y, x < y → y ≤ x+6 → y ≠ 0 ∧ keep s y) :
    False := by
  let a := (x+2)/2
  have he : x < 2*a ∧ 2*a ≤ x+2 := by unfold a; omega
  obtain ⟨ha,hp⟩ := h (2*a) (by omega) (by omega)
  obtain ⟨hb,hq⟩ := h (2*(a+1)) (by omega) (by omega)
  obtain ⟨hc,hr⟩ := h (2*(a+2)) (by omega) (by omega)
  exact three_even s a (by omega) (by omega) (by omega) hp hq hr

theorem no_four (s : Prop) (x : ℤ) (h : ∀ y, x < y → y ≤ x+4 → ¬ keep s y) :
    False := by
  have hh : ∀ y, x < y → y ≤ x+4 → y%2 ≠ 0 → y%6 = 1 :=
    fun y a b => odd_block (h y a b)
  let t := 2*((x+1)/2)+1
  have he : x < t ∧ t ≤ x+2 ∧ t%2 ≠ 0 := by unfold t; omega
  have h1 := hh t he.1 (by omega) he.2.2
  have h2 := hh (t+2) (by omega) (by omega) (by omega)
  omega

/-- An odd blocked endpoint has residue 1 modulo 6. Halving the two
interior even terms forces incompatible decisions in either orientation. -/
theorem no_five (s : Prop) (x : ℤ) (hx : ¬ keep s x) (hy : ¬ keep s (x+5))
    (h : ∀ y, x < y → y < x+5 → y ≠ 0 ∧ keep s y) : False := by
  have half : ∀ v, x < 2*v → 2*v < x+5 → v ≠ 0 ∧ ¬ keep s v := by
    intro v h1 h2
    obtain ⟨h3,h4⟩ := h _ h1 h2
    exact ⟨by omega,double (by omega) h4⟩
  let m := x/6
  by_cases he : x%2 = 0
  · have hr := odd_block hy (by omega)
    have eq : x = 6*m+2 := by unfold m; omega
    obtain ⟨hu,bu⟩ := half (3*m+2) (by omega) (by omega)
    obtain ⟨hv,bv⟩ := half (3*m+3) (by omega) (by omega)
    obtain ⟨_,e,_⟩ := first hu bu (by omega)
    obtain ⟨_,f,_⟩ := first hv bv (by omega)
    omega
  have hr := odd_block hx he
  have eq : x = 6*m+1 := by unfold m; omega
  obtain ⟨hu,bu⟩ := half (3*m+1) (by omega) (by omega)
  obtain ⟨hv,bv⟩ := half (3*m+2) (by omega) (by omega)
  obtain ⟨v,ev,hv'⟩ := first hv bv (by omega)
  have hn : m ≠ 0 := by
    intro hz
    exact bu (by rwa [show 3*m+1 = v by omega])
  obtain ⟨u,eu,hu'⟩ := second hu bu (by omega)
  obtain ⟨w,ew,hw⟩ := second (by omega) hx he
  exact double (by omega : u ≠ 0) (by rwa [show 2*u = w by omega]) hu'

/-- Scan positive integers once, keeping x exactly when no smaller retained
integer sends a forbidden image to x. -/
def Greedy (d e : ℤ) (A : ℤ → Prop) : Prop :=
  ∀ x, A x ↔ 0 < x ∧ ∀ y, 0 < y → y < x → (2*y+d = x ∨ 3*y+e = x) → ¬ A y

def walk (s : Prop) (f : ℤ → ℤ) (x : ℤ) := 0 < x ∧ keep s (f x)

variable {A B : ℤ → Prop} {d e b : ℤ}

theorem unique (ha : Greedy d e A) (hb : Greedy d e B) : A = B := by
  funext x
  apply propext
  induction x using WellFounded.induction (measure Int.natAbs).wf with
  | h x ih =>
    rw [ha x,hb x]
    exact and_congr_right fun _ => forall_congr' fun y => forall_congr' fun (_ : 0 < y) =>
      forall_congr' fun (_ : y < x) => forall_congr' fun _ =>
        not_congr (ih y (show y.natAbs < x.natAbs by omega))

/-- With b=1, x=1 corresponds to the included seed. Its self-image does
not block it because only earlier selected integers are considered. -/
theorem forward (hb : 0 ≤ b ∧ b ≤ 1) :
    Greedy (-b) (1-2*b) (walk (b = 1) (fun x => x-b)) := by
  intro x
  dsimp only [walk]
  refine and_congr_right fun hx => ?_
  by_cases hz : x-b = 0
  · rw [hz,seed]
    exact ⟨fun _ y hy hlt => by omega,fun _ => by omega⟩
  rw [rule hz]
  constructor
  · intro h y _ _ hy hmem
    exact h (y-b) (by omega) hmem.2
  intro h u hu hkeep
  have hpos : 0 < u+b := by
    by_contra! he
    have heq : u = 0 := by omega
    rw [heq,seed] at hkeep
    omega
  exact h (u+b) hpos (by omega) (by omega) ⟨hpos,by rwa [show u+b-b = u by omega]⟩

theorem backward : Greedy 0 (-1) (walk False (fun x => -x)) := by
  intro x
  dsimp only [walk]
  refine and_congr_right fun hx => ?_
  rw [rule (by omega)]
  constructor
  · intro h y _ _ hy hmem
    exact h (-y) (by omega) hmem.2
  intro h u hu hkeep
  exact h (-u) (by omega) (by omega) (by omega) ⟨by omega,by rwa [show - -u = u by omega]⟩

def complement (A : ℤ → Prop) (x : ℤ) := 0 < x ∧ ¬ A x

def Adj (A : ℤ → Prop) (x y : ℤ) : Prop :=
  A x ∧ A y ∧ x < y ∧ ∀ z, x < z → z < y → ¬ A z

def small : Finset ℤ := {1,2,3,4}
def large : Finset ℤ := {1,2,3,4,6}

theorem ordinary (s : Prop) (hxy : x < y)
    (h : ∀ t, x < t → t < y → ¬ keep s t) : y-x ∈ small := by
  have hb : y-x ≤ 4 := by
    by_contra! hgt
    exact no_four s x fun u hu hl => h u hu (by omega)
  simp only [small,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem special (s : Prop) (hxy : x < y) (hx : ¬ keep s x) (hy : ¬ keep s y)
    (h : ∀ t, x < t → t < y → t ≠ 0 ∧ keep s t) : y-x ∈ large := by
  have hb : y-x ≤ 6 := by
    by_contra! hgt
    exact no_six s x fun u hu hl => h u hu (by omega)
  have h5 : y-x ≠ 5 := by
    intro he
    have eq : y = x+5 := by omega
    subst y
    exact no_five s x hx hy h
  simp only [large,Finset.mem_insert,Finset.mem_singleton]
  omega


/-- Open intervals of positive integers map onto open intervals of the
same length, in either orientation. Only an endpoint may map to zero. -/
def Track (f : ℤ → ℤ) : Prop :=
  ∀ x y, 0 < x → x < y → ∃ l r, r-l = y-x ∧
    ((l = f x ∧ r = f y) ∨ (l = f y ∧ r = f x)) ∧
    ∀ t, l < t → t < r → t ≠ 0 ∧ ∃ z, x < z ∧ z < y ∧ f z = t

theorem shift (hb : b ≤ 1) : Track (fun x => x-b) := by
  intro x y hx hxy
  refine ⟨x-b,y-b,by omega,.inl ⟨rfl,rfl⟩,?_⟩
  intro t hl hr
  exact ⟨by omega,t+b,by omega,by omega,by dsimp; omega⟩

theorem reflect : Track (fun x => -x) := by
  intro x y hx hxy
  refine ⟨-y,-x,by omega,.inr ⟨rfl,rfl⟩,?_⟩
  intro t hl hr
  exact ⟨by omega,-t,by omega,by omega,by dsimp; omega⟩

/-- Both colours occur above every bound. -/
theorem unbounded (s : Prop) {f : ℤ → ℤ} (h : Track f) (x : ℤ) :
    (∃ y, x < y ∧ walk s f y) ∧ (∃ y, x < y ∧ complement (walk s f) y) := by
  let a := max x 1
  have ha : x ≤ a ∧ 0 < a := by unfold a; omega
  obtain ⟨l,r,he,_,hi⟩ := h a (a+7) ha.2 (by omega)
  constructor
  · by_contra! hn
    apply no_four s l
    intro t ht ht'
    obtain ⟨_,z,hz,_,ez⟩ := hi t ht (by omega)
    exact fun hg => hn z (by omega) ⟨by omega,by rwa [ez]⟩
  · by_contra! hn
    apply no_six s l
    intro t ht ht'
    obtain ⟨ht0,z,hz,_,ez⟩ := hi t ht (by omega)
    refine ⟨ht0,?_⟩
    by_contra hb
    exact hn z (by omega) ⟨by omega,fun hz' => hb (by rw [← ez]; exact hz'.2)⟩

def Gaps (A : ℤ → Prop) (D : Finset ℤ) : Prop :=
  (∀ x, ∃ y, x < y ∧ A y) ∧ ∀ x y, Adj A x y → y-x ∈ D

theorem both (s : Prop) {f : ℤ → ℤ} (h : Track f) :
    Gaps (walk s f) small ∧ Gaps (complement (walk s f)) large := by
  refine ⟨⟨fun x => (unbounded s h x).1,?_⟩,⟨fun x => (unbounded s h x).2,?_⟩⟩
  · rintro x y ⟨hx,_,hxy,hn⟩
    obtain ⟨l,r,he,_,hi⟩ := h x y hx.1 hxy
    rw [← he]
    apply ordinary s (by omega)
    intro t ht ht'
    obtain ⟨_,z,hz,hz',ez⟩ := hi t ht ht'
    exact fun hg => hn z hz hz' ⟨hx.1.trans hz,by rwa [ez]⟩
  · rintro x y ⟨hx,hy,hxy,hn⟩
    obtain ⟨l,r,he,he',hi⟩ := h x y hx.1 hxy
    have ha : ¬ keep s (f x) := fun hg => hx.2 ⟨hx.1,hg⟩
    have hb : ¬ keep s (f y) := fun hg => hy.2 ⟨hy.1,hg⟩
    have ends : ¬ keep s l ∧ ¬ keep s r := by
      rcases he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨ha,hb⟩
      · exact ⟨hb,ha⟩
    rw [← he]
    apply special s (by omega) ends.1 ends.2
    intro t ht ht'
    obtain ⟨ht0,z,hz,hz',ez⟩ := hi t ht ht'
    refine ⟨ht0,?_⟩
    by_contra hc
    exact hn z hz hz' ⟨hx.1.trans hz,fun hg => hc (by rw [← ez]; exact hg.2)⟩

/-- The next positive integer retained after a cutoff is exactly the least
larger number avoiding the images of the previously retained terms. -/
def available (A : ℤ → Prop) (d e x : ℤ) : Set ℤ :=
  {z | x < z ∧ ∀ t, A t → t ≤ x → ¬(2*t+d = z ∨ 3*t+e = z)}

theorem least_rule (ha : Greedy d e A) (hx : 0 ≤ x) :
    IsLeast (available A d e x) y ↔
      x < y ∧ A y ∧ ∀ z, x < z → z < y → ¬ A z := by
  have free : ∀ z, x < z → A z → z ∈ available A d e x := by
    intro z hz h
    refine ⟨hz,?_⟩
    intro t ht htx hbad
    exact ((ha z).mp h).2 t ((ha t).mp ht).1 (by omega) hbad ht
  constructor
  · intro h
    obtain ⟨hy,havoid⟩ := h.1
    have gap : ∀ z, x < z → z < y → ¬ A z := by
      intro z hz hzy hg
      have := h.2 (free z hz hg)
      omega
    refine ⟨hy,(ha y).mpr ⟨by omega,?_⟩,gap⟩
    intro t _ hty hbad ht
    by_cases ht' : t ≤ x
    · exact havoid t ht ht' hbad
    exact gap t (by omega) hty ht
  · rintro ⟨hy,hmem,gap⟩
    refine ⟨free y hy hmem,?_⟩
    intro z hz
    obtain ⟨hxz,havoid⟩ := hz
    by_contra! hlt
    apply gap z hxz hlt
    refine (ha z).mpr ⟨by omega,?_⟩
    intro t _ htz hbad ht
    by_cases ht' : t ≤ x
    · exact havoid t ht ht' hbad
    exact gap t (by omega) (by omega) ht

def A325417 := walk False (fun x => x-0)
def A325462 := walk False (fun x => -x)
def A325440 := walk True (fun x => x-1)

theorem base_plus : Greedy 0 1 A325417 := by
  simpa [A325417] using forward (b := 0) (by omega)

theorem base_minus : Greedy 0 (-1) A325462 := backward

theorem base_shift : Greedy (-1) (-1) A325440 := by
  simpa [A325440,show (1:ℤ)-2*1 = -1 by omega] using forward (b := 1) (by omega)

theorem A325444_A325445 (h : Greedy 0 1 A) :
    Gaps A small ∧ Gaps (complement A) large := by
  rw [unique h base_plus]
  exact both _ (shift (by omega))

theorem A325526_A325527 (h : Greedy 0 (-1) A) :
    Gaps A small ∧ Gaps (complement A) large := by
  rw [unique h base_minus]
  exact both _ reflect

theorem A325530_A325531 (h : Greedy (-1) (-1) A) :
    Gaps A small ∧ Gaps (complement A) large := by
  rw [unique h base_shift]
  exact both _ (shift (by omega))

#print axioms least_rule
#print axioms base_plus
#print axioms base_minus
#print axioms base_shift
#print axioms A325444_A325445
#print axioms A325526_A325527
#print axioms A325530_A325531

theorem power_bounds (b : ℕ) : (1:ℤ) ≤ 2^b ∧ (2:ℤ)^b ≤ 6^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ,pow_succ]; omega

theorem separated (b : ℕ) (t z : ℤ) (ht : -(2:ℤ)^b < t) (hn : t < 0) :
    t+6^b*z ≠ 0 := by
  have hb := power_bounds b
  by_cases hz : 0 < z
  · have : (6:ℤ)^b ≤ 6^b*z := by nlinarith
    omega
  have : (6:ℤ)^b*z ≤ 0 := by nlinarith
  omega

/-- A whole negative block is repeated for every seed. Each predecessor
step uses one factor of 2 or 3 in the displacement. -/
theorem repeat_block (s : Prop) (b : ℕ) (t z : ℤ)
    (ht : -(2:ℤ)^b < t) (hn : t < 0) :
    keep s (t+6^b*z) ↔ keep False t := by
  induction b generalizing t z with
  | zero => simp at ht; omega
  | succ b ih =>
    have he := separated (b+1) t z ht hn
    have hp := power_bounds b
    rw [pow_succ] at ht
    rw [rule he,rule (by omega : t ≠ 0)]
    rw [pow_succ,show (6:ℤ)^b * 6 * z = 6 * (6^b*z) by ring]
    let w : ℤ := 6^b*z
    have half (v : ℤ) (hv : 2*v = t) :
        keep s (v+3*w) ↔ keep False v := by
      unfold w
      rw [show 3*((6:ℤ)^b*z) = 6^b*(3*z) by ring]
      exact ih v _ (by omega) (by omega)
    have third (v : ℤ) (hv : 3*v+1 = t) :
        keep s (v+2*w) ↔ keep False v := by
      unfold w
      rw [show 2*((6:ℤ)^b*z) = 6^b*(2*z) by ring]
      exact ih v _ (by omega) (by omega)
    constructor
    · intro h v hv hg
      rcases hv with hv|hv
      · exact h (v+3*w) (.inl (by unfold w; omega)) ((half v hv).mpr hg)
      · exact h (v+2*w) (.inr (by unfold w; omega)) ((third v hv).mpr hg)
    · intro h u hu hg
      rcases hu with hu|hu
      · have hv : 2*(u-3*w) = t := by unfold w; omega
        exact h (u-3*w) (.inl hv) ((half _ hv).mp (by rwa [sub_add_cancel]))
      · have hv : 3*(u-2*w)+1 = t := by unfold w; omega
        exact h (u-2*w) (.inr hv) ((third _ hv).mp (by rwa [sub_add_cancel]))

/-- In the first and third sequences the mask of the second appears
reversed. In the second it also repeats in its original order. -/
theorem mirror (b : ℕ) (z j : ℤ) (hz : 0 < z) (hj : 0 < j) (hb : j < 2^b) :
    (A325417 (6^b*z-j) ↔ A325462 j) ∧
    (A325440 (6^b*z-j+1) ↔ A325462 j) ∧
    (A325462 (6^b*z+j) ↔ A325462 j) := by
  have hp := power_bounds b
  have hle : (6:ℤ)^b ≤ 6^b*z := by nlinarith
  dsimp only [A325417,A325440,A325462,walk]
  simp only [and_iff_right (show 0 < (6:ℤ)^b*z-j by omega),
    and_iff_right (show 0 < (6:ℤ)^b*z-j+1 by omega),
    and_iff_right (show 0 < (6:ℤ)^b*z+j by omega),and_iff_right hj]
  rw [show 6^b*z-j-0 = -j+6^b*z by omega,
    show 6^b*z-j+1-1 = -j+6^b*z by omega,
    show -(6^b*z+j) = -j+6^b*(-z) by ring]
  exact ⟨repeat_block _ b _ z (by omega) (by omega),
    repeat_block _ b _ z (by omega) (by omega), repeat_block _ b _ (-z) (by omega) (by omega)⟩

#print axioms mirror

end SignedGaps
end
