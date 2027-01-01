/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Six gap laws A325518 to A325523. The complement of the greedy sequence avoiding
  doubling and floor(3x/2) cannot have a gap above seven.
-/
module
public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace FloorDescent

def F (x : ℤ) := 3*x/2

/-- Read positive integers in increasing order. Only earlier terms can block x. -/
def keep (f : ℤ → ℤ) (x : ℤ) : Prop :=
  0 < x ∧ ∀ y : ℤ, 0 < y → y < x → (f y = x ∨ F y = x) → ¬ keep f y
termination_by x.natAbs
decreasing_by omega

def reject (f : ℤ → ℤ) (x : ℤ) := 0 < x ∧ ¬ keep f x

variable {f : ℤ → ℤ} {x y a b k n : ℤ}

theorem positive (h : keep f x) : 0 < x := by rw [keep] at h; exact h.1

theorem avoid (hx : keep f x) (hy : 0 < y) (hl : y < x) (he : f y = x ∨ F y = x) :
    ¬ keep f y := by
  rw [keep] at hx
  exact hx.2 y hy hl he

theorem cause (hx : 0 < x) (hr : ¬ keep f x) :
    ∃ y, 0 < y ∧ y < x ∧ (f y = x ∨ F y = x) ∧ keep f y := by
  rw [keep,and_iff_right hx] at hr
  push Not at hr
  exact hr

def available (f : ℤ → ℤ) (x : ℤ) : Set ℤ :=
  {z | x < z ∧ ∀ t, keep f t → t ≤ x → ¬ (f t = z ∨ F t = z)}

theorem least_rule (hx : 0 ≤ x) :
    IsLeast (available f x) y ↔
      x < y ∧ keep f y ∧ ∀ z, x < z → z < y → ¬ keep f z := by
  have free : ∀ z, x < z → keep f z → z ∈ available f x := by
    intro z hz h
    exact ⟨hz,fun _ ht htx hbad => avoid h (positive ht) (by omega) hbad ht⟩
  constructor
  · intro h
    obtain ⟨hy,havoid⟩ := h.1
    have gap : ∀ z, x < z → z < y → ¬ keep f z := by
      intro z hz hzy hg
      have := h.2 (free z hz hg)
      omega
    refine ⟨hy,?_,gap⟩
    rw [keep]
    refine ⟨by omega,?_⟩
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
    rw [keep]
    refine ⟨by omega,?_⟩
    intro t _ htz hbad ht
    by_cases ht' : t ≤ x
    · exact havoid t ht ht' hbad
    exact gap t (by omega) (by omega) ht

def Adj (A : ℤ → Prop) (x y : ℤ) : Prop :=
  A x ∧ A y ∧ x < y ∧ ∀ z, x < z → z < y → ¬ A z

def BoundedGaps (A : ℤ → Prop) (d : ℤ) : Prop :=
  (∀ x, ∃ y, x < y ∧ A y) ∧ ∀ x y, Adj A x y → 1 ≤ y-x ∧ y-x ≤ d

theorem from_windows {A : ℤ → Prop} {d : ℤ} (hp : ∀ x, A x → 0 < x)
    (h : ∀ x, 0 < x → ¬ ∀ t, x ≤ t → t < x+d → ¬ A t) : BoundedGaps A d := by
  constructor
  · intro x
    by_contra! hn
    exact h (max x 0+1) (by omega) fun t ht _ => hn t (by omega)
  · rintro x y ⟨hx,_,hl,hi⟩
    have := hp x hx
    refine ⟨by omega,?_⟩
    by_contra! he
    exact h (x+1) (by omega) fun t ht ht' => hi t (by omega) (by omega)

abbrev G := keep (fun x => 2*x)
abbrev R := reject (fun x => 2*x)

theorem pred (hx : 0 < x) (hr : ¬ G x) :
    ∃ y, 0 < y ∧ y < x ∧ (2*y = x ∨ 3*y/2 = x) ∧ G y := cause hx hr

theorem doubled (h : G (2*x)) : ¬ G x := by
  have := positive h
  exact avoid h (by omega) (by omega) (.inl rfl)

theorem flip (h : G x) : ¬ G (2*x) := fun hg => doubled hg h

theorem floor_pre (hx : G x) (hy : 1 < y) (he : 3*y/2 = x) : ¬ G y :=
  avoid hx (by omega) (by omega) (.inr he)

theorem odd_safe (ho : x%2 = 1) (hm : x%3 = 2) (hx : 0 < x) : G x := by
  by_contra hr
  obtain ⟨_,_,_,he,_⟩ := pred hx hr
  omega

theorem only_double (hp : 0 < x) (hm : x%3 = 2) (hr : ¬ G x) :
    ∃ y, 2*y = x ∧ G y := by
  obtain ⟨y,_,_,he,hy⟩ := pred hp hr
  exact ⟨y,by omega,hy⟩

theorem odd_step (hx : 0 < x) (he : x%2 = 0) :
    G (3*x+1) ↔ ¬ G (2*x+1) := by
  refine ⟨fun h => floor_pre h (by omega) (by omega),?_⟩
  intro h
  by_contra hn
  obtain ⟨y,_,_,hy,hg⟩ := pred (by omega) hn
  exact h (by rwa [show 2*x+1 = y by omega])

/-- A kept number takes out both possible predecessors of its triple. -/
theorem up (h : G x) : G (3*x) := by
  have hx := positive h
  by_contra hb
  obtain ⟨y,_,_,hy,hg⟩ := pred (by omega) hb
  rcases hy with he|he
  · have hh : x ≠ 1 := by omega
    exact floor_pre hg (by omega : 1 < x) (by omega) h
  exact flip h (by rwa [show 2*x = y by omega])

theorem triple (hx : 0 < x) : G (3*x) ↔ G x := by
  refine ⟨fun hg => ?_,up⟩
  by_contra hr
  obtain ⟨y,_,_,hy,hy'⟩ := pred hx hr
  have h2 : ¬ G (2*x) := floor_pre hg (by omega) (by omega)
  rcases hy with he|he
  · apply flip (up hy')
    rwa [show 2*(3*y) = 3*x by omega]
  by_cases he' : 3*y = 2*x
  · exact h2 (by rw [← he']; exact up hy')
  obtain ⟨v,hv,hg'⟩ := only_double (by omega) (by omega) h2
  exact hr (by rwa [show x = v by omega])

theorem no_seven_mod (hx : 0 < x) (hg : G x) : x % 9 ≠ 7 := by
  intro he
  let y := (2*x+1)/3
  have hy : y%2 = 1 ∧ y%3 = 2 ∧ 1 < y ∧ 3*y/2 = x := by unfold y; omega
  exact floor_pre hg hy.2.2.1 hy.2.2.2 (odd_safe hy.1 hy.2.1 (by omega))

/-- If k is even and 1 modulo 3, the colours at 2k and 8k cannot
both be rejections. The three selected ancestors would cycle modulo 9. -/
theorem ancestors (hk : 0 < k) (he : k%2 = 0) (hm : k%3 = 1)
    (h2 : ¬ G (2*k)) (h8 : ¬ G (8*k)) : False := by
  obtain ⟨a,ha,ga⟩ := only_double (by omega) (by omega) h2
  obtain ⟨b,hb,gb⟩ := only_double (by omega) (by omega) h8
  let t := k/2
  have ht : 2*t = a := by unfold t; omega
  have h : ¬ G t := doubled (by rwa [ht])
  obtain ⟨c,hc,gc⟩ := only_double (by omega) (by omega) h
  have h1 := no_seven_mod (by omega) ga
  have h3 := no_seven_mod (by omega) gb
  have h4 := no_seven_mod (by omega) gc
  have ha' : a % 3 = 1 := by omega
  have hh : a % 9 % 3 = 1 := by
    rw [Int.emod_emod_of_dvd a (by exact ⟨3,rfl⟩ : (3:ℤ) ∣ 9)]
    exact ha'
  have hz : a % 9 = 1 ∨ a % 9 = 4 := by omega
  rcases hz with hz|hz
  · apply h4
    have hv : 4*c = 9*(a/9)+1 := by omega
    have hw : c = 9*(7*(a/9)-3*c)+7 := by omega
    omega
  · apply h3
    have hw : b = 9*(4*(a/9)+1)+7 := by omega
    omega

/-- The two odd offsets keep their residue roles on descent by three. -/
theorem descent (k r s : ℤ) (hk : 0 < k) (he : k%2 = 0)
    (hr : 0 < r) (hs : 0 < s) (hr3 : r%3 = 1) (hs3 : s%3 = 2)
    (h2 : ¬ G (2*k)) (h8 : ¬ G (8*k)) (ha : G (r*k+1)) (hb : ¬ G (s*k+1)) : False := by
  induction k using WellFounded.induction (measure Int.natAbs).wf generalizing r s with
  | h k ih =>
    have ht : k%3 ≠ 1 := fun hh => ancestors hk he hh h2 h8
    have hn : k%3 ≠ 2 := by
      intro hh
      have hmod : (s*k)%3 = 1 := by rw [Int.mul_emod,hs3,hh]; rfl
      have hev : (s*k)%2 = 0 := by rw [Int.mul_emod,he]; simp
      have hp : 0 < s*k := by positivity
      exact hb (odd_safe (by omega) (by omega) (by omega))
    let v := k/3
    have hv : k = 3*v := by unfold v; omega
    have hv' : 0 < v := by omega
    have he' : v%2 = 0 := by omega
    have step : ∀ t : ℤ, 0 < t → (G (t*k+1) ↔ ¬ G (2*t*v+1)) := by
      intro t ht
      have hp : 0 < t*v := by positivity
      have hh : (t*v)%2 = 0 := by rw [Int.mul_emod,he']; simp
      rw [hv,show t*(3*v) = 3*(t*v) by ring,show 2*t*v = 2*(t*v) by ring]
      exact odd_step hp hh
    have va : G (2*s*v+1) := by
      by_contra hn'
      exact hb ((step s hs).mpr hn')
    have vb := (step r hr).mp ha
    have v2 : ¬ G (2*v) := fun h => h2 (by rw [show 2*k = 3*(2*v) by omega]; exact up h)
    have v8 : ¬ G (8*v) := fun h => h8 (by rw [show 8*k = 3*(8*v) by omega]; exact up h)
    exact ih v (show v.natAbs < k.natAbs by omega) (2*s) (2*r) hv' he' (by omega) (by omega)
      (by omega) (by omega) v2 v8 va vb

/-- An odd index k would make one of two successive halvings impossible. -/
theorem even_index (hk : 0 < k) (ha : G (9*k+1)) : k%2 = 0 := by
  by_contra hn
  let t := (9*k+1)/2
  have ht : 2*t = 9*k+1 := by unfold t; omega
  have hh : ¬ G t := doubled (by rwa [ht])
  obtain ⟨v,hv,gv⟩ := only_double (by omega) (by omega) hh
  let u := (3*k+1)/2
  have hu : u%2 = 1 ∧ u%3 = 2 ∧ 1 < u ∧ 3*u/2 = v := by unfold u; omega
  exact floor_pre gv hu.2.2.1 hu.2.2.2 (odd_safe hu.1 hu.2.1 (by omega))

/-- The first floor-predecessor of a seven-term run is a multiple of six. -/
theorem aligned (hx : 0 < x) (h : ∀ i, x ≤ i → i < x+7 → G i) :
    ∃ p, 0 < p ∧ (x = 9*p-1 ∨ x = 9*p) := by
  have h1 : G 1 := by
    by_contra hn
    obtain ⟨_,_,_,_,_⟩ := pred (by omega) hn
    omega
  have h3 : 3 ≤ x := by
    by_contra! hs
    exact flip h1 (h _ (by omega) (by omega))
  let j := (2*x+2)/3
  let p := j/6
  have hj : 3*j/2 ≥ x ∧ 3*(j-1)/2 < x := by unfold j; omega
  have hp : 6*p ≤ j ∧ j < 6*p+6 := by unfold p; omega
  have he : j = 6*p := by
    by_contra hn
    have hy : G (6*p+5) := odd_safe (by omega) (by omega) (by omega)
    exact floor_pre (h (3*(6*p+5)/2) (by omega) (by omega)) (by omega) rfl hy
  exact ⟨p,by omega,by omega⟩

theorem no_seven (hx : 0 < x) (h : ∀ i, x ≤ i → i < x+7 → G i) : False := by
  obtain ⟨p,hp,he⟩ := aligned hx h
  have hp2 := even_index hp (h _ (by omega) (by omega))
  let q := p/2
  have hq : p = 2*q := by unfold q; omega
  have hn : ¬ G (9*q+2) := doubled (h _ (by omega) (by omega))
  obtain ⟨_,hr,_⟩ := only_double (by omega) (by omega) hn
  let k := q/2
  have eq : p = 4*k := by unfold k; omega
  have hk : 0 < k := by omega
  have hhalf : ¬ G (18*k+2) := doubled (h _ (by omega) (by omega))
  obtain ⟨v,ev,hv⟩ := only_double (by omega) (by omega) hhalf
  have h9 : G (9*k+1) := by rwa [show 9*k+1 = v by omega]
  have hke := even_index hk h9
  have h18 : ¬ G (18*k) := doubled (h _ (by omega) (by omega))
  have h2 : ¬ G (2*k) := fun hg => h18 (by rw [show 18*k = 3*(3*(2*k)) by omega]; exact up (up hg))
  have hf : ∀ y, 24*k ≤ y → y ≤ 24*k+3 → ¬ G y :=
    fun y hy hy' => floor_pre (h (3*y/2) (by omega) (by omega)) (by omega) rfl
  have h8 : ¬ G (8*k) := fun hg =>
    hf (24*k) (by omega) (by omega) (by rw [show 24*k = 3*(8*k) by omega]; exact up hg)
  have hb : ¬ G (8*k+1) := fun hg =>
    hf (24*k+3) (by omega) (by omega) (by rw [show 24*k+3 = 3*(8*k+1) by omega]; exact up hg)
  have ha : G (4*k+1) := by
    by_contra h4
    have h6 : G (6*k+1) := by
      rw [show 6*k+1 = 3*(2*k)+1 by omega,odd_step (by omega) (by omega)]
      rwa [show 2*(2*k)+1 = 4*k+1 by omega]
    exact floor_pre h9 (by omega) (by omega) h6
  exact descent k 4 8 hk hke (by omega) (by omega) (by omega) (by omega) h2 h8 ha hb

theorem A325518 : BoundedGaps G 6 := by
  apply from_windows (fun _ => positive)
  intro x hx hn
  let t := 6*(x/6)+5
  have he : x ≤ t ∧ t < x+6 ∧ t%2 = 1 ∧ t%3 = 2 := by unfold t; omega
  exact hn t he.1 he.2.1 (odd_safe he.2.2.1 he.2.2.2 (by omega))

theorem A325519 : BoundedGaps R 7 := by
  apply from_windows (fun _ h => h.1)
  intro x hx hn
  apply no_seven hx
  intro i hi hi'
  by_contra hb
  exact hn i hi hi' ⟨by omega,hb⟩

/-- A guaranteed selection in each window of length d yields a guaranteed
rejection in each window of length ceiling(3d/2) by taking its floor image. -/
theorem stretch {d : ℤ} (hd : 2 ≤ d) (h2 : keep f 2)
    (h : ∀ x, 0 < x → ∃ t, x ≤ t ∧ t < x+d ∧ keep f t) :
    BoundedGaps (keep f) d ∧ BoundedGaps (reject f) ((3*d+1)/2) := by
  constructor
  · apply from_windows (fun _ => positive)
    intro x hx hn
    obtain ⟨t,ht,ht',hg⟩ := h x hx
    exact hn t ht ht' hg
  apply from_windows (fun _ h => h.1)
  intro x hx hn
  have take : ∀ t, x ≤ t → t < x+(3*d+1)/2 → keep f t := by
    intro t ha hb
    by_contra neg
    exact hn _ ha hb ⟨by omega,neg⟩
  by_cases low : x = 1
  · exact avoid (take 3 (by omega) (by omega)) (by omega) (by omega)
      (.inr (by rfl : F 2 = 3)) h2
  let a := (2*x+2)/3
  have ha : 1 < a ∧ 2*x ≤ 3*a ∧ 3*a ≤ 2*x+2 := by unfold a; omega
  obtain ⟨t,ht,ht',hg⟩ := h a (by omega)
  exact avoid (take (3*t/2) (by omega) (by omega)) (by omega : 0 < t) (by omega) (.inr rfl) hg

abbrev H := keep (fun x => 2*x+1)
abbrev J := keep (fun x => 3*x)

theorem safe_H (hx : 0 < x) (he : x%6 = 2) : H x := by
  by_contra hn
  obtain ⟨_,_,_,he',_⟩ := cause hx hn
  dsimp only [F] at he'
  omega

theorem A325520_A325521 :
    BoundedGaps H 6 ∧ BoundedGaps (reject (fun x => 2*x+1)) 9 := by
  apply stretch (d := 6) (by omega) (safe_H (by omega) (by omega))
  intro x hx
  let t := 6*((x+3)/6)+2
  have ht : x ≤ t ∧ t < x+6 ∧ t%6 = 2 := by unfold t; omega
  exact ⟨t,ht.1,ht.2.1,safe_H (by omega) ht.2.2⟩

theorem safe_J (hx : 0 < x) (he : x%3 = 2) : J x := by
  by_contra hn
  obtain ⟨_,_,_,he',_⟩ := cause hx hn
  dsimp only [F] at he'
  omega

theorem third_bounds :
    BoundedGaps J 3 ∧ BoundedGaps (reject (fun x => 3*x)) 5 := by
  apply stretch (d := 3) (by omega) (safe_J (by omega) (by omega))
  intro x hx
  let t := 3*(x/3)+2
  have ht : x ≤ t ∧ t < x+3 ∧ t%3 = 2 := by unfold t; omega
  exact ⟨t,ht.1,ht.2.1,safe_J (by omega) ht.2.2⟩

theorem A325522 : BoundedGaps J 3 := third_bounds.1

theorem A325523 :
    BoundedGaps (reject (fun x => 3*x)) 5 ∧
      ∀ x y, Adj (reject (fun x => 3*x)) x y → y-x ≠ 4 := by
  refine ⟨third_bounds.2,?_⟩
  rintro x y ⟨hx,hy,_,hn⟩ he
  have avoid2 : ∀ t, 0 < t → ¬ J t → t%3 ≠ 2 :=
    fun _ ht h hr => h (safe_J ht hr)
  have hx' := hx.1
  have hm := avoid2 x hx.1 hx.2
  have hm' := avoid2 y hy.1 hy.2
  let m := x/3
  have heq : x = 3*m := by unfold m; omega
  have hg : ∀ z, x < z → z < y → J z := by
    intro z hl hr
    by_contra hb
    exact hn z hl hr ⟨by omega,hb⟩
  have h1 : ¬ J (2*m+1) := avoid (hg (x+1) (by omega) (by omega)) (by omega) (by omega)
    (.inr (by unfold F; omega))
  have h2 : ¬ J (2*m+2) := avoid (hg (x+3) (by omega) (by omega)) (by omega) (by omega)
    (.inr (by unfold F; omega))
  have h3 : ¬ J (m+1) := avoid (hg (x+3) (by omega) (by omega)) (by omega) (by omega)
    (.inl (by omega))
  have := avoid2 _ (by omega) h1
  have := avoid2 _ (by omega) h2
  let t := (2*m+1)/3
  have he' : 2*m+1 = 3*t := by unfold t; omega
  have hw : m+1 = 3*(2*t-m-1)+2 := by omega
  exact h3 (safe_J (by omega) (by omega))

#print axioms least_rule
#print axioms triple
#print axioms descent
#print axioms A325518
#print axioms A325519
#print axioms A325520_A325521
#print axioms A325522
#print axioms A325523

end FloorDescent
end
