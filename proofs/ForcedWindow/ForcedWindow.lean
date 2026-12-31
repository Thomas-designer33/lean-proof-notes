/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Local rigidity for the simultaneous rules x+3y and 4x+4y.
  Every gap of three with even right endpoint forces an 18-bit window.
-/
module
public import ThreeGaps

@[expose] public section
namespace Gaps
open Pair Form
noncomputable section
namespace Window

abbrev SeqOK (a : Stream) := Good r13 r44 a
abbrev A (a : Stream) (x : ℕ) := InA a x
abbrev Sum (a : Stream) (x : ℕ) := Hit r11 a x
def Step (a : Stream) (t d : ℕ) :=
  ∃ i, 1 ≤ i ∧ a i+d=t ∧ a (i+1)=t
def Double (a : Stream) (m : ℕ) := ¬ A a (m-1) ∧ ¬ A a m

variable {a : Stream} {t d f i j m p x y z b : ℕ}

theorem gap3 (h : SeqOK a) (i : ℕ) : a (i+1) ≤ a i + 3 := by
  have q := two_large h (by norm_num [Rule.total,r13]) (by norm_num [Rule.total,r44]) i
  unfold gap at q
  omega

theorem Step.present (s : Step a t d) : A a t := by
  obtain ⟨i,_,_,e⟩ := s
  exact ⟨i+1,by omega,e⟩

theorem Step.unique (h : SeqOK a) (s : Step a t d) (r : Step a t f) : d=f := by
  obtain ⟨i,_,l,e⟩ := s
  obtain ⟨j,_,r,u⟩ := r
  have same := h.inc.injective (e.trans u.symm)
  have ij : i = j := by omega
  subst j
  omega

theorem Step.skip (s : Step a t d) (h : SeqOK a) (lo : t < x+d) (hi : x < t) :
    ¬ A a x := by
  obtain ⟨i,_,l,e⟩ := s
  rintro ⟨j,_,u⟩
  by_cases ij : j ≤ i
  · have := h.inc.monotone ij; omega
  · have := h.inc.monotone (show i+1 ≤ j by omega); omega

theorem consecutive (h : SeqOK a) (l : A a t) (r : A a (t+1)) : Step a (t+1) 1 := by
  obtain ⟨i,ii,l⟩ := l
  obtain ⟨j,_,r⟩ := r
  have lt : i < j := by
    by_contra bad
    have := h.inc.monotone (show j ≤ i by omega)
    omega
  have left := h.inc (show i < i+1 by omega)
  have right := h.inc.monotone (show i+1 ≤ j by omega)
  exact ⟨i,ii,by omega,by omega⟩

theorem Step.forbidden (s : Step a t d) (h : SeqOK a) (eq : x+d = 4*t) : ¬ A a x := by
  obtain ⟨i,ii,l,e⟩ := s
  apply Pair.forbidden h (.inl rfl)
  refine ⟨i,ii,?_⟩
  simp only [Rule.eval,r13,one_mul,e]
  omega

theorem Sum.forbidden (s : Sum a m) (h : SeqOK a) : ¬ A a (4*m) := by
  obtain ⟨i,ii,e⟩ := s
  rw [sum_eval rfl] at e
  apply Pair.forbidden h (.inr rfl)
  refine ⟨i,ii,?_⟩
  simp only [Rule.eval,r44]
  omega

theorem represent (h : SeqOK a) (pos : 1 ≤ x) (miss : ¬ A a x) :
    (∃ t d, Step a t d ∧ 1 ≤ d ∧ d ≤ 3 ∧ x+d=4*t) ∨
    (∃ m, Sum a m ∧ x=4*m) := by
  rcases (holes h pos).mp miss with ⟨i,ii,e⟩ | ⟨i,ii,e⟩
  · have diff := h.inc (show i < i+1 by omega)
    have up := gap3 h i
    simp only [Rule.eval,r13,one_mul] at e
    exact .inl ⟨a (i+1),a (i+1)-a i,⟨i,ii,by omega,rfl⟩,by omega,by omega,by omega⟩
  · simp only [Rule.eval,r44] at e
    exact .inr ⟨a i+a (i+1),⟨i,ii,sum_eval rfl _ i⟩,by omega⟩

theorem hole_ge (h : SeqOK a) (pos : 1 ≤ x) (miss : ¬ A a x) : 7 ≤ x := by
  rcases (holes h pos).mp miss with ⟨i,ii,e⟩ | ⟨i,ii,e⟩ <;>
    have u := h.index_le i <;> have v := h.index_le (i+1) <;>
    simp only [Rule.eval,r13,r44,one_mul] at e <;> omega

/-- Only ordinary sums scaled by four can hit a multiple of four. -/
theorem four (h : SeqOK a) (pos : 1 ≤ m) : ¬ A a (4*m) ↔ Sum a m := by
  refine ⟨?_,fun s => Sum.forbidden s h⟩
  intro bad
  rcases represent h (by omega) bad with ⟨t,d,_,l,r,e⟩ | ⟨t,s,e⟩
  · omega
  · rwa [show t=m by omega] at s

theorem off_four (h : SeqOK a) (pos : 1 ≤ x) (l : 1 ≤ d) (r : d ≤ 3)
    (eq : x+d=4*t) : ¬ A a x ↔ Step a t d := by
  refine ⟨?_,fun s => s.forbidden h eq⟩
  intro bad
  rcases represent h pos bad with ⟨u,f,s,fl,fr,e⟩ | ⟨u,_,e⟩
  · rwa [show u=t by omega,show f=d by omega] at s
  · omega

theorem Double.ge (s : Double a m) (h : SeqOK a) (pos : 2 ≤ m) : 8 ≤ m := by
  have := hole_ge h (by omega : 1 ≤ m-1) s.1
  omega

theorem Double.step (s : Double a m) (h : SeqOK a) (pos : 2 ≤ m) : Step a (m+1) 3 := by
  obtain ⟨i,l,r⟩ := bracket h (by omega : 1 ≤ m-1)
  have ne : a (i+1) ≠ m-1 := fun e => s.1 ⟨i+1,by omega,e⟩
  have ne' : a (i+1) ≠ m := fun e => s.2 ⟨i+1,by omega,e⟩
  have up := gap3 h i
  have ii : 1 ≤ i := by
    by_contra fail
    rw [show i=0 by omega] at r up
    rw [h.zero] at up
    have big := s.ge h pos
    omega
  exact ⟨i,ii,by omega,by omega⟩

theorem step_double (h : SeqOK a) (step : Step a (m+1) 3) (pos : 2 ≤ m) :
    Double a m :=
  ⟨step.skip h (by omega) (by omega),step.skip h (by omega) (by omega)⟩

/-- A neighbouring pair of holes has exactly one multiple of four.
    There is only one possible nonmultiple from each endpoint. -/
theorem split_double (h : SeqOK a) (pos : 2 ≤ m) (s : Double a m) :
    ∃ p, Sum a p ∧ ((m=4*p ∧ Step a p 1) ∨ (m=4*p+1 ∧ Step a (p+1) 3)) := by
  have l := represent h (by omega : 1 ≤ m-1) s.1
  have r := represent h (by omega : 1 ≤ m) s.2
  rcases l with ⟨t,d,step,dl,dh,eq⟩ | ⟨p,b,ep⟩
  · rcases r with ⟨u,f,step',fl,fh,e⟩ | ⟨p,b,ep⟩
    · have tu : t=u := by omega
      subst u
      have := Step.unique h step step'
      omega
    · exact ⟨p,b,.inl ⟨ep,by rwa [show t=p by omega,show d=1 by omega] at step⟩⟩
  · have g := (off_four h (by omega : 1 ≤ m) (by omega : 1 ≤ 3) le_rfl
      (show m+3=4*(p+1) by omega)).mp s.2
    exact ⟨p,b,.inr ⟨by omega,g⟩⟩

/-- Two adjacent sums are separated by at least two. -/
theorem sum_spacing (h : SeqOK a) (l : Sum a x) (r : Sum a y) (lt : x < y) :
    x+2 ≤ y := by
  obtain ⟨i,ii,e⟩ := l
  obtain ⟨j,jj,f⟩ := r
  exact Pair.distance h (p := r11) (n := i+j+1)
    ⟨i,ii,by omega,e⟩ ⟨j,jj,by omega,f⟩ lt

theorem sum_pos (h : SeqOK a) (s : Sum a p) : 3 ≤ p := by
  obtain ⟨i,ii,e⟩ := s
  rw [sum_eval rfl] at e
  have := h.index_le i
  have t := h.index_le (i+1)
  omega

theorem even_sum (h : SeqOK a) (s : Sum a (2*p)) : Step a (p+1) 2 := by
  obtain ⟨i,ii,e⟩ := s
  rw [sum_eval rfl] at e
  have := gap3 h i
  have lt := h.inc (show i < i+1 by omega)
  exact ⟨i,ii,by omega,by omega⟩

theorem Double.next_two (s : Double a m) (h : SeqOK a) (pos : 2 ≤ m) :
    A a (m+2) := by
  by_contra miss
  obtain ⟨p,_,shape⟩ := split_double h pos s
  rcases shape with ⟨e,one⟩ | ⟨e,three⟩
  · have bad := (off_four h (by omega : 1 ≤ m+2) (by omega : 1 ≤ 2)
      (by omega) (show m+2+2=4*(p+1) by omega)).mp miss
    exact bad.skip h (x := p) (by omega) (by omega) one.present
  · have bad := (off_four h (by omega : 1 ≤ m+2) (by omega : 1 ≤ 1)
      (by omega) (show m+2+1=4*(p+1) by omega)).mp miss
    have := Step.unique h three bad
    omega

/-- If p ends a pair of holes and is an adjacent sum, its summands
    differ by at most two. A larger difference would force two
    different gaps ending at the same earlier term. -/
theorem short_preimage (h : SeqOK a) (s : Double a p) (ii : 1 ≤ i)
    (e : a i + a (i+1) = p) : a (i+1) ≤ a i+2 := by
  have ai := h.index_le i
  have step := h.inc (show i < i+1 by omega)
  have prev := gap3 h i
  by_contra big
  obtain ⟨r,sr,shape⟩ := split_double h (by omega : 2 ≤ p) s
  have rp := sum_pos h sr
  have id : p=4*r+1 := by rcases shape with z | z <;> omega
  have d : Double a (2*r+1) := by
    have b : Step a (2*r+1+1) 3 := ⟨i,ii,by omega,by omega⟩
    exact step_double h b (by omega)
  obtain ⟨q,_,s'⟩ := split_double h (by omega : 2 ≤ 2*r+1) d
  rcases s' with ⟨eq,_⟩ | ⟨eq,x⟩
  · omega
  · rw [show r=2*q by omega] at sr
    have := Step.unique h (even_sum h sr) x
    omega

theorem consecutive_sums (h : SeqOK a)
    (l : Sum a x) (r : Sum a (x+2)) :
    ∃ i, 1 ≤ i ∧ a (i+1) = a i+1 ∧ a (i+2) = a i+2 ∧ x = 2*a i+1 := by
  obtain ⟨i,ii,ei⟩ := l
  obtain ⟨j,_,ej⟩ := r
  rw [sum_eval (f := r11) rfl] at ei ej
  have le : i < j := by
    by_contra fail
    have t := h.inc.monotone (show j ≤ i by omega)
    have u := h.inc.monotone (show j+1 ≤ i+1 by omega)
    omega
  have l₁ := h.inc (show i < i+1 by omega)
  have l₂ := h.inc (show i+1 < i+2 by omega)
  have m := h.inc.monotone (show i+1 ≤ j by omega)
  have q := h.inc.monotone (show i+2 ≤ j+1 by omega)
  exact ⟨i,ii,by omega,by omega,by omega⟩

theorem not_two_more (h : SeqOK a) (d : Double a m) (s : Sum a m) :
    ¬ Sum a (m+2) := by
  intro r
  have big := sum_pos h s
  obtain ⟨p,sp,shape⟩ := split_double h (by omega : 2 ≤ m) d
  have pp := sum_pos h sp
  obtain ⟨t,tt,_,two,odd⟩ := consecutive_sums h s r
  rcases shape with ⟨id,_⟩ | ⟨id,b⟩
  · omega
  · have dp := step_double h b (by omega)
    obtain ⟨k,kk,e⟩ := sp
    rw [sum_eval rfl] at e
    have short := short_preimage h dp kk e
    have lo := h.inc (show k < k+1 by omega)
    let w := a k + 3*a (k+1)
    have blocked : ¬ A a w :=
      Pair.forbidden h (.inl rfl) ⟨k,kk,by simp [Rule.eval,r13,w]⟩
    have bounds : a t ≤ w ∧ w ≤ a (t+2) := by unfold w; omega
    let u := t + (w-a t)
    have le := h.spacing (show t ≤ u by unfold u; omega)
    have ge := h.spacing (show u ≤ t+2 by unfold u; omega)
    refine blocked ⟨u,by unfold u; omega,?_⟩
    unfold u at *
    omega


/-- The even endpoint of a gap of three is 4m+2. Its two preceding
    omissions encode a sum m and an earlier pair of holes ending at m. -/
theorem descend (h : SeqOK a) (even : 2 ∣ b) (endpt : Step a b 3) :
    ∃ m, b=4*m+2 ∧ Double a m ∧ Sum a m := by
  have big : 4 ≤ b := by
    obtain ⟨i,ii,l,_⟩ := endpt
    have := h.index_le i
    omega
  obtain ⟨k,rfl⟩ := even
  have d : Double a (2*k-1) :=
    ⟨endpt.skip h (by omega) (by omega),endpt.skip h (by omega) (by omega)⟩
  obtain ⟨m,s,shape⟩ := split_double h (by omega : 2 ≤ 2*k-1) d
  have ep := sum_pos h s
  rcases shape with ⟨p,_⟩ | ⟨p,e⟩
  · omega
  · exact ⟨m,by omega,step_double h e (by omega),s⟩

theorem ascend (h : SeqOK a) (d : Double a m) (s : Sum a m) :
    Step a (4*m+2) 3 := by
  have pos := sum_pos h s
  have next := d.step h (by omega)
  have bad : Double a (4*m+1) := by
    refine ⟨?_,next.forbidden h (by omega)⟩
    rw [Nat.add_sub_cancel]
    exact Sum.forbidden s h
  exact bad.step h (by omega)

theorem characterization (h : SeqOK a) (even : 2 ∣ b) :
    Step a b 3 ↔ ∃ m, b=4*m+2 ∧ Double a m ∧ Sum a m := by
  refine ⟨descend h even,?_⟩
  rintro ⟨m,rfl,d,s⟩
  exact ascend h d s

/-- The only forbidden values in this whole interval are the indicated
    three. No enumeration of window contents is used. -/
theorem local_rule (h : SeqOK a) (d : Double a m) (s : Sum a m)
    (l : 4*m ≤ x+7) (r : x ≤ 4*m+10) :
    ¬ A a x ↔ x=4*m ∨ x=4*m+1 ∨ x=4*m+7 := by
  have pos := sum_pos h s
  have gap := d.step h (by omega)
  have next := d.next_two h (by omega)
  have one := consecutive h gap.present next
  constructor
  · intro miss
    rcases represent h (by omega) miss with ⟨t,f,step,fl,fh,eq⟩ | ⟨t,sum,eq⟩
    · have lower : m < t := by
        by_contra fail
        have absent : ¬ A a t := by
          by_cases tm : t=m
          · rw [tm]; exact d.2
          · rw [show t=m-1 by omega]; exact d.1
        exact absent step.present
      have upper : t ≤ m+2 := by
        by_contra fail
        exact step.skip h (x := m+2) (by omega) (by omega) next
      by_cases g : t=m+1
      · subst t
        have := Step.unique h step gap
        omega
      · rw [show t=m+2 by omega] at step
        have := Step.unique h step one
        omega
    · have ml : m ≤ t := by
        by_contra fail
        have := sum_spacing h sum s (by omega)
        omega
      by_cases mt : m=t
      · omega
      have := sum_spacing h s sum (by omega)
      rw [show t=m+2 by omega] at sum
      exact False.elim (not_two_more h d s sum)
  · rintro (e | e | e)
    · rw [e]; exact Sum.forbidden s h
    · exact gap.forbidden h (by omega)
    · exact one.forbidden h (by omega)

/-- On [b-9,b+8], all positive integers except b-2, b-1 and b+5 are selected. -/
theorem forced_window (h : SeqOK a) (even : 2 ∣ b) (endpt : Step a b 3) :
    b%4=2 ∧ 9 ≤ b ∧
      ∀ x, b-9 ≤ x → x ≤ b+8 → (A a x ↔ x ≠ b-2 ∧ x ≠ b-1 ∧ x ≠ b+5) := by
  obtain ⟨m,eq,d,s⟩ := descend h even endpt
  have pos := sum_pos h s
  refine ⟨by omega,by omega,?_⟩
  intro x l r
  have t := local_rule h d s (x := x) (by omega) (by omega)
  constructor
  · intro yes
    have bad : ¬ (x=4*m ∨ x=4*m+1 ∨ x=4*m+7) := fun u => t.mpr u yes
    omega
  · intro good
    by_contra fail
    have := t.mp fail
    omega

theorem for_sequence (h : SeqOK a) (ii : 1 ≤ i)
    (even : 2 ∣ a (i+1)) (g : gap a i = 3) :
    let b := a (i+1)
    b%4=2 ∧ 9 ≤ b ∧
      ∀ x, b-9 ≤ x → x ≤ b+8 → (A a x ↔ x ≠ b-2 ∧ x ≠ b-1 ∧ x ≠ b+5) := by
  unfold gap at g
  exact forced_window h even ⟨i,ii,by omega,rfl⟩

theorem generated (i : ℕ) (ii : 1 ≤ i) :
    let a := (duo r13 r44).generate
    let b := a (i+1)
    2 ∣ b → gap a i = 3 → b%4=2 ∧ 9 ≤ b ∧
      ∀ x, b-9 ≤ x → x ≤ b+8 → (A a x ↔ x ≠ b-2 ∧ x ≠ b-1 ∧ x ≠ b+5) :=
  for_sequence (Pair.infinite _ _) ii

theorem Step.to_sum (s : Step a t d) (eq : x+d = 2*t) : Sum a x := by
  obtain ⟨i,ii,l,r⟩ := s
  refine ⟨i,ii,?_⟩
  rw [sum_eval rfl]
  omega

theorem two_step (h : SeqOK a) (pos : 1 ≤ t) (left : A a (t-1))
    (miss : ¬ A a t) (right : A a (t+1)) : Step a (t+1) 2 := by
  obtain ⟨i,ii,l⟩ := left
  obtain ⟨j,_,r⟩ := right
  have lt : i < j := by
    by_contra fail
    have := h.inc.monotone (show j ≤ i by omega)
    omega
  have low := h.inc (show i < i+1 by omega)
  have top := h.inc.monotone (show i+1 ≤ j by omega)
  have ne : a (i+1) ≠ t := fun e => miss ⟨i+1,by omega,e⟩
  exact ⟨i,ii,by omega,by omega⟩

theorem odd_block (h : SeqOK a) (left : A a t) (right : ¬ A a (t+1)) :
    ¬ Sum a (2*t+1) := by
  rintro ⟨i,ii,eq⟩
  rw [sum_eval rfl] at eq
  have lt := h.inc (show i < i+1 by omega)
  have inside : a i = t := by
    obtain ⟨j,_,e⟩ := left
    by_cases ij : j ≤ i
    · have := h.inc.monotone ij; omega
    · have := h.inc.monotone (show i+1 ≤ j by omega); omega
  exact right ⟨i+1,by omega,by omega⟩

/-- The construction only needs two selected neighbouring pairs and
    a value which is not an adjacent sum. -/
structure Seed (a : Stream) (u : ℕ) : Prop where
  pos : 2 ≤ u
  first : Step a u 1
  second : Step a (2*u) 1
  free : ¬ Sum a u

theorem seed_two (h : SeqOK a) : Seed a 2 := by
  have early (x : ℕ) (lo : 1 ≤ x) (hi : x ≤ 6) : A a x := by
    by_contra miss
    have := hole_ge h lo miss
    omega
  have first := consecutive h (early 1 (by omega) (by omega)) (early 2 (by omega) (by omega))
  have second := consecutive h (early 3 (by omega) (by omega)) (early 4 (by omega) (by omega))
  exact ⟨by omega, first, second, fun s => by have := sum_pos h s; omega⟩

theorem Seed.grow (h : SeqOK a) {u : ℕ} (seed : Seed a u) :
    Step a (128*u-30) 3 ∧ Seed a (32*u-6) := by
  let r := 4*u-1
  let m := 8*r
  have up := seed.pos
  have rp : 7 ≤ r := by unfold r; omega
  have mp : 2 ≤ m := by unfold m; omega
  have miss : ¬ A a r := seed.first.forbidden h (by unfold r; omega)
  have sr : Sum a r := seed.second.to_sum (by unfold r; omega)
  have before : A a (r-1) := by
    by_contra fail
    have z := (off_four h (by omega : 1 ≤ r-1) (by omega : 1 ≤ 2) (by omega)
      (show r-1+2=4*u by unfold r; omega)).mp fail
    have := Step.unique h seed.first z
    omega
  have after : A a (r+1) := by
    by_contra fail
    rw [show r+1=4*u by unfold r; omega] at fail
    exact seed.free ((four h (by omega : 1 ≤ u)).mp fail)
  have st := two_step h (by omega : 1 ≤ r) before miss after
  have s₂ : Sum a (2*r) := st.to_sum (by omega)
  have keep (x : ℕ) (lo : 2*r-1 ≤ x) (hi : x ≤ 2*r) : A a x := by
    by_contra fail
    have eq : x+(4*(2*u)-x)=4*(2*u) := by unfold r at *; omega
    have l : 2 ≤ 4*(2*u)-x := by unfold r at *; omega
    have b : 4*(2*u)-x ≤ 3 := by unfold r at *; omega
    have f := (off_four h (by omega : 1 ≤ x) (by omega : 1 ≤ 4*(2*u)-x) b eq).mp fail
    have := Step.unique h seed.second f
    omega
  have ban : ¬ A a (2*r+1) := seed.second.forbidden h (by unfold r; omega)
  have pair : Step a (2*r) 1 := by
    have k := consecutive h (keep (2*r-1) le_rfl (by omega))
      (keep (2*r-1+1) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*r)] at k
  have d : Double a m := by
    exact ⟨pair.forbidden h (by unfold m; omega),
      by rw [show m=4*(2*r) by unfold m; omega]; exact Sum.forbidden s₂ h⟩
  have m₁ : A a (4*r-1) := by
    by_contra fail
    exact miss ((off_four h (by omega : 1 ≤ 4*r-1) le_rfl (by omega)
      (show 4*r-1+1=4*r by omega)).mp fail).present
  have m₂ : A a (4*r+1) := by
    by_contra fail
    have z := (off_four h (by omega : 1 ≤ 4*r+1) (by omega : 1 ≤ 3) le_rfl
      (show 4*r+1+3=4*(r+1) by omega)).mp fail
    have := Step.unique h st z
    omega
  have sm : Sum a m :=
    (two_step h (by omega : 1 ≤ 4*r) m₁ (Sum.forbidden sr h) m₂).to_sum
      (by unfold m; omega)
  have endpoint := ascend h d sm
  have next₁ := consecutive h (d.step h mp).present (d.next_two h mp)
  have left : A a (2*m+3) := by
    by_contra fail
    have f := (off_four h (by omega : 1 ≤ 2*m+3) le_rfl (by omega)
      (show 2*m+3+1 = 4*(4*r+1) by unfold m; omega)).mp fail
    obtain ⟨i,ii,e,_⟩ := f
    exact Sum.forbidden sr h ⟨i,ii,by omega⟩
  have right : A a (2*m+4) := by
    by_contra fail
    rw [show 2*m+4=4*(4*r+1) by unfold m; omega] at fail
    have t := (four h (by omega : 1 ≤ 4*r+1)).mp fail
    rw [show 4*r+1=2*(2*r)+1 by omega] at t
    exact odd_block h (keep (2*r) (by omega) le_rfl) ban t
  have next₂ := consecutive h left right
  rw [show 128*u-30=4*m+2 by unfold m r; omega,
    show 32*u-6=m+2 by unfold m r; omega]
  exact ⟨endpoint,by
    refine ⟨by omega,next₁,?_,not_two_more h d sm⟩
    rw [show 2*(m+2)=2*m+3+1 by omega]
    exact next₂⟩

def witness : ℕ → ℕ
  | 0 => 226
  | k+1 => 32*witness k+162

theorem witness_data (h : SeqOK a) (k : ℕ) :
    ∃ u, Seed a u ∧ witness k + 30 = 128*u := by
  induction k with
  | zero => exact ⟨2,seed_two h,rfl⟩
  | succ k ih =>
    obtain ⟨u,s,e⟩ := ih
    refine ⟨32*u-6,(Seed.grow h s).2,?_⟩
    have := s.pos
    rw [witness]
    omega

theorem witness_occurs (h : SeqOK a) (k : ℕ) :
    2 ∣ witness k ∧ Step a (witness k) 3 := by
  obtain ⟨u,s,e⟩ := witness_data h k
  have t := (Seed.grow h s).1
  rw [show 128*u-30=witness k by omega] at t
  exact ⟨by omega,t⟩

theorem unbounded_occurrences (h : SeqOK a) (N : ℕ) :
    ∃ b, N < b ∧ 2 ∣ b ∧ Step a b 3 := by
  refine ⟨witness N,?_,witness_occurs h N⟩
  clear h
  induction N with
  | zero => rw [witness]; omega
  | succ N ih => rw [witness]; omega

theorem generated_infinite (N : ℕ) :
    ∃ b, N < b ∧ 2 ∣ b ∧ Step (duo r13 r44).generate b 3 :=
  unbounded_occurrences (Pair.infinite _ _) N

end Window

#print axioms Window.split_double
#print axioms Window.short_preimage
#print axioms Window.not_two_more
#print axioms Window.characterization
#print axioms Window.local_rule
#print axioms Window.forced_window
#print axioms Window.generated
#print axioms Window.witness_occurs
#print axioms Window.generated_infinite

end
end Gaps
