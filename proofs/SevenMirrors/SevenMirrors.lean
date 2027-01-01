/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A308918. Seven-digit palindromes in consecutive bases.
  All but a linear number of choices of the first and third digits
  produce exactly one double palindrome.
-/
module
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section
namespace SevenMirrors
open Filter
open scoped Topology

structure Word where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def valid (n : ℤ) (p : Word) : Prop :=
  1 ≤ p.a ∧ p.a < n ∧ 0 ≤ p.b ∧ p.b < n ∧
  0 ≤ p.c ∧ p.c < n ∧ 0 ≤ p.d ∧ p.d < n

def value (n : ℤ) (p : Word) :=
  p.a*(n^6+1) + p.b*(n^5+n) + p.c*(n^4+n^2) + p.d*n^3
def sum7 (p : Word) := 2*(p.a+p.b+p.c)+p.d
def value6 (b a c d : ℤ) := a*(b^5+1) + c*(b^4+b) + d*(b^3+b^2)

structure Match where
  x : Word
  y : Word

def sols (n : ℤ) := {w : Match | valid n w.x ∧ valid (n+1) w.y ∧
  value n w.x = value (n+1) w.y}

abbrev Key := ℤ × ℤ
def key (w : Match) : Key := (w.x.a,w.x.c)
def box (n : ℤ) : Set Key := Set.Ico 0 n ×ˢ Set.Ico 0 n

def wide (n z : ℤ) := 256 ≤ z ∧ z+256 ≤ n
def good (n : ℤ) := {p : Key | wide n p.1 ∧ wide n p.2 ∧
    wide n ((3*p.1)%n) ∧ wide n ((5*p.1-2*p.2)%n)}

/-- j and k are the signed quotients of 3a and 5a-2c, respectively. -/
def build (n a c j k : ℤ) : Match :=
  let u := 2*j+2-k
  let r := 3*a-n*j
  let t := 5*a-2*c-n*k
  ⟨⟨a,r+u,c,n-t+2*j-3*u+4⟩,
   ⟨a-2*j-1,n-r+u+7*j+1,c+5-11*j-7*u,t-10+12*j+12*u⟩⟩

theorem polynomial (n a c j k : ℤ) :
    value n (build n a c j k).x = value (n+1) (build n a c j k).y := by
  unfold value build
  dsimp
  ring

def make (n : ℤ) (p : Key) := build n p.1 p.2 (3*p.1/n) ((5*p.1-2*p.2)/n)

theorem make_key (n : ℤ) (p : Key) : key (make n p) = p := rfl

variable {n : ℤ}

theorem div_bounds (hn : 0 < n) {z l u : ℤ} (hl : l*n ≤ z) (hu : z < u*n) :
    l ≤ z/n ∧ z/n < u := ⟨(Int.le_ediv_iff_mul_le hn).mpr hl,(Int.ediv_lt_iff_lt_mul hn).mpr hu⟩

def interior (n : ℤ) (w : Match) : Prop :=
  8 ≤ w.x.b ∧ w.x.b+8 ≤ n ∧ 8 ≤ w.y.b ∧ w.y.b+8 ≤ n ∧
  40 ≤ w.y.c ∧ w.y.c+40 ≤ n ∧ 100 ≤ w.y.d ∧ w.y.d+100 ≤ n

theorem complete {p : Key} (h : p ∈ good n) :
    make n p ∈ sols n ∧ interior n (make n p) := by
  obtain ⟨a,c⟩ := p
  change wide n a ∧ wide n c ∧ wide n ((3*a)%n) ∧ wide n ((5*a-2*c)%n) at h
  unfold wide at h
  have hn : 0 < n := by omega
  have hj := div_bounds (z:=3*a) (l:=0) (u:=3) hn (by linarith) (by linarith)
  have hk := div_bounds (z:=5*a-2*c) (l:=-2) (u:=5) hn (by linarith) (by linarith)
  rw [Int.emod_def,Int.emod_def] at h
  refine ⟨⟨?_,?_,polynomial ..⟩,?_⟩ <;>
    simp only [make,build,valid,interior] <;> omega


/-- Recover the carry in the two low places from a polynomial equality.
The second word need not have seven digits here. -/
theorem carry {a b s t r : ℤ} (hn : 0 < n) (ha : 1 ≤ a) (ha' : a < n)
    (hs : 0 ≤ s) (hs' : s ≤ 7*n) (e : a+n*b = s+n*t+n^2*r) :
    ∃ u, 0 ≤ u ∧ u ≤ 6 ∧ s = a+n*u ∧ b = t+u+n*r := by
  let u := b-t-n*r
  have hx : s = a+n*u := by unfold u; linarith only [e]
  have hd : s/n = u := ((Int.ediv_emod_unique hn).2
    ⟨hx.symm,show 0 ≤ a by omega,ha'⟩).1
  have ht : s-n*u = a := by linarith only [hx]
  have hl : 0 ≤ u := hd ▸ (Int.ediv_nonneg hs hn.le)
  have hu : u ≤ 6 := by
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_left (show 7 ≤ u by omega) hn.le
    linarith
  exact ⟨u,hl,hu,hx,by unfold u; ring⟩

def part2 (n : ℤ) (x : Word) := x.c+n*x.d+n^2*x.c+n^3*x.b+n^4*x.a

def rest7 (n : ℤ) (y : Word) :=
  (15*y.a+10*y.b+7*y.c+3*y.d) + n*(20*y.a+10*y.b+4*y.c+y.d) +
    n^2*(15*y.a+5*y.b+y.c) + n^3*(6*y.a+y.b) + n^4*y.a

theorem low (hn : 0 < n) {w : Match} (h : w ∈ sols n) :
    ∃ u, 0 ≤ u ∧ u ≤ 6 ∧ sum7 w.y = w.x.a+n*u ∧
      w.x.b = (3*w.x.a+u)%n := by
  obtain ⟨hx,hy,he⟩ := h
  let r := rest7 n w.y - part2 n w.x
  have h1 : w.x.a+n*w.x.b = sum7 w.y+n*(3*sum7 w.y)+n^2*r := by
    unfold r rest7 part2 sum7
    unfold value at he
    linarith only [he]
  unfold valid at hx hy
  obtain ⟨u,hu,hu',he',hb⟩ := carry hn hx.1 hx.2.1 (by unfold sum7; omega)
    (by unfold sum7; omega) h1
  refine ⟨u,hu,hu',he',?_⟩
  symm
  apply ((Int.ediv_emod_unique (q:=-3*u-r) hn).mpr ?_).2
  rw [he'] at hb
  exact ⟨by linarith only [hb],by omega,by omega⟩

def top (n : ℤ) (p : Word) := n*(n*p.a+p.b)+p.c

theorem front (hn : 0 < n) {p : Word} (hp : valid n p) :
    top n p*n^4 ≤ value n p ∧ value n p < (top n p+1)*n^4 := by
  have add {x z m : ℤ} (hx : 0 ≤ x) (hu : x < n) (hz : 0 ≤ z ∧ z < m) :
      0 ≤ x+n*z ∧ x+n*z < n*m := by
    refine ⟨add_nonneg hx (mul_nonneg hn.le hz.1),?_⟩
    have := mul_le_mul_of_nonneg_left (show z+1 ≤ m by omega) hn.le
    linarith
  obtain ⟨ha,ha',hb,hb',hc,hc',hd,hd'⟩ := hp
  have hh := add (show 0 ≤ p.a by omega) ha' (add hb hb' (add hc hc' (And.intro hd hd')))
  unfold top value
  constructor <;> linarith only [hh.1,hh.2]

theorem split_pos {a b c d : ℤ} (hn : 0 < n)
    (hb : 0 ≤ b) (hb' : b < n) (hd : 0 ≤ d) (hd' : d < n)
    (he : n*a+b = n*c+d) : a = c ∧ b = d := by
  have h1 := (Int.ediv_emod_unique (a:=n*a+b) (q:=a) (r:=b) hn).2 ⟨by ring,hb,hb'⟩
  have h2 := (Int.ediv_emod_unique (a:=n*a+b) (q:=c) (r:=d) hn).2
    ⟨by rw [he]; ring,hd,hd'⟩
  exact ⟨h1.1.symm.trans h2.1,h1.2.symm.trans h2.2⟩

theorem same_top (hn : 0 < n) {p q : Word} (hp : valid n p) (hq : valid n q)
    (he : top n p = top n q) : p.a = q.a ∧ p.b = q.b ∧ p.c = q.c := by
  unfold valid at hp hq
  obtain ⟨h,hc⟩ := split_pos hn (b:=p.c) (d:=q.c) (by omega) (by omega) (by omega)
    (by omega) (show n*(n*p.a+p.b)+p.c = n*(n*q.a+q.b)+q.c from he)
  obtain ⟨ha,hb⟩ := split_pos hn (by omega) (by omega) (by omega) (by omega) h
  exact ⟨ha,hb,hc⟩

theorem unique (hn : 0 < n) {p q : Word} (hp : valid n p) (hq : valid n q)
    (he : value n p = value n q) : p = q := by
  have h1 := front hn hp
  have h2 := front hn hq
  have ht : top n p = top n q := by
    apply le_antisymm
    · by_contra! hl
      have := mul_le_mul_of_nonneg_right (show top n q+1 ≤ top n p by omega)
        (show 0 ≤ n^4 by positivity)
      linarith
    · by_contra! hl
      have := mul_le_mul_of_nonneg_right (show top n p+1 ≤ top n q by omega)
        (show 0 ≤ n^4 by positivity)
      linarith
  obtain ⟨ha,hb,hc⟩ := same_top hn hp hq ht
  have hd : p.d = q.d := by
    unfold value at he
    rw [ha,hb,hc] at he
    exact mul_right_cancel₀ (show n^3 ≠ 0 by positivity) (add_left_cancel he)
  cases p
  cases q
  simp_all only [and_self]

variable {w v : Match}

/-- If only the second and middle digits of x vary, the change in the
first three digits of y is determined up to a bounded error. -/
theorem near (hn : 0 < n) (hw : w ∈ sols n) (hv : v ∈ sols n)
    (he : key v = key w) {q c : ℤ} (hb : v.x.b = w.x.b+q) (hc : 0 ≤ c) (hq : -c ≤ q) :
    top (n+1) v.y ≤ top (n+1) w.y + q*(n+1) + (5*c+1) := by
  obtain ⟨hwx,hwy,ew⟩ := hw
  obtain ⟨hvx,hvy,ev⟩ := hv
  obtain ⟨ha,hd⟩ := Prod.mk.inj he
  have hd' : v.x.d-w.x.d ≤ n := by unfold valid at hwx hvx; omega
  have hdiff : value (n+1) v.y - value (n+1) w.y =
      q*(n^5+n) + (v.x.d-w.x.d)*n^3 := by
    rw [← ev,← ew]
    unfold value
    rw [ha,hb,hd]
    ring
  have ht : 0 ≤ (n+1)^5-(n^5+n) := by
    rw [show (n+1)^5-(n^5+n) = 5*n^4+10*n^3+10*n^2+4*n+1 by ring]
    positivity
  have hu : (n+1)^5-(n^5+n) ≤ 5*(n+1)^4 := by
    apply sub_nonneg.mp
    rw [show 5*(n+1)^4-((n+1)^5-(n^5+n)) = 10*n^3+20*n^2+16*n+4 by ring]
    positivity
  have hl := (front (by omega : 0 < n+1) hvy).1
  have hr := (front (by omega : 0 < n+1) hwy).2
  have hr' : n^4 ≤ (n+1)^4 := by gcongr; omega
  by_contra! bad
  have bad' := mul_le_mul_of_nonneg_right
    (show top (n+1) w.y + q*(n+1) + (5*c+1) + 1 ≤ top (n+1) v.y by omega)
    (show (0:ℤ) ≤ (n+1)^4 by positivity)
  linarith only [bad',hdiff,hl,hr,hr',mul_le_mul_of_nonneg_right hq ht,
    mul_le_mul_of_nonneg_left hu hc,mul_le_mul_of_nonneg_right hd' (show 0 ≤ n^3 by positivity)]

theorem eq_of_data (hn : 0 < n) (hw : w ∈ sols n) (hv : v ∈ sols n)
    (he : top (n+1) w.y = top (n+1) v.y) (hs : sum7 w.y = sum7 v.y) : w = v := by
  obtain ⟨ha,hb,hc⟩ := same_top (by omega) hw.2.1 hv.2.1 he
  have hd : w.y.d = v.y.d := by unfold sum7 at hs; omega
  have hy : w.y = v.y := by
    cases hy1 : w.y
    cases hy2 : v.y
    rw [hy1,hy2] at ha hb hc hd
    rw [Word.mk.injEq]
    exact ⟨ha,hb,hc,hd⟩
  have hx := unique hn hw.1 hv.1
    (by rw [hw.2.2,hv.2.2,hy] : value n w.x = value n v.x)
  cases w
  cases v
  exact congrArg₂ Match.mk hx hy

/-- At most fourteen solutions for a fixed key, including boundary digits. -/
def tag (n : ℤ) (w : Match) := (sum7 w.y/n,top (n+1) w.y%2)

theorem tag_eq (hn : 0 < n) (hw : w ∈ sols n) (hv : v ∈ sols n)
    (he : key w = key v) (ht : tag n w = tag n v) : w = v := by
  obtain ⟨u,_,_,hs,hb⟩ := low hn hw
  obtain ⟨u',_,_,hs',hb'⟩ := low hn hv
  obtain ⟨ha,_⟩ := Prod.mk.inj he
  obtain ⟨hi,hj⟩ := Prod.mk.inj ht
  have eq : u = u' := by
    have hw' := hw.1
    have hv' := hv.1
    unfold valid at hw' hv'
    have hl := ((Int.ediv_emod_unique hn).mpr ⟨hs.symm,by omega,by omega⟩).1
    have hr := ((Int.ediv_emod_unique hn).mpr ⟨hs'.symm,by omega,by omega⟩).1
    exact hl.symm.trans (hi.trans hr)
  subst u'
  rw [ha] at hs hb
  have h1 := near hn hw hv he.symm (q:=0) (c:=0) (by omega) le_rfl (by omega)
  have h2 := near hn hv hw he (q:=0) (c:=0) (by omega) le_rfl (by omega)
  exact eq_of_data hn hw hv (by omega) (by omega)

theorem small_multiple {m z : ℤ} (hm : 0 < m) (h1 : -m < z*m) (h2 : z*m < m) :
    z = 0 := by
  rcases lt_trichotomy z 0 with h|h|h
  · have := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) hm.le
    linarith
  · exact h
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) hm.le
    linarith

theorem unique_middle (hn : 0 < n) (hw : w ∈ sols n) (hv : v ∈ sols n)
    (he : key v = key w) (hb : v.x.b = w.x.b)
    (ha : v.y.a = w.y.a) (hb' : v.y.b = w.y.b) (hs : sum7 v.y = sum7 w.y) :
    v = w := by
  obtain ⟨hx,hc⟩ := Prod.mk.inj he
  have hd : v.y.d = w.y.d - 2*(v.y.c-w.y.c) := by unfold sum7 at hs; omega
  have hh : (v.y.c-w.y.c)*(n+1)^2 = (v.x.d-w.x.d)*n := by
    apply mul_right_cancel₀ (show n^2 ≠ 0 by positivity)
    have ev := hv.2.2
    have ew := hw.2.2
    unfold value at ev ew
    rw [hx,hc,hb,ha,hb',hd] at ev
    linarith only [ev,ew]
  have hg := hw.1
  have hk := hv.1
  unfold valid at hg hk
  have h1 := mul_le_mul_of_nonneg_right (show -n ≤ v.x.d-w.x.d by omega) hn.le
  have h2 := mul_le_mul_of_nonneg_right (show v.x.d-w.x.d ≤ n by omega) hn.le
  have ce : v.y.c-w.y.c = 0 := small_multiple (m:=(n+1)^2) (by positivity)
    (by linarith only [hh,h1,hn]) (by linarith only [hh,h2,hn])
  exact eq_of_data hn hv hw (by rw [top,top,ha,hb',sub_eq_zero.mp ce]) hs

/-- Away from the four boundary strips the first and third digits
determine the entire double palindrome. -/
theorem rigidity (hn : 0 < n) (hw : w ∈ sols n) (hv : v ∈ sols n)
    (he : key v = key w) (hi : interior n w) : v = w := by
  obtain ⟨u,hu,hu',hs,hb⟩ := low hn hw
  obtain ⟨t,ht,ht',hs',hb'⟩ := low hn hv
  obtain ⟨hx,_⟩ := Prod.mk.inj he
  rw [hx] at hs' hb'
  let q := t-u
  unfold interior at hi
  have hq : -6 ≤ q ∧ q ≤ 6 := by unfold q; omega
  have hbq : v.x.b = w.x.b+q := by
    rw [hb']
    apply ((Int.ediv_emod_unique (q:=(3*w.x.a+u)/n) hn).mpr ?_).2
    refine ⟨?_,by omega,by omega⟩
    unfold q
    rw [hb]
    linarith only [Int.emod_add_mul_ediv (3*w.x.a+u) n]
  let e := top (n+1) v.y - top (n+1) w.y - q*(n+1)
  have hee : -31 ≤ e ∧ e ≤ 31 := by
    have h1 := near hn hw hv he hbq (show (0:ℤ) ≤ 6 by omega) hq.1
    have h2 := near hn hv hw he.symm (q:=-q) (c:=6) (by omega) (by omega) (by omega)
    unfold e
    rw [neg_mul] at h2
    omega
  have hty : top (n+1) v.y = (n+1)*((n+1)*w.y.a+(w.y.b+q))+(w.y.c+e) := by
    unfold e top
    ring
  have hp : 0 < n+1 := by omega
  have hvg := hv.2.1
  unfold valid at hvg
  unfold top at hty
  obtain ⟨hh,hc⟩ := split_pos hp (by omega) (by omega) (by omega) (by omega) hty
  obtain ⟨ha,hy⟩ := split_pos hp (by omega) (by omega) (by omega) (by omega) hh
  have hsum : sum7 v.y - sum7 w.y = q*n := by
    rw [hs,hs']
    unfold q
    ring
  have hq0 : q = 0 := by
    unfold sum7 at hsum
    apply small_multiple hn <;> omega
  rw [hq0] at hbq hsum hy
  exact unique_middle hn hw hv he (by omega) ha (by omega) (by rw [zero_mul] at hsum; omega)

/-- A strip is the inverse image of a short interval of residues.
One other coordinate, the quotient and the residue recover the key. -/
def strip (n : ℤ) (r : Key → ℤ) := {p ∈ box n | ¬wide n (r p % n)}

theorem length_Ico (l u : ℤ) : (Set.Ico l u).ncard = (u-l).toNat := by
  rw [← Finset.coe_Ico,Set.ncard_coe_finset,Int.card_Ico]

theorem strip_size (hn : 0 < n) (r e : Key → ℤ)
    (hr : ∀ p ∈ box n, 0 ≤ e p ∧ e p < n ∧ -2*n ≤ r p ∧ r p < 5*n)
    (hi : ∀ p q, e p = e q → r p = r q → p = q) :
    (strip n r).ncard ≤ n.toNat * 3584 := by
  let edge := Set.Ico (0:ℤ) 256 ∪ Set.Ico (n-256) n
  let area := Set.Ico (0:ℤ) n ×ˢ Set.Ico (-2:ℤ) 5 ×ˢ edge
  have hf : area.Finite := (Set.finite_Ico _ _).prod ((Set.finite_Ico _ _).prod
    ((Set.finite_Ico _ _).union (Set.finite_Ico _ _)))
  have hb : edge.ncard ≤ 512 := by
    apply (Set.ncard_union_le _ _).trans
    rw [length_Ico,length_Ico]
    omega
  let f (p : Key) := (e p,r p/n,r p%n)
  have hm : ∀ p ∈ strip n r, f p ∈ area := by
    rintro p ⟨hp,hh⟩
    obtain ⟨he,he',hl,hu⟩ := hr p hp
    refine ⟨⟨he,he'⟩,div_bounds hn hl hu,?_⟩
    have h1 := Int.emod_nonneg (r p) hn.ne'
    have h2 := Int.emod_lt_of_pos (r p) hn
    unfold wide at hh
    change r p%n ∈ edge
    simp only [edge,Set.mem_union,Set.mem_Ico]
    omega
  have inj : Set.InjOn f (strip n r) := by
    intro p _ q _ h
    obtain ⟨he,ht⟩ := Prod.mk.inj h
    obtain ⟨hq,hs⟩ := Prod.mk.inj ht
    apply hi p q he
    calc
      _ = r p % n + n*(r p/n) := (Int.emod_add_mul_ediv _ _).symm
      _ = _ := by rw [hq,hs,Int.emod_add_mul_ediv]
  apply (Set.ncard_le_ncard_of_injOn f hm inj hf).trans
  unfold area
  rw [Set.ncard_prod,Set.ncard_prod,length_Ico,length_Ico]
  norm_num
  exact Nat.mul_le_mul_left _ (by omega)

theorem key_box {p : Key} (hp : p ∈ box n) :
    0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n :=
  ⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2⟩

theorem good_sub (n : ℤ) : good n ⊆ box n := by
  intro p hp
  change wide n p.1 ∧ wide n p.2 ∧ _ at hp
  unfold wide at hp
  exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩

theorem bad_count (hn : 0 < n) : (box n \ good n).ncard ≤ 14336*n.toNat := by
  let r (p : Key) := 3*p.1
  let t (p : Key) := 5*p.1-2*p.2
  have h1 := strip_size hn Prod.fst Prod.snd
    (fun p hp => by have := key_box hp; omega)
    (fun _ _ he hr => Prod.ext hr he)
  have h2 := strip_size hn Prod.snd Prod.fst
    (fun p hp => by have := key_box hp; omega)
    (fun _ _ he hr => Prod.ext he hr)
  have h3 := strip_size hn r Prod.snd
    (fun p hp => by have := key_box hp; unfold r; omega)
    (fun _ _ he hr => Prod.ext (by unfold r at hr; omega) he)
  have h4 := strip_size hn t Prod.fst
    (fun p hp => by have := key_box hp; unfold t; omega)
    (fun _ _ he hr => Prod.ext he (by unfold t at hr; omega))
  have fs (f : Key → ℤ) : (strip n f).Finite :=
    ((Set.finite_Ico _ _).prod (Set.finite_Ico _ _)).subset fun _ h => h.1
  have sub : box n \ good n ⊆
      (strip n Prod.fst ∪ strip n Prod.snd) ∪ (strip n r ∪ strip n t) := by
    rintro p ⟨hp,h⟩
    have hh := key_box hp
    simp only [strip,Set.mem_union,Set.mem_ofPred_eq,hp,true_and,
      Int.emod_eq_of_lt hh.1 hh.2.1,Int.emod_eq_of_lt hh.2.2.1 hh.2.2.2,r,t]
    simp only [good,Set.mem_ofPred_eq] at h
    tauto
  apply (Set.ncard_le_ncard sub (((fs _).union (fs _)).union ((fs _).union (fs _)))).trans
  apply (Set.ncard_union_le _ _).trans
  apply (Nat.add_le_add (Set.ncard_union_le _ _) (Set.ncard_union_le _ _)).trans
  omega

def signature (n : ℤ) (w : Match) := (key w,tag n w)
def tags := Set.Ico (0:ℤ) 7 ×ˢ Set.Ico (0:ℤ) 2

theorem sig_valid (hn : 0 < n) (hw : w ∈ sols n) :
    signature n w ∈ box n ×ˢ tags := by
  obtain ⟨u,hl,hu,hs,_⟩ := low hn hw
  have h := hw.1
  unfold valid at h
  have hq := ((Int.ediv_emod_unique hn).mpr ⟨hs.symm,by omega,by omega⟩).1
  simp only [signature,key,tag,box,tags,Set.mem_prod,Set.mem_Ico]
  omega

theorem sig_inj (hn : 0 < n) : Set.InjOn (signature n) (sols n) :=
  fun _ hw _ hv h => tag_eq hn hw hv (Prod.mk.inj h).1 (Prod.mk.inj h).2

theorem finite_box (n : ℤ) : (box n).Finite := (Set.finite_Ico _ _).prod (Set.finite_Ico _ _)
theorem finite_tags : tags.Finite := (Set.finite_Ico _ _).prod (Set.finite_Ico _ _)
theorem finite_sols (hn : 0 < n) : (sols n).Finite :=
  Set.Finite.of_finite_image (((finite_box n).prod finite_tags).subset
    (Set.image_subset_iff.mpr fun _ hw => sig_valid hn hw)) (sig_inj hn)

theorem box_count (n : ℤ) : (box n).ncard = n.toNat^2 := by
  rw [box,Set.ncard_prod,length_Ico,sub_zero,pow_two]

theorem count_sols (hn : 0 < n) :
    n.toNat^2 ≤ (sols n).ncard + 14336*n.toNat ∧
    (sols n).ncard ≤ n.toNat^2 + 186368*n.toNat := by
  let bad := box n \ good n
  let ex := {w ∈ sols n | key w ∈ bad}
  have hf : bad.Finite := (finite_box n).subset Set.sdiff_subset
  have hg := (finite_box n).subset (good_sub n)
  have hba : bad.ncard ≤ 14336*n.toNat := bad_count hn
  have htotal : bad.ncard + (good n).ncard = n.toNat^2 :=
    (Set.ncard_sdiff_add_ncard_of_subset (good_sub n) (finite_box n)).trans (box_count n)
  have he : ex.ncard ≤ bad.ncard*14 := by
    have h : ex.ncard ≤ (bad ×ˢ tags).ncard :=
      Set.ncard_le_ncard_of_injOn (signature n)
        (fun w hw => ⟨hw.2,(sig_valid hn hw.1).2⟩)
        ((sig_inj hn).mono (fun _ h => h.1)) (hf.prod finite_tags)
    simpa [tags,length_Ico] using h
  have hs : make n '' good n ⊆ sols n := Set.image_subset_iff.mpr fun _ h => (complete h).1
  have hi : Function.Injective (make n) := fun _ _ h => congrArg key h
  have hlo := Set.ncard_le_ncard hs (finite_sols hn)
  rw [Set.ncard_image_of_injective _ hi] at hlo
  have sub : sols n ⊆ (make n '' good n) ∪ ex := by
    intro w hw
    by_cases h : key w ∈ good n
    · obtain ⟨hv,hy⟩ := complete h
      exact .inl ⟨key w,h,(rigidity hn hv hw rfl hy).symm⟩
    · exact .inr ⟨hw,(sig_valid hn hw).1,h⟩
  have hfin : ex.Finite := (finite_sols hn).subset fun _ h => h.1
  have hhi := (Set.ncard_le_ncard sub ((hg.image _).union hfin)).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_image_of_injective _ hi] at hhi
  omega

/-- Digit reversal in the actual bases, with no length prescribed for
the second expansion. Lean's digit lists start at the units place. -/
def mirror (b m : ℕ) := (b.digits m).reverse = b.digits m
def numbers (b : ℕ) := {m : ℕ | (b.digits m).length = 7 ∧ mirror b m ∧ mirror (b+1) m}

theorem as_seven {b m : ℕ} (hb : 1 < b) (hl : (b.digits m).length = 7) (hp : mirror b m) :
    ∃ x, valid b x ∧ value b x = (m:ℤ) := by
  have form (l : List ℕ) (h : l.length = 7) (hs : l.reverse = l) :
      ∃ a b c d, l = [a,b,c,d,c,b,a] := by
    obtain ⟨a,l1,rfl,h1⟩ := List.length_eq_succ_iff.mp h
    obtain ⟨b,l2,rfl,h2⟩ := List.length_eq_succ_iff.mp h1
    obtain ⟨c,l3,rfl,h3⟩ := List.length_eq_succ_iff.mp h2
    obtain ⟨d,l4,rfl,h4⟩ := List.length_eq_succ_iff.mp h3
    obtain ⟨e,l5,rfl,h5⟩ := List.length_eq_succ_iff.mp h4
    obtain ⟨f,l6,rfl,h6⟩ := List.length_eq_succ_iff.mp h5
    obtain ⟨g,l7,rfl,h7⟩ := List.length_eq_succ_iff.mp h6
    have := List.length_eq_zero_iff.mp h7
    subst l7
    simp at hs
    exact ⟨a,b,c,d,by simp [hs.1,hs.2.1,hs.2.2.1]⟩
  obtain ⟨a,u,c,d,he⟩ := form _ hl hp
  have hm : m ≠ 0 := by rintro rfl; simp at hl
  have ha := Nat.getLast_digit_ne_zero b hm
  simp [he] at ha
  have ht : ∀ i ∈ [a,u,c,d,c,u,a], i < b :=
    fun i h => Nat.digits_lt_base hb (he.symm ▸ h)
  simp at ht
  refine ⟨⟨a,u,c,d⟩,by simp only [valid]; omega,?_⟩
  have hv := Nat.ofDigits_digits b m
  rw [he] at hv
  simp only [Nat.ofDigits_cons,Nat.ofDigits_nil] at hv
  rw [← hv]
  simp only [value,Nat.cast_add,Nat.cast_mul,Nat.cast_zero]
  ring

theorem from_seven {b : ℕ} {x : Word} (hb : 1 < b) (hx : valid b x) :
    (0 ≤ value b x) ∧
    (b.digits (value b x).toNat).length = 7 ∧ mirror b (value b x).toNat := by
  let l := [x.a.toNat,x.b.toNat,x.c.toNat,x.d.toNat,x.c.toNat,x.b.toNat,x.a.toNat]
  unfold valid at hx
  have he : value b x = ((Nat.ofDigits b l : ℕ) : ℤ) := by
    simp only [l,value,Nat.ofDigits_cons,Nat.ofDigits_nil,Nat.cast_add,Nat.cast_mul,
      Nat.cast_zero,Int.toNat_of_nonneg (show 0 ≤ x.a by omega),
      Int.toNat_of_nonneg (show 0 ≤ x.b by omega),Int.toNat_of_nonneg (show 0 ≤ x.c by omega),
      Int.toNat_of_nonneg (show 0 ≤ x.d by omega)]
    ring
  have hd : b.digits (Nat.ofDigits b l) = l := by
    apply Nat.digits_ofDigits b hb
    · simp [l]
      omega
    · intro h
      simp [l]
      omega
  rw [he,Int.toNat_natCast,mirror,hd]
  exact ⟨by positivity,rfl,rfl⟩

/-- In the only possible shorter length, the sum of the six digits
is twice a half-sum R, and the linear coefficient is 5R. -/
theorem six {b m : ℕ} (hb : 1 < b) (hl : (b.digits m).length = 6) (hp : mirror b m) :
    ∃ a c d : ℤ, 0 ≤ a ∧ a < b ∧ 0 ≤ c ∧ c < b ∧ 0 ≤ d ∧ d < b ∧
      value6 b a c d = (m:ℤ) := by
  have form (l : List ℕ) (h : l.length = 6) (hs : l.reverse = l) :
      ∃ a b c, l = [a,b,c,c,b,a] := by
    obtain ⟨a,l1,rfl,h1⟩ := List.length_eq_succ_iff.mp h
    obtain ⟨b,l2,rfl,h2⟩ := List.length_eq_succ_iff.mp h1
    obtain ⟨c,l3,rfl,h3⟩ := List.length_eq_succ_iff.mp h2
    obtain ⟨d,l4,rfl,h4⟩ := List.length_eq_succ_iff.mp h3
    obtain ⟨e,l5,rfl,h5⟩ := List.length_eq_succ_iff.mp h4
    obtain ⟨f,l6,rfl,h6⟩ := List.length_eq_succ_iff.mp h5
    have := List.length_eq_zero_iff.mp h6
    subst l6
    simp at hs
    exact ⟨a,b,c,by simp [hs.1,hs.2.1,hs.2.2.1]⟩
  obtain ⟨a,c,d,he⟩ := form _ hl hp
  have ht : ∀ i ∈ [a,c,d,d,c,a], i < b :=
    fun i h => Nat.digits_lt_base hb (he.symm ▸ h)
  simp at ht
  refine ⟨a,c,d,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  have hv := Nat.ofDigits_digits b m
  rw [he] at hv
  simp only [Nat.ofDigits_cons,Nat.ofDigits_nil] at hv
  rw [← hv]
  simp only [value6,Nat.cast_add,Nat.cast_mul,Nat.cast_zero]
  ring

theorem short_front (hn : 128 ≤ n) {x : Word} (hx : valid n x)
    (h : value n x < (n+1)^6) : x.a = 1 ∧ x.b < 63 := by
  have hp : 0 < n := by omega
  have hh : (n+1)^6 ≤ (n+63)*n^5 := by
    have powle (k : ℕ) (hk : k ≤ 5) : n^k ≤ n^5 := by gcongr
    have h0 := powle 0 (by omega)
    have h1 := powle 1 (by omega)
    rw [pow_zero] at h0
    rw [pow_one] at h1
    linarith only [h0,h1,powle 2 (by omega),powle 3 (by omega),powle 4 (by omega)]
  have h1 := (front hp hx).1
  unfold top at h1
  unfold valid at hx
  have hu : n*x.a+x.b < n+63 := by
    by_contra! hbad
    have := mul_le_mul_of_nonneg_right hbad (show 0 ≤ n^5 by positivity)
    have hc := mul_nonneg (show 0 ≤ x.c by omega) (show 0 ≤ n^4 by positivity)
    linarith only [this,h1,h,hh,hc]
  have ha : x.a = 1 := by
    by_contra! hne
    have := mul_le_mul_of_nonneg_left (show 2 ≤ x.a by omega) hp.le
    linarith
  rw [ha,mul_one] at hu
  exact ⟨ha,by omega⟩

theorem exclude_six (hn : 128 ≤ n) {x : Word} (hx : valid n x)
    (h : value n x < (n+1)^6) {a c d : ℤ} (hl : 0 ≤ a+c+d)
    (hu : a+c+d ≤ 3*n) (he : value n x = value6 (n+1) a c d) : False := by
  have hp : 0 < n := by omega
  obtain ⟨ha,hb⟩ := short_front hn hx h
  let r := (10*a+6*c+4*d)+n*(10*a+4*c+d)+n^2*(5*a+c)+n^3*a-part2 n x
  have h1 : x.a+n*x.b = 2*(a+c+d)+n*(5*(a+c+d))+n^2*r := by
    unfold r part2
    unfold value value6 at he
    linarith only [he]
  obtain ⟨u,hl',hu',hs,hb'⟩ := carry hp hx.1 hx.2.1 (by omega) (by omega) h1
  have h2 : (5*u+2*r)*n = 2*x.b-5-2*u := by linarith only [hs,hb',ha]
  have hz : 5*u+2*r = 0 := by
    have := hx.2.2.1
    apply small_multiple hp <;> omega
  rw [hz,zero_mul] at h2
  omega

/-- Only the first base has a prescribed length in the question. -/
theorem length_seven {b m : ℕ} (hb : 128 ≤ b) (h : m ∈ numbers b) :
    ((b+1).digits m).length = 7 := by
  obtain ⟨hl,hp,hy⟩ := h
  have h1 : 1 < b := by omega
  have h2 : 1 < b+1 := by omega
  have hmin : b^6 ≤ m := (Nat.lt_digits_length_iff h1 m).mp (by omega)
  have hmax : m < b^7 := (Nat.digits_length_le_iff h1 m).mp hl.le
  have h5 : (b+1)^5 ≤ b^6 := calc
    _ ≤ (2*b)^5 := by gcongr; omega
    _ = 32*b^5 := by ring
    _ ≤ b*b^5 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' b 5).symm
  have hylo := (Nat.lt_digits_length_iff h2 m).mpr (h5.trans hmin)
  have hyhi := (Nat.digits_length_le_iff (k:=7) h2 m).mpr
    (hmax.trans_le (Nat.pow_le_pow_left (Nat.le_succ _) _))
  by_contra! bad
  have hl6 : ((b+1).digits m).length = 6 := by omega
  have hlm := (Nat.digits_length_le_iff h2 m).mp hl6.le
  obtain ⟨x,hx,he⟩ := as_seven h1 hl hp
  obtain ⟨a,c,d,ha,ha',hc,hc',hd,hd',he'⟩ := six h2 hl6 hy
  push_cast at ha' hc' hd' he'
  exact exclude_six (by exact_mod_cast hb) hx (by rw [he]; exact_mod_cast hlm)
    (a:=a) (c:=c) (d:=d) (by omega) (by omega) (he.trans he'.symm)

def encode (b : ℕ) (w : Match) := (value b w.x).toNat

theorem actual {b : ℕ} (hb : 128 ≤ b) : numbers b = encode b '' sols b := by
  have h1 : 1 < b := by omega
  have h2 : 1 < b+1 := by omega
  ext m
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := as_seven h1 h.1 h.2.1
    obtain ⟨y,hy,he'⟩ := as_seven h2 (length_seven hb h) h.2.2
    push_cast at hy he'
    exact ⟨⟨x,y⟩,⟨hx,hy,he.trans he'.symm⟩,by
      change (value b x).toNat = m
      rw [he,Int.toNat_natCast]⟩
  · rintro ⟨w,⟨hx,hy,he⟩,rfl⟩
    have fx := from_seven h1 hx
    have fy := from_seven (x:=w.y) h2 (by push_cast; exact hy)
    push_cast at fy
    refine ⟨fx.2.1,fx.2.2,?_⟩
    rw [encode,he]
    exact fy.2.2

theorem encode_inj {b : ℕ} (hb : 1 < b) : Set.InjOn (encode b) (sols b) := by
  rintro ⟨x,y⟩ ⟨hx,hy,he⟩ ⟨x',y'⟩ ⟨hx',hy',he'⟩ h
  have h0 : 0 < (b:ℤ) := by omega
  have h1 := congrArg Int.ofNat h
  change ((value b x).toNat : ℤ) = ((value b x').toNat : ℤ) at h1
  rw [Int.toNat_of_nonneg (from_seven hb hx).1, Int.toNat_of_nonneg (from_seven hb hx').1] at h1
  exact congrArg₂ Match.mk (unique h0 hx hx' h1)
    (unique (by omega) hy hy' (he.symm.trans (h1.trans he')))

theorem bounds {b : ℕ} (hb : 128 ≤ b) :
    b^2 ≤ (numbers b).ncard + 14336*b ∧
    (numbers b).ncard ≤ b^2 + 186368*b := by
  rw [actual hb,(encode_inj (b:=b) (by omega)).ncard_image]
  simpa using count_sols (n:=(b:ℤ)) (by omega)

theorem real_bounds {b : ℕ} (hb : 128 ≤ b) :
    (b:ℝ)^2 ≤ ((numbers b).ncard : ℝ) + 14336*b ∧
    ((numbers b).ncard : ℝ) ≤ (b:ℝ)^2 + 186368*b := by
  obtain ⟨h₁,h₂⟩ := bounds hb
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

open Asymptotics

/-- The exceptional strips contribute only a linear error. -/
theorem error_linear :
    (fun b : ℕ => ((numbers b).ncard : ℝ) - (b:ℝ)^2) =O[atTop] (fun b : ℕ => (b:ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨186368,?_⟩
  filter_upwards [eventually_ge_atTop 128] with b hb
  have h0 : (0:ℝ) ≤ b := by positivity
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h0,abs_le]
  obtain ⟨hl,hu⟩ := real_bounds hb
  constructor <;> linarith

/-- The leading constant is one. -/
theorem A308918 :
    Tendsto (fun b : ℕ => ((numbers b).ncard : ℝ) / (b:ℝ)^2) atTop (𝓝 1) := by
  have h (c : ℝ) : Tendsto (fun b : ℕ => c/(b:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun b : ℕ => 1-14336/(b:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (h 14336)
  have h₂ : Tendsto (fun b : ℕ => 1+186368/(b:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (h 186368)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [eventually_ge_atTop 128] with b hb
    have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have := (real_bounds hb).1
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 128] with b hb
    have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have := (real_bounds hb).2
    field_simp
    linarith

/-- The logarithmic upper bound suggested in the entry follows as well. -/
theorem logarithmic_upper :
    (fun b : ℕ => ((numbers b).ncard : ℝ)) =O[atTop]
      (fun b : ℕ => (b:ℝ)^2 * Real.log b) := by
  apply isBigO_iff.mpr
  refine ⟨2,?_⟩
  have ht : Tendsto (fun b : ℕ => Real.log b) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 186368,ht.eventually (eventually_ge_atTop 1)] with b hb hl
  have h₁ : (186368:ℝ) ≤ b := by exact_mod_cast hb
  have h₂ := (real_bounds (b:=b) (by omega)).2
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ b by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hl (sq_nonneg (b:ℝ))
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.norm_eq_abs]
  have := le_abs_self ((b:ℝ)^2 * Real.log b)
  linarith

#print axioms polynomial
#print axioms complete
#print axioms low
#print axioms near
#print axioms tag_eq
#print axioms rigidity
#print axioms strip_size
#print axioms bad_count
#print axioms count_sols
#print axioms exclude_six
#print axioms length_seven
#print axioms actual
#print axioms encode_inj
#print axioms bounds
#print axioms error_linear
#print axioms A308918
#print axioms logarithmic_upper

end SevenMirrors
end
