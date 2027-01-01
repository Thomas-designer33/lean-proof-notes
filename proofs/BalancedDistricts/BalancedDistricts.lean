/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A380377, a question of Pontus von Brömssen.
  A sharp quadratic lower bound with equality cases, a construction
  using two integer square roots, and the limit of the excess.
-/
module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace BalancedDistricts
noncomputable section
open Filter Topology

/-- All voters not supporting the distinguished party support its opponent. -/
structure District where
  size : ℕ
  votes : ℕ

def win (d : District) := if d.size < 2*d.votes then 1 else 0
def loss (d : District) := if 2*d.votes < d.size then 1 else 0

def valid (m : ℕ) (d : District) :=
  m ≤ d.size ∧ d.size ≤ m+1 ∧ d.votes ≤ d.size

def total (g : District → ℕ) (l : List District) := (l.map g).sum

/-- Every district has size m or m+1 for a common positive m.
    Draws count for neither side. The number of districts is unrestricted. -/
def Possible (n v : ℕ) : Prop := ∃ (m : ℕ) (l : List District), 0 < m ∧
  (∀ d ∈ l, valid m d) ∧ total District.size l = n ∧ total District.votes l = v ∧
  total loss l < total win l

def a (n : ℕ) := sInf {v | Possible n v}

variable {n m w u v z e c r : ℕ}

theorem one_district (hn : 0 < n) : Possible n n := by
  refine ⟨n,[⟨n,n⟩],hn,?_,by simp [total],by simp [total],?_⟩
  · simp [valid]
  · simp [total,win,loss,show n < 2*n by omega, show ¬2*n < n by omega]

theorem attained (hn : 0 < n) : Possible n (a n) :=
  Nat.sInf_mem (s := {v | Possible n v}) ⟨n,one_district hn⟩

theorem minimal (h : Possible n v) : a n ≤ v :=
  Nat.sInf_le (s := {v | Possible n v}) h

theorem local_cost {d : District} (h : valid m d) :
    (m+1)*win d ≤ 2*d.votes ∧
    d.size + win d ≤ 2*d.votes + (m+1)*loss d := by
  unfold valid at h
  unfold win loss
  split_ifs <;> simp only [mul_zero,mul_one] <;> omega

theorem cost {l : List District} (h : ∀ d ∈ l, valid m d) :
    (m+1)*total win l ≤ 2*total District.votes l ∧
    total District.size l + total win l ≤ 2*total District.votes l + (m+1)*total loss l := by
  induction l with
  | nil => simp [total]
  | cons d l ih =>
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨h1,h2⟩ := local_cost hd
    obtain ⟨h3,h4⟩ := ih ht
    simp only [total,List.map_cons,List.sum_cons,mul_add] at *
    omega

/-- Write D = 4v-n. The two aggregate inequalities give m+u+2 ≤ D
    and n+2 ≤ D+2mu, where u is the number of losses. -/
theorem quadratic (hw : u < w) (h1 : (m+1)*w ≤ 2*v)
    (h2 : n+w ≤ 2*v+(m+1)*u) :
    n+2 ≤ 4*v ∧ 2*n+1 ≤ (4*v-n-1)^2 := by
  have he := Nat.mul_le_mul_left (m+1) (show u+1 ≤ w by omega)
  have h3 : n+(m+u+2) ≤ 4*v := by nlinarith
  have h4 : n+n+2 ≤ 4*v+2*m*u := by nlinarith
  let d := 4*v-n-2
  have hd : m+u ≤ d := by unfold d; omega
  have hs : 4*m*u ≤ d^2 := by
    have hh := Nat.pow_le_pow_left hd 2
    nlinarith [sq_nonneg ((m : ℤ) - (u : ℤ))]
  have h5 : 4*v-n-1 = d+1 := by unfold d; omega
  have h6 : n ≤ d+2*m*u := by unfold d; omega
  refine ⟨by omega,?_⟩
  rw [h5]
  nlinarith

theorem lower (h : Possible n v) : n+2 ≤ 4*v ∧ 2*n+1 ≤ (4*v-n-1)^2 := by
  obtain ⟨m,l,_,hl,rfl,rfl,hw⟩ := h
  exact quadratic hw (cost hl).1 (cost hl).2

theorem lower_a (hn : 0 < n) : n+2 ≤ 4*a n ∧ 2*n+1 ≤ (4*a n-n-1)^2 :=
  lower (attained hn)


@[simp] theorem total_cat (g : District → ℕ) (l r : List District) :
    total g (l++r) = total g l + total g r := by simp [total]

@[simp] theorem total_many (g : District → ℕ) (k : ℕ) (d : District) :
    total g (List.replicate k d) = k*g d := by simp [total]

/-- w wins of size 2z-1 with z votes each. Of the w-1 losses, exactly
    e have the smaller size. All remaining districts have size 2z. -/
theorem design (hz : 0 < z) (he : e < w)
    (hn : n+w+e+2*z = 4*w*z) : Possible n (w*z) := by
  let b : District := ⟨2*z-1,z⟩
  let s : District := ⟨2*z-1,0⟩
  let t : District := ⟨2*z,0⟩
  let l := List.replicate w b ++ List.replicate e s ++ List.replicate (w-1-e) t
  have hb : valid (2*z-1) b := by unfold b valid; dsimp; omega
  have hs : valid (2*z-1) s := by unfold s valid; dsimp; omega
  have ht : valid (2*z-1) t := by unfold t valid; dsimp; omega
  refine ⟨2*z-1,l,by omega,?_,?_,?_,?_⟩
  · intro d hd
    simp only [l,List.mem_append,List.mem_replicate] at hd
    rcases hd with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)
    · exact hb
    · exact hs
    · exact ht
  · simp only [l,total_cat,total_many,b,s,t]
    zify [show 1 ≤ 2*z by omega, show 1 ≤ w by omega,
      show e ≤ w-1 by omega] at hn ⊢
    linarith
  · simp [l,b,s,t]
  · have hb' : win b = 1 ∧ loss b = 0 := by
      simp [win,loss,b,show 2*z-1 < 2*z by omega,show ¬2*z < 2*z-1 by omega]
    have hs' : win s = 0 ∧ loss s = 1 := by simp [win,loss,s,show 0 < 2*z-1 by omega]
    have ht' : win t = 0 ∧ loss t = 1 := by simp [win,loss,t,hz]
    simp only [l,total_cat,total_many,hb'.1,hb'.2,hs'.1,hs'.2,ht'.1,ht'.2,mul_one,mul_zero]
    omega

/-- A pair of parameters near a square and the loss adjustment e. -/
theorem rectangle (hr : r < c) (he : e < 2*(c+r))
    (hn : n+4*c+8*r^2+e = 8*c^2) :
    ∃ v, Possible n v ∧ 4*v = n+4*c+e := by
  let z := c-r
  let w := 2*(c+r)
  have h : 4*(w*z) = n+4*c+e := by
    unfold w z
    zify [hr.le] at hn ⊢
    linarith
  exact ⟨w*z,design (show 0 < z by unfold z; omega) he
    (by rw [mul_assoc]; unfold w z at *; omega),h⟩



/-- Two integer square roots give the center, the displacement,
    and then a remainder, with no minimization over district counts. -/
def center (n : ℕ) := (Nat.sqrt (2*n)+1)/4 + 1
def gap (n : ℕ) := 8*(center n)^2 - (n+4*center n)
def shift (n : ℕ) := Nat.sqrt (gap n / 8)
def remVotes (n : ℕ) := gap n - 8*(shift n)^2

theorem center_bounds (hn : 131072 ≤ n) :
    128 ≤ center n ∧ n+4*center n ≤ 8*(center n)^2 ∧
    8*(center n)^2+12 ≤ n+20*center n := by
  have hs : 512 ≤ Nat.sqrt (2*n) := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hc : 128 ≤ center n := by unfold center; omega
  have hl : 2*n+1 ≤ (4*center n-1)^2 := Nat.sqrt_lt'.mp (by unfold center; omega)
  have hu : (4*center n-5)^2 ≤ 2*n := Nat.le_sqrt'.mp (by unfold center; omega)
  refine ⟨hc,?_⟩
  zify [show 5 ≤ 4*center n by omega,show 1 ≤ 4*center n by omega] at hl hu ⊢
  constructor <;> linarith

theorem gap_bounds (hn : 131072 ≤ n) :
    n+4*center n+8*(shift n)^2+remVotes n = 8*(center n)^2 ∧
    (shift n)^2 ≤ 2*center n ∧ remVotes n ≤ 16*shift n+7 := by
  obtain ⟨hc,h1,h2⟩ := center_bounds hn
  have hl : (shift n)^2 ≤ gap n / 8 := Nat.sqrt_le' _
  have hu : gap n / 8 < (shift n+1)^2 := Nat.lt_succ_sqrt' _
  have he : (shift n+1)^2 = (shift n)^2+2*shift n+1 := by ring
  rw [he] at hu
  have hg : gap n + n + 4*center n = 8*(center n)^2 := by unfold gap; omega
  unfold remVotes
  omega

theorem fit (hc : 128 ≤ c) (hr : r^2 ≤ 2*c) (he : e ≤ 16*r+7) :
    r < c ∧ e < 2*(c+r) := by
  have h1 : 28*r ≤ r^2+196 := by nlinarith [sq_nonneg ((r : ℤ)-14)]
  omega

/-- The constructed count lies within a fourth-root error of the lower bound. -/
theorem upper_a (hn : 131072 ≤ n) :
    4*a n ≤ n+4*center n+16*shift n+7 := by
  obtain ⟨he,hr,hs⟩ := gap_bounds hn
  obtain ⟨h1,h2⟩ := fit (center_bounds hn).1 hr hs
  obtain ⟨v,hv,ht⟩ := rectangle h1 h2 he
  have := minimal hv
  omega

/-- The quadratic lower bound is attained at every n = 8c²-4c. -/
theorem exact_family (hc : 0 < c) (hn : n+4*c = 8*c^2) : a n = 2*c^2 := by
  obtain ⟨v,hv,he⟩ := rectangle (r := 0) (e := 0) (n := n) hc (by omega)
    (by simpa using hn)
  have h0 : 0 < n := by nlinarith [Nat.mul_le_mul_left c hc]
  obtain ⟨h1,h2⟩ := lower_a h0
  have := minimal hv
  have e : 2*n+1 = (4*c-1)^2 := by
    zify [show 1 ≤ 4*c by omega] at hn ⊢
    linarith
  rw [e] at h2
  have hs := (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp h2
  omega

theorem even_of_even_square {b : ℕ} (h : 2 ∣ b^2) : 2 ∣ b := by
  rw [sq] at h
  exact (Nat.prime_two.dvd_mul.mp h).elim id id

theorem four_of_eight {b : ℕ} (h : b^2 = 8*v) : 4 ∣ b := by
  obtain ⟨j,rfl⟩ := even_of_even_square (b := b) (by omega)
  have hj : j^2 = 2*v := by nlinarith
  have := even_of_even_square (b := j) (by omega)
  omega

theorem sharp_iff (hn : 0 < n) :
    2*n+1 = (4*a n-n-1)^2 ↔ ∃ c, 0 < c ∧ n+4*c = 8*c^2 := by
  have hl := (lower_a hn).1
  constructor
  · intro h
    let b := 4*a n-n
    have hb : b^2 = 8*a n := by
      unfold b
      zify [show n ≤ 4*a n by omega,show 1 ≤ 4*a n-n by omega] at h ⊢
      linarith
    obtain ⟨c,hc⟩ := four_of_eight hb
    have he : n+b = 4*a n := by unfold b; omega
    refine ⟨c,by omega,?_⟩
    rw [hc] at hb
    nlinarith
  · rintro ⟨c,hc,he⟩
    rw [exact_family hc he,show 4*(2*c^2)-n-1=4*c-1 by omega]
    zify [show 1 ≤ 4*c by omega] at he ⊢
    linarith


/-- The lower estimate in the original units. -/
theorem lower_real (hn : 0 < n) :
    (n : ℝ)+1+Real.sqrt (2*n+1) ≤ 4*a n := by
  obtain ⟨h1,h2⟩ := lower_a hn
  have hl : (n : ℝ)+2 ≤ 4*a n := by exact_mod_cast h1
  have ht : (2 : ℝ)*n+1 ≤ (4*(a n : ℝ)-n-1)^2 := by
    zify [show n ≤ 4*a n by omega,show 1 ≤ 4*a n-n by omega] at h2
    exact_mod_cast h2
  have he : Real.sqrt (2*n+1) ≤ 4*(a n : ℝ)-n-1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith,ht⟩
  linarith

/-- A quantitative fourth-root remainder. -/
theorem upper_real (hn : 131072 ≤ n) :
    4*(a n : ℝ) ≤ n + Real.sqrt 2 * Real.sqrt n + 15 * Real.sqrt (Real.sqrt n) := by
  let s := Real.sqrt n
  let t := Real.sqrt s
  let b := Real.sqrt 2
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hs2 : s^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have ht2 : t^2 = s := Real.sq_sqrt hs
  have hb2 : b^2 = 2 := Real.sq_sqrt (by norm_num)
  have hbs : (b*s)^2 = 2*(n : ℝ) := by rw [mul_pow,hb2,hs2]
  have hbig : (131072 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 256 ≤ s := by nlinarith
  have ht0 : 16 ≤ t := by nlinarith
  have hb0 : b ≤ 3/2 := by nlinarith
  obtain ⟨hl,_,hu⟩ := center_bounds hn
  have hc0 : (128 : ℝ) ≤ center n := by exact_mod_cast hl
  have hhi : 8*(center n : ℝ)^2+12 ≤ n+20*(center n : ℝ) := by exact_mod_cast hu
  have hc : 4*(center n : ℝ) ≤ b*s + 6 := by
    have ha : 0 ≤ 4*(center n : ℝ)-5 := by linarith
    have hsq : (4*(center n : ℝ)-5)^2 ≤ (b*s+1)^2 := by
      linarith only [hhi,hbs,mul_nonneg hb hs]
    have := (sq_le_sq₀ ha (show 0 ≤ b*s+1 by positivity)).mp hsq
    linarith
  have hshift : (shift n : ℝ)^2 ≤ 2*(center n : ℝ) := by
    exact_mod_cast (gap_bounds hn).2.1
  have hr : (shift n : ℝ) ≤ 7/8*t := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [hshift,hc,ht2,hs0,mul_le_mul_of_nonneg_right hb0 hs]
  have h : 4*(a n : ℝ) ≤ n+4*(center n : ℝ)+16*(shift n : ℝ)+7 := by
    exact_mod_cast upper_a hn
  change 4*(a n : ℝ) ≤ n+b*s+15*t
  linarith

def excess (n : ℕ) : ℝ := ((a n : ℝ) - (n : ℝ)/4) / Real.sqrt n

theorem squeeze (hn : 131072 ≤ n) :
    Real.sqrt 2/4 ≤ excess n ∧
    excess n ≤ Real.sqrt 2/4 + (15/4) / Real.sqrt (Real.sqrt n) := by
  have hp : 0 < n := by omega
  have hs : 0 < Real.sqrt n := by positivity
  have ht : 0 < Real.sqrt (Real.sqrt n) := by positivity
  have ht2 := Real.sq_sqrt hs.le
  have hl : Real.sqrt 2 * Real.sqrt n ≤ Real.sqrt (2*n+1) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  unfold excess
  constructor
  · apply (le_div_iff₀ hs).mpr
    linarith [lower_real hp]
  · apply (div_le_iff₀ hs).mpr
    rw [add_mul]
    have he : (15/4) / Real.sqrt (Real.sqrt n) * Real.sqrt n =
        15/4*Real.sqrt (Real.sqrt n) := by
      rw [div_mul_eq_mul_div,div_eq_iff ht.ne', mul_assoc, ← sq,ht2]
    rw [he]
    linarith [upper_real hn]

/-- The limit from the comments of OEIS A380377. -/
theorem von_bromssen :
    Tendsto (fun n : ℕ => ((a n : ℝ) - (n : ℝ)/4) / Real.sqrt n)
      atTop (𝓝 (Real.sqrt 2 / 4)) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ht := (tendsto_const_nhds (x := Real.sqrt 2/4)).add (hs.const_div_atTop (15/4))
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    ((eventually_ge_atTop 131072).mono fun _ hn => (squeeze hn).1)
    ((eventually_ge_atTop 131072).mono fun _ hn => (squeeze hn).2)


def draw (d : District) := if 2*d.votes = d.size then 1 else 0

theorem draw_cost {d : District} (h : valid m d) :
    (m+1)*win d + m*draw d ≤ 2*d.votes ∧
    win d + loss d + draw d = 1 := by
  unfold valid at h
  unfold win loss draw
  rcases lt_trichotomy (2*d.votes) d.size with hlt|he|hgt
  · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_right hlt.ne, ite_eq_left hlt]
    simp
  · rw [ite_eq_right (not_lt.mpr he.le), ite_eq_left he, ite_eq_right (not_lt.mpr he.ge)]
    simp
    omega
  · rw [ite_eq_left hgt, ite_eq_right hgt.ne', ite_eq_right (not_lt.mpr hgt.le)]
    simp
    omega

theorem count_draws {l : List District} (h : ∀ d ∈ l, valid m d) :
    (m+1)*total win l + m*total draw l ≤ 2*total District.votes l ∧
    total win l + total loss l + total draw l = l.length := by
  induction l with
  | nil => simp [total]
  | cons d l ih =>
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨h1,h2⟩ := draw_cost hd
    obtain ⟨h3,h4⟩ := ih ht
    simp only [total,List.map_cons,List.sum_cons,mul_add,List.length_cons] at *
    omega

/-- A draw or a winning margin of at least two forces a strictly larger
    leading constant in the excess. -/
theorem penalty {t : ℕ} (hw : u < w) (ht : u+2 ≤ w+t)
    (h1 : (m+1)*w + m*t ≤ 2*v)
    (h2 : n+w ≤ 2*v+(m+1)*u) :
    4*n+4 ≤ (4*v-n)^2 := by
  have he := Nat.mul_le_mul_left m ht
  have h3 : n+(2*m+u+2) ≤ 4*v := by nlinarith
  have h4 : n+n+2 ≤ 4*v+2*m*u := by nlinarith
  let d := 4*v-n-2
  have hd : 2*m+u ≤ d := by unfold d; omega
  have hs : 8*m*u ≤ d^2 := by
    have hh := Nat.pow_le_pow_left hd 2
    nlinarith [sq_nonneg (2*(m : ℤ) - (u : ℤ))]
  have h5 : 4*v-n = d+2 := by unfold d; omega
  have h6 : n ≤ d+2*m*u := by unfold d; omega
  rw [h5]
  nlinarith

theorem below_penalty (hn : 810000 ≤ n) : (4*a n-n)^2 < 4*n+4 := by
  have hp : 0 < n := by omega
  have h0 := (lower_a hp).1
  have hu := upper_real (show 131072 ≤ n by omega)
  let s := Real.sqrt n
  let t := Real.sqrt s
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs2 : s^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have ht2 : t^2 = s := Real.sq_sqrt hs
  have hn' : (810000 : ℝ) ≤ n := by exact_mod_cast hn
  have hs' : 900 ≤ s := by nlinarith only [hs,hs2,hn']
  have ht' : 30 ≤ t := by nlinarith only [ht,ht2,hs']
  have hb : Real.sqrt 2 ≤ 3/2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hm : 30*t ≤ s := by linarith only [ht2,mul_le_mul_of_nonneg_right ht' ht]
  have ha : 4*(a n : ℝ) ≤ n+2*s := by
    change 4*(a n : ℝ) ≤ n+Real.sqrt 2 * s + 15*t at hu
    linarith only [hu,hm,mul_le_mul_of_nonneg_right hb hs]
  have hv : ((4*a n-n : ℕ) : ℝ) ≤ 2*s := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hx := (sq_le_sq₀ (Nat.cast_nonneg _) (show 0 ≤ 2*s by positivity)).mpr hv
  rw [mul_pow,hs2] at hx
  have hr : (4*a n-n)^2 ≤ 4*n := by norm_num at hx; exact_mod_cast hx
  omega

/-- In every optimum from this threshold on there are no draws,
    and the margin is exactly one district. -/
theorem optimal_shape {l : List District} (hn : 810000 ≤ n)
    (h : ∀ d ∈ l, valid m d) (hs : total District.size l = n)
    (hv : total District.votes l = a n) (hw : total loss l < total win l) :
    total win l = total loss l+1 ∧ total draw l = 0 ∧ l.length = 2*total loss l+1 := by
  obtain ⟨h1,he⟩ := count_draws h
  have h2 := (cost h).2
  rw [hs,hv] at h2
  rw [hv] at h1
  have ht : ¬total loss l+2 ≤ total win l+total draw l :=
    fun h' => (below_penalty hn).not_ge (penalty hw h' h1 h2)
  omega

#print axioms lower_a
#print axioms rectangle
#print axioms upper_a
#print axioms exact_family
#print axioms sharp_iff
#print axioms lower_real
#print axioms upper_real
#print axioms squeeze
#print axioms von_bromssen
#print axioms penalty
#print axioms optimal_shape


/-- The same lower bound, now keeping track of the district count K.
    It implies K²+2n+1 ≤ 2K(D-1) for D = 4v-n. -/
theorem district_band {l : List District} (hm : 0 < m)
    (h : ∀ d ∈ l, valid m d) (hs : total District.size l = n)
    (hv : total District.votes l = v) (hw : total loss l < total win l) :
    l.length^2 + 2*n+1 + 2*l.length*(n+1) ≤ 8*l.length*v := by
  obtain ⟨h1,he⟩ := count_draws h
  have h2 := (cost h).2
  rw [hs,hv] at h2
  rw [hv] at h1
  let k := l.length
  let b := total loss l
  have hk : 2*b+1 ≤ k := by unfold b k; omega
  have h3 : n+m+k+1 ≤ 4*v+b := by
    have hmt := Nat.mul_le_mul_right (total draw l) (show 1 ≤ m by omega)
    have hmw := Nat.mul_le_mul_left m (show total loss l+1 ≤ total win l by omega)
    unfold b k
    nlinarith only [h1,h2,hmt,hmw,he,show total loss l+1 ≤ total win l by omega]
  have h4 : n+n+2 ≤ 4*v+2*m*b := by unfold b; nlinarith
  have h5 : 2*m + (2*n+3+k) ≤ 8*v := by omega
  have hp := Nat.mul_le_mul (show 2*b ≤ k-1 by omega)
    (show 2*m ≤ 8*v-(2*n+3+k) by omega)
  change k^2+2*n+1+2*k*(n+1) ≤ 8*k*v
  zify [show 1 ≤ k by omega,show 2*n+3+k ≤ 8*v by omega] at hp h4 ⊢
  linarith only [hp,h4]

def OptimalCount (n k : ℕ) :=
  ∃ (m : ℕ) (l : List District), 0 < m ∧ (∀ d ∈ l, valid m d) ∧
    total District.size l = n ∧ total District.votes l = a n ∧
    total loss l < total win l ∧ l.length = k

/-- A normalized district count lies in a shrinking quadratic interval. -/
theorem district_error {k : ℕ} (hn : 0 < n) (h : OptimalCount n k) :
    |(k : ℝ)/Real.sqrt n - 4*excess n| ≤
      Real.sqrt ((4*excess n)^2-2) := by
  obtain ⟨m,l,hm,hl,hs,hv,hw,rfl⟩ := h
  have hb := district_band hm hl hs hv hw
  have ht : (l.length : ℝ)^2 + 2*n ≤ 8*l.length*(a n : ℝ)-2*l.length*(n : ℝ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show l.length^2+2*n+2*l.length*n ≤ 8*l.length*a n by nlinarith)
  have hx : ((l.length : ℝ)/Real.sqrt n-4*excess n)^2 ≤ (4*excess n)^2-2 := by
    have hpos : 0 < Real.sqrt n := by positivity
    unfold excess
    field_simp
    nlinarith only [ht,Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  exact (Real.le_sqrt (abs_nonneg _) ((sq_nonneg _).trans hx)).mpr (by rwa [sq_abs])

/-- This holds for any selection of optimal district counts, hence for
    both the minimum and the maximum count realizing the optimum. -/
theorem district_limit (K : ℕ → ℕ) (h : ∀ n, 0 < n → OptimalCount n (K n)) :
    Tendsto (fun n => (K n : ℝ)/Real.sqrt n) atTop (𝓝 (Real.sqrt 2)) := by
  have hx : Tendsto (fun n => 4*excess n) atTop (𝓝 (Real.sqrt 2)) := by
    simpa only [excess,show (4 : ℝ)*(Real.sqrt 2/4) = Real.sqrt 2 by ring] using
      (von_bromssen.const_mul 4)
  have hz : Tendsto (fun n => Real.sqrt ((4*excess n)^2-2)) atTop (𝓝 0) := by
    have h0 := ((hx.pow 2).sub_const 2).sqrt
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sub_self, Real.sqrt_zero] at h0
  have he := (eventually_gt_atTop (0 : ℕ)).mono fun n hn => abs_le.mp (district_error hn (h n hn))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hx.sub hz)
    (by simpa only [add_zero] using hx.add hz) ?_ ?_
  · exact he.mono fun _ hh => by linarith only [hh.1]
  · exact he.mono fun _ hh => by linarith only [hh.2]

#print axioms district_band
#print axioms district_limit


/-- Integer bounds used by the companion calculator. -/
def low (n : ℕ) := (n + Nat.sqrt (2*n) + 5)/4
def high (n : ℕ) := 2*(center n + shift n)*(center n - shift n)

theorem calculator (hn : 131072 ≤ n) :
    low n ≤ a n ∧ a n ≤ high n ∧ Possible n (high n) := by
  have hl := lower_a (show 0 < n by omega)
  have hs : Nat.sqrt (2*n) < 4*a n-n-1 :=
    Nat.sqrt_lt'.mpr (by omega)
  obtain ⟨he,hr,hu⟩ := gap_bounds hn
  obtain ⟨h1,h2⟩ := fit (center_bounds hn).1 hr hu
  have hv : Possible n (high n) := by
    apply design (Nat.sub_pos_of_lt h1) h2
    zify [h1.le] at he ⊢
    linarith
  exact ⟨by unfold low; omega,minimal hv,hv⟩

#print axioms calculator

end
end BalancedDistricts
end
