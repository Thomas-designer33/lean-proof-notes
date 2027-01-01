/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A380383 of Pontus von Brömssen. The balanced-district model and
  two elementary counting inequalities come from BalancedDistricts.
-/
module
public import BalancedDistricts

@[expose] public section
namespace EvenDistricts
open BalancedDistricts

variable {n m v w z r : ℕ} {l : List District}

def EvenOpt (n : ℕ) := ∃ k, OptimalCount n (2*k)

/-- Removing a voter from a largest district of size at least two
    never needs to worsen a win or create a loss. -/
theorem shorten {d : District} (hm : 0 < m) (hd : d.size = m+1)
    (hv : d.votes ≤ d.size) (hl : ∀ b ∈ l, valid m b)
    (hn : total District.size l + d.size = n+1)
    (hc : total District.votes l + d.votes = v)
    (hw : total loss l + loss d < total win l + win d) : a n ≤ v := by
  let b : District := ⟨m,min m d.votes⟩
  have h : Possible n (total District.votes l + b.votes) := by
    refine ⟨m,l++[b],hm,?_,?_,?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · exact hl t ht
      · obtain rfl := List.mem_singleton.mp ht
        simp [valid,b]
    · simp only [total_cat,show total District.size [b] = m by simp [total,b]]
      omega
    · rw [total_cat,show total District.votes [b] = b.votes by simp [total]]
    · rw [total_cat,total_cat,show total loss [b] = loss b by simp [total],
        show total win [b] = win b by simp [total]]
      have hlo : loss b ≤ loss d := by unfold loss; dsimp only [b]; split_ifs <;> omega
      have hwi : win d ≤ win b := by unfold win; dsimp only [b]; split_ifs <;> omega
      omega
  apply (minimal h).trans
  dsimp only [b]
  omega

/-- If the budget is below the population, there is an opponent's voter. -/
theorem has_other (h : total District.votes l < total District.size l) :
    ∃ d ∈ l, d.votes < d.size := by
  induction l with
  | nil => simp [total] at h
  | cons d l ih =>
    by_cases hd : d.votes < d.size
    · exact ⟨d,List.mem_cons_self,hd⟩
    simp only [total,List.map_cons,List.sum_cons] at h ih
    obtain ⟨t,ht,hv⟩ := ih (by omega)
    exact ⟨t,List.mem_cons_of_mem _ ht,hv⟩

theorem remove_one (hn : total District.size l = n+1)
    (hv : total District.votes l = v) (hw : total loss l < total win l)
    (hm : 0 < m) (hl : ∀ d ∈ l, valid m d) (h : v < n+1) : a n ≤ v := by
  obtain ⟨d,hd,hchoice⟩ :
      ∃ d ∈ l, d.size = m+1 ∨ (d.votes < d.size ∧ ∀ b ∈ l, b.size ≤ m) := by
    by_cases hbig : ∃ d ∈ l, d.size = m+1
    · obtain ⟨d,hd,hs⟩ := hbig
      exact ⟨d,hd,Or.inl hs⟩
    · obtain ⟨d,hd,hs⟩ := has_other (show total District.votes l < total District.size l by omega)
      refine ⟨d,hd,Or.inr ⟨hs,fun b hb => ?_⟩⟩
      have hle := (hl b hb).2.1
      have hne : b.size ≠ m+1 := fun he => hbig ⟨b,hb,he⟩
      omega
  obtain ⟨lo,hi,rfl⟩ := List.append_of_mem hd
  have hb := hl d hd
  have hz (g : District → ℕ) :
      total g (lo ++ d :: hi) = total g (lo++hi) + g d := by
    simp [total]; omega
  rw [hz] at hn hv
  rw [hz,hz] at hw
  have hsub (b : District) (hmem : b ∈ lo++hi) : b ∈ lo ++ d :: hi := by
    simp only [List.mem_append,List.mem_cons] at *
    exact hmem.imp_right Or.inr
  rcases hchoice with ht|⟨ho,ht⟩
  · exact shorten hm ht hb.2.2 (fun b he => hl _ (hsub b he)) hn hv hw
  have hd' : d.size = m := le_antisymm (ht _ hd) hb.1
  by_cases he : m = 1
  · have he' : d.votes = 0 := by omega
    have ht' : win d = 0 := by simp [win,he']
    refine (minimal (show Possible n (total District.votes (lo++hi)) from
      ⟨m,lo++hi,hm,fun b hmem => hl _ (hsub b hmem),by omega,rfl,by omega⟩)).trans (by omega)
  · refine shorten (m := m-1) (by omega) (by omega) hb.2.2 (fun b he' => ?_) hn hv hw
    obtain ⟨h1,_,h2⟩ := hl _ (hsub b he')
    have := ht b (hsub b he')
    unfold valid
    omega

theorem monotone_pos (hn : 0 < n) (hle : n ≤ k) : a n ≤ a k := by
  induction k, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    apply ih.trans
    by_cases he : a (j+1) < j+1
    · obtain ⟨m,l,hm,hl,hs,hv,hw⟩ := attained (show 0 < j+1 by omega)
      exact remove_one hs hv hw hm hl he
    · exact (minimal (one_district (show 0 < j by omega))).trans (by omega)

/-- Win w districts and lose w-1. Grow r winning districts by one
    voter each. The cost of growing each of them is one vote. -/
theorem capacity (hn : 0 < n) (hw : 0 < w) (hz : 0 < z) (hr : r ≤ w)
    (hcap : n+w+2*z ≤ 4*w*z+r) : a n ≤ w*z+r := by
  let small : District := ⟨2*z-1,z⟩
  let big : District := ⟨2*z,z+1⟩
  let other : District := ⟨2*z,0⟩
  let L := List.replicate (w-r) small ++ List.replicate r big ++ List.replicate (w-1) other
  have hs : valid (2*z-1) small := by unfold valid small; dsimp; omega
  have hb : valid (2*z-1) big := by unfold valid big; dsimp; omega
  have ho : valid (2*z-1) other := by unfold valid other; dsimp; omega
  have hn' : n ≤ total District.size L := by
    simp only [L,total_cat,total_many,small,big,other]
    zify [hr,show 1 ≤ w by omega,show 1 ≤ 2*z by omega] at hcap ⊢
    linarith
  apply (monotone_pos hn hn').trans
  apply minimal
  refine ⟨2*z-1,L,by omega,?_,rfl,?_,?_⟩
  · intro d hd
    simp only [L,List.mem_append,List.mem_replicate] at hd
    rcases hd with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)
    · exact hs
    · exact hb
    · exact ho
  · simp only [L,total_cat,total_many,small,big,other,mul_zero]
    rw [Nat.sub_mul, mul_add, mul_one, ← add_assoc, Nat.sub_add_cancel (Nat.mul_le_mul_right _ hr),
      add_zero]
  · have hs' : win small = 1 ∧ loss small = 0 := by
      simp [win,loss,small,show 2*z-1 < 2*z by omega,show ¬2*z < 2*z-1 by omega]
    have hb' : win big = 1 ∧ loss big = 0 := by
      simp [win,loss,big,show 2*z < 2*(z+1) by omega,show ¬2*(z+1) < 2*z by omega]
    have ho' : win other = 0 ∧ loss other = 1 := by simp [win,loss,other,hz]
    simp only [L,total_cat,total_many,hs'.1,hs'.2,hb'.1,hb'.2,ho'.1,ho'.2,mul_one,mul_zero]
    omega

/-- Use the parity of m. If m is odd, every tie is in a district
    of size m+1. If m is even, each win costs at least (m+2)/2. -/
theorem parity_cost (hl : ∀ d ∈ l, valid m d) :
    (m+1)*total win l + m*total draw l +
      (if m%2 = 0 then total win l else total draw l) ≤ 2*total District.votes l := by
  have loc (d : District) (hd : valid m d) :
      (m+1)*win d + m*draw d + (if m%2 = 0 then win d else draw d) ≤ 2*d.votes := by
    unfold valid at hd
    unfold win draw
    split_ifs <;> simp only [mul_zero,mul_one] <;> omega
  induction l with
  | nil => simp [total]
  | cons d l ih =>
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hl
    have hc := loc d hd
    have hi := ih ht
    simp only [total,List.map_cons,List.sum_cons,mul_add] at *
    by_cases hpar : m%2 = 0
    · simp only [ite_eq_left hpar] at hi hc ⊢
      omega
    · simp only [ite_eq_right hpar] at hi hc ⊢
      omega

/-- A draw or a margin of at least two incurs a larger quadratic penalty. -/
theorem extra_bound (hl : ∀ d ∈ l, valid m d) (hs : total District.size l = n)
    (hv : total District.votes l = v) (hw : total loss l < total win l)
    (hk : total loss l+2 ≤ total win l + total draw l) :
    n+3 ≤ 4*v ∧ 16*v ≤ (4*v-n+1)^2 := by
  have h1 := parity_cost hl
  have h2 := (cost hl).2
  rw [hv] at h1
  rw [hv,hs] at h2
  let u := total loss l
  have ha : u+2 ≤ total win l + total draw l := by unfold u; omega
  have hb : u+3 ≤ 2*total win l + (if m%2 = 0 then total win l else total draw l) - u := by
    unfold u; split <;> omega
  have h3 : n+2*m+u+3 ≤ 4*v := by
    have hc := Nat.mul_le_mul_left m ha
    have hh : u+u+3 ≤ 2*total win l + (if m%2 = 0 then total win l else total draw l) := by omega
    unfold u at *
    nlinarith only [h1,h2,hc,hh]
  have h4 : n+n+2 ≤ 4*v+2*m*u := by unfold u; nlinarith only [h2,hw]
  let d := 4*v-n-3
  have hd : 2*m+u ≤ d := by unfold d; omega
  have hp : 8*m*u ≤ d^2 := by
    have hh := Nat.pow_le_pow_left hd 2
    nlinarith [sq_nonneg (2*(m : ℤ) - (u : ℤ))]
  have h5 : 4*v-n+1 = d+4 := by unfold d; omega
  have h6 : n+d+3 = 4*v := by unfold d; omega
  refine ⟨by omega,?_⟩
  rw [h5]
  nlinarith only [h4,h6,hp]

/-- A rectangle of area B-r represents a plan with budget B. The
    second argument bounds the loss of capacity from the ideal 4B. -/
def Fits (B L : ℤ) : Prop :=
  ∃ x z r : ℤ, 0 < x ∧ 0 < z ∧ 0 ≤ r ∧ r ≤ x ∧
    x*z+r = B ∧ x+2*z+3*r ≤ L

theorem fits_suffices {B L : ℕ} (hn : 0 < n) (hc : n+L ≤ 4*B)
    (hf : Fits B L) : a n ≤ B := by
  obtain ⟨x,z,t,hx,hz,ht,hxt,hB,hL⟩ := hf
  lift x to ℕ using hx.le
  lift z to ℕ using hz.le
  lift t to ℕ using ht
  have he : x*z+t = B := by exact_mod_cast hB
  have hl : x+2*z+3*t ≤ L := by exact_mod_cast hL
  rw [← he]
  apply capacity hn (by omega) (by omega) (by omega)
  linarith only [he,hl,hc]

variable {H E U Q J B : ℤ}

/-- The tangent to the square at 5Q leaves only a quadratic error. -/
theorem square_tangent (hh : 10 ≤ H) (hq : 2 ≤ Q) (hq' : Q ≤ 3)
    (hj : 0 ≤ J) (hb : 95 ≤ B) (he : B = H^2-Q^2-1-J)
    (ha : 3*Q^2+3*J ≤ 2*H) (hc : H+3*J ≤ 5*Q+4)
    (hd : 4*H+3*J ≤ 14*Q+19) : Fits B (4*H-6) := by
  have eq : Q^2 = 5*Q-6 := by
    have h : (Q-2)*(Q-3) = 0 := mul_eq_zero.mpr (by omega)
    linarith
  have he' : -1 ≤ H-5*Q ∧ H-5*Q ≤ 1 := by omega
  have hr : (H-5*Q)^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr he'.2) (sub_nonneg.mpr he'.1)]
  have hj' : J ≤ (H-5*Q)^2 := by
    by_cases hz : H = 5*Q
    · have h : H ≠ 10 ∨ J = 0 := by
        by_cases h10 : H = 10
        · right; rw [h10] at he; norm_num at he; omega
        · exact Or.inl h10
      exact le_trans (show J ≤ 0 by omega) (sq_nonneg _)
    · have hp : 0 < (H-5*Q)^2 := sq_pos_of_ne_zero (by omega)
      omega
  have hx : 13 ≤ 2*Q*(H-13)+31 := by
    nlinarith only [mul_nonneg (show 0 ≤ H-10 by omega) (show 0 ≤ Q by omega),hq']
  refine ⟨2*Q*(H-13)+31,5,(H-5*Q)^2-J,by omega,by norm_num,by omega,by omega,?_,?_⟩
  · linarith only [he,eq]
  · by_cases h : H ≤ 13
    · have : Q = 2 := by omega
      rw [this] at hr ⊢
      linarith only [hr,hj]
    · have : Q = 3 := by omega
      rw [this]
      nlinarith only [mul_nonneg (show 0 ≤ H-14 by omega) (show 0 ≤ 15-H by omega),hj]

/-- For the oblong center, use a width close to half of H. -/
theorem oblong_fold (hh : 10 ≤ H) (hj : 0 ≤ J) (he : B = H*(H+1)-7-J)
    (ha : 18+3*J ≤ 2*H) (hd : 4*H+3*J ≤ 52) : Fits B (4*H-4) := by
  have hj' : J ≤ 1 := by omega
  by_cases h : H%2 = 0
  · have hs : 2*(H/2) = H := by omega
    refine ⟨2*H-3,H/2+1,H/2-4-J,by omega,by omega,by omega,by omega,?_,by omega⟩
    linear_combination -he + (H-1)*hs
  · have hs : 2*(H/2) = H-1 := by omega
    have hm : J*(H-11) = 0 := mul_eq_zero.mpr (by omega)
    have hjj : J*(J-1) = 0 := mul_eq_zero.mpr (by omega)
    refine ⟨2*H+3+6*J,H/2-J,H/2-5,by omega,by omega,by omega,by omega,?_,by omega⟩
    linear_combination -he + (H+2+3*J)*hs + hm - 6*hjj

/-- The first three rectangles have successive offsets. If the first
    two miss the budget, the third still has nonnegative remainder.
    If its remainder is too large, the two rounding lemmas apply. -/
theorem cover (hh : 10 ≤ H) (he : 0 ≤ E) (he' : E ≤ 1) (hb : 95 ≤ B)
    (hu : U ≤ H) (hB : B = H*(H+E)-U)
    (hq : 0 ≤ Q) (hj : 0 ≤ J) (hj' : J ≤ 2*Q+E)
    (hU : U = Q*(Q+E)+1+J) : Fits B (4*H+2*E-6) := by
  have hu0 : 0 < U := by nlinarith only [hU,hj,mul_nonneg hq (add_nonneg hq he)]
  have hQ : 2*Q ≤ H := by
    nlinarith only [hu,hU,hj,mul_nonneg hq he,sq_nonneg (Q-1)]
  by_cases h0 : 2*H+4 ≤ 3*U
  · exact ⟨H,H-1+E,H-U,by omega,by omega,by omega,by omega,by linarith only [hB],by omega⟩
  by_cases h1 : 3*(2*Q+E-J) ≤ H+E+Q-5
  · exact ⟨H+Q+1+E,H-Q-1,2*Q+E-J,by omega,by omega,by omega,by omega,
      by linarith only [hB,hU],by omega⟩
  have hc : H+3*J ≤ 5*Q+4+2*E := by omega
  by_cases h2 : 3*(5*Q+5+2*E-J-H) ≤ H+E+Q-5
  · exact ⟨H+Q+3+E,H-Q-2,5*Q+5+2*E-J-H,by omega,by omega,by omega,by omega,
      by linarith only [hB,hU],by omega⟩
  have hd : 4*H+3*J ≤ 14*Q+19+5*E := by omega
  have ha : 3*Q^2+3*Q*E+3*J ≤ 2*H := by linarith only [hU,show 3*U ≤ 2*H+3 by omega]
  have hq2 : 2 ≤ Q := by omega
  have hq3 : Q ≤ 3 := by
    by_contra! h
    nlinarith only [ha,hd,hj,he',mul_nonneg hq he,show 4 ≤ Q by omega,sq_nonneg (Q-4)]
  rcases show E = 0 ∨ E = 1 by omega with rfl|rfl
  · rw [show 4*H+2*0-6 = 4*H-6 by ring]
    exact square_tangent hh hq2 hq3 hj hb (by linarith only [hB,hU])
      (by linarith only [ha]) (by omega) (by omega)
  · have hq' : Q = 2 := by
      by_contra h
      have : Q = 3 := by omega
      rw [this] at ha hd
      linarith only [ha,hd,hj]
    rw [hq'] at ha hd hU
    rw [show 4*H+2*1-6 = 4*H-4 by ring]
    exact oblong_fold hh hj (by linarith only [hB,hU]) (by linarith only [ha]) (by omega)

def root (x : ℤ) : ℤ := Nat.sqrt x.toNat

theorem root_bounds {x : ℤ} (hx : 0 ≤ x) :
    0 ≤ root x ∧ root x ^ 2 ≤ x ∧ x < (root x + 1)^2 := by
  have h1 : (Nat.sqrt x.toNat : ℤ)^2 ≤ (x.toNat : ℤ) := by exact_mod_cast Nat.sqrt_le' x.toNat
  have h2 : (x.toNat : ℤ) < (Nat.sqrt x.toNat + 1 : ℤ)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' x.toNat
  rw [Int.toNat_of_nonneg hx] at h1 h2
  exact ⟨Int.natCast_nonneg _,h1,h2⟩

theorem bit_square (he : 0 ≤ E) (he' : E ≤ 1) : E^2 = E := by
  have h : E*(E-1) = 0 := mul_eq_zero.mpr (by omega)
  linarith

theorem offset (hu : 1 ≤ U) (he : 0 ≤ E) (he' : E ≤ 1) :
    ∃ q j : ℤ, 0 ≤ q ∧ 0 ≤ j ∧ j ≤ 2*q+E ∧ U = q*(q+E)+1+j := by
  let t := root (4*(U-1)+E)
  obtain ⟨ht,h1,h2⟩ := root_bounds (show 0 ≤ 4*(U-1)+E by omega)
  change 0 ≤ t at ht
  change t^2 ≤ _ at h1
  change _ < (t+1)^2 at h2
  have ht' : E ≤ t := by
    by_contra h
    have : t = 0 := by omega
    rw [this] at h2
    linarith
  let q := (t-E)/2
  have hq : 0 ≤ q := by unfold q; omega
  have h3 : (2*q+E)^2 ≤ t^2 := by
    exact pow_le_pow_left₀ (by omega) (by unfold q; omega) _
  have h4 : (t+1)^2 ≤ (2*(q+1)+E)^2 := by
    exact pow_le_pow_left₀ (by omega) (by unfold q; omega) _
  have h5 := bit_square he he'
  have hlo : q*(q+E) < U := by linarith only [h1,h3,h5]
  have hhi : U ≤ (q+1)*(q+1+E) := by
    have : U-1 < (q+1)*(q+1+E) := by linarith only [h2,h4,h5]
    omega
  exact ⟨q,U-q*(q+E)-1,hq,by omega,by linarith only [hhi],by ring⟩

/-- For every budget B ≥ 95, two square roots give a rectangle with
    a capacity of at least 4B - 2 floor(sqrt(4B+1)) + 4. -/
theorem budget (hb : 95 ≤ B) : Fits B (2*root (4*B+1)-4) := by
  let s := root (4*B+1)
  obtain ⟨hs,h1,h2⟩ := root_bounds (show 0 ≤ 4*B+1 by omega)
  change 0 ≤ s at hs
  change s^2 ≤ _ at h1
  change _ < (s+1)^2 at h2
  have hs' : 19 ≤ s := by
    by_contra h
    have h3 : (s+1)^2 ≤ (19 : ℤ)^2 := pow_le_pow_left₀ (by omega) (by omega) _
    linarith
  let H := (s+1)/2
  let E := s+1-2*H
  have hh : 10 ≤ H := by unfold H; omega
  have he : 0 ≤ E := by unfold E H; omega
  have he' : E ≤ 1 := by unfold E H; omega
  have hsq := bit_square he he'
  have hse : s = 2*H+E-1 := by unfold E; ring
  rw [hse] at h1 h2
  let U := H*(H+E)-B
  have hu : 1 ≤ U := by
    have : B < H*(H+E) := by linarith only [h2,hsq,he']
    unfold U; omega
  have hu' : U ≤ H := by
    have : H*(H+E)-B < H+1 := by linarith only [h1,hsq,he']
    unfold U; omega
  obtain ⟨q,j,hq,hj,hj',hU⟩ := offset hu he he'
  change Fits B (2*s-4)
  rw [show 2*s-4 = 4*H+2*E-6 by omega]
  exact cover hh he he' hb hu' (by unfold U;ring) hq hj hj' hU

/-- If the quadratic penalty holds at the optimum, the budget is at most 95.
    Otherwise the same population can be served with one vote less. -/
theorem penalty_cost (hn : 0 < n) (h0 : n+3 ≤ 4*a n)
    (h1 : 16*a n ≤ (4*a n-n+1)^2) : a n ≤ 95 := by
  by_contra! h
  let b := a n - 1
  have hb : 95 ≤ b := by unfold b; omega
  have he : a n = b+1 := by unfold b; omega
  let s := Nat.sqrt (4*b+1)
  have hs1 : s^2 ≤ 4*b+1 := Nat.sqrt_le' _
  have hs2 : 19 ≤ s := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hx : 2*s < 4*a n-n+1 := by
    by_contra! h'
    have hsq := Nat.pow_le_pow_left h' 2
    nlinarith only [hsq,h1,hs1,he]
  have ht := budget (B := (b : ℤ)) (by omega)
  have he' : root (4*(b : ℤ)+1) = (s : ℤ) := by
    unfold root s
    rw [show (4*(b : ℤ)+1).toNat = 4*b+1 by omega]
  rw [he',show 2*(s : ℤ)-4 = ((2*s-4 : ℕ) : ℤ) by omega] at ht
  have : a n ≤ b := fits_suffices hn (by omega) ht
  omega

theorem penalty_endpoint (h0 : n+3 ≤ 4*a n)
    (h1 : 16*a n ≤ (4*a n-n+1)^2) : n ≤ 342 := by
  by_contra! hn
  have hc := penalty_cost (by omega) h0 h1
  have hh : 4*a n-n+1 ≤ 4*a n-342 := by omega
  have h2 := Nat.pow_le_pow_left hh 2
  zify [show n ≤ 4*a n by omega, show 342 ≤ 4*a n by omega] at h0 h1 h2 hc hn
  nlinarith only [h1,h2,mul_nonneg (show 0 ≤ 95-(a n : ℤ) by omega)
    (show 0 ≤ (a n : ℤ)-86 by omega),hc]


/-- A sharp threshold for all optimal plans, including odd counts. -/
theorem sharp_shape (hn : 342 < n) (hl : ∀ d ∈ l, valid m d)
    (hs : total District.size l = n) (hv : total District.votes l = a n)
    (hw : total loss l < total win l) :
    total win l = total loss l+1 ∧ total draw l = 0 ∧ l.length = 2*total loss l+1 := by
  have he := (count_draws hl).2
  have h : ¬ total loss l+2 ≤ total win l + total draw l := by
    intro hk
    obtain ⟨h0,h1⟩ := extra_bound hl hs hv hw hk
    exact hn.not_ge (penalty_endpoint h0 h1)
  omega

theorem upper_endpoint (h : EvenOpt n) : n ≤ 342 := by
  by_contra! hn
  obtain ⟨k,m,l,_,hl,hs,hv,hw,hk⟩ := h
  have := (sharp_shape hn hl hs hv hw).2.2
  omega

/-- With z = floor(m/2)+1, every win costs at least z.
    Any voter beyond size 2z-1 in a win costs one extra vote. -/
theorem size_cost (hl : ∀ d ∈ l, valid m d) (hz : z = m/2+1) :
    z*total win l ≤ total District.votes l ∧
    total District.size l + total win l ≤ total District.votes l +
      z*total win l + 2*z*(total loss l + total draw l) := by
  induction l with
  | nil => simp [total]
  | cons d l ih =>
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hl
    have hd' : z*win d ≤ d.votes ∧
        d.size+win d ≤ d.votes+z*win d+2*z*(loss d+draw d) := by
      unfold valid at hd
      unfold win loss draw
      split_ifs <;> simp only [mul_add,mul_zero,mul_one] <;> omega
    have hi := ih ht
    simp only [total,List.map_cons,List.sum_cons,mul_add] at hd' hi ⊢
    omega

/-- Below 7 any divisor above 1 is even or divides 15. -/
theorem small_prime {p : ℕ} (hp : 2 ≤ p) (hp' : p < 49) (hc : p.Coprime 30) :
    p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp,fun d hd hs h => ?_⟩
  have h7 : Nat.sqrt p < 7 := Nat.sqrt_lt'.mpr hp'
  have he : ¬2 ∣ d := fun e =>
    Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < (2 : ℕ)) (e.trans h) (by norm_num) hc
  have h15 : d ∣ 15 := by
    refine ⟨8-d,?_⟩
    have hz : ((d : ℤ)-3)*(d-5) = 0 := mul_eq_zero.mpr (by omega)
    zify [show d ≤ 8 by omega]
    linarith
  have : d ∣ 30 := h15.trans (by norm_num)
  exact Nat.not_coprime_of_dvd_of_dvd hd h this hc

theorem no_small_product (hw : 0 < w) (hz : 0 < z) (hc : w+2*z ≤ 34)
    (hp : 92 < w*z) (hp' : w*z ≤ 94) : False := by
  have hz' : 2 ≤ z := by
    by_contra! h
    have : z = 1 := by omega
    rw [this,mul_one] at hp
    omega
  have h31 : Nat.Prime 31 := small_prime (by norm_num) (by norm_num) (show Nat.gcd 31 30 = 1 from rfl)
  have h47 : Nat.Prime 47 := small_prime (by norm_num) (by norm_num) (show Nat.gcd 47 30 = 1 from rfl)
  have avoid {p : ℕ} (h : 31 ≤ p) (hq : Nat.Prime p) : ¬p ∣ w*z := by
    intro hdiv
    rcases hq.dvd_mul.mp hdiv with h'|h'
    · have := Nat.le_of_dvd hw h'; omega
    · have := Nat.le_of_dvd hz h'; omega
  have h1 := avoid (le_refl _) h31
  have h2 := avoid (by norm_num) h47
  omega

/-- At product 92 the sum of the two sides would have to be 28,
    forcing the square of their difference to equal 48. -/
theorem obstruction (hw : 0 < w) (hz : 0 < z) (hp : w*z ≤ 94)
    (hc : 342+w+2*z ≤ 94+3*(w*z)) : False := by
  have hs : 8*w*z ≤ (w+2*z)^2 := by nlinarith [sq_nonneg ((w : ℤ)-2*z)]
  have hl : 92 ≤ w*z := by
    by_contra! h
    have := Nat.pow_le_pow_left (show w+2*z ≤ 25 by omega) 2
    norm_num at this
    linarith
  have hle : w*z ≤ 92 := le_of_not_gt (fun h => no_small_product hw hz (by omega) h hp)
  have ht : w+2*z = 28 := by
    have hgt : 27 < w+2*z := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      norm_num at this
      linarith
    omega
  have he : w*z = 92 := by omega
  zify at ht he
  let d := (w : ℤ)-2*z
  have hsq : d^2 = 48 := by
    unfold d
    nlinarith only [congrArg (fun x : ℤ => x^2) ht,he]
  have hd : -6 ≤ d ∧ d ≤ 6 := by
    constructor
    · by_contra! h; nlinarith [show d ≤ -7 by omega]
    · by_contra! h; nlinarith [show 7 ≤ d by omega]
  nlinarith only [hsq,mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hd.1)]

theorem lower_342 : 95 ≤ a 342 := by
  by_contra! h
  obtain ⟨m,l,_,hl,hs,hv,hw⟩ := attained (show 0 < 342 by norm_num)
  have h1 := (count_draws hl).1
  have h2 := (cost hl).2
  rw [hv] at h1
  rw [hs,hv] at h2
  have ht : ¬ total loss l+2 ≤ total win l + total draw l := by
    intro ht
    have hp := penalty hw ht h1 h2
    have hh := Nat.pow_le_pow_left (show 4*a 342-342 ≤ 34 by omega) 2
    norm_num at hp hh
    omega
  let z := m/2+1
  have he : total win l = total loss l + 1 := by omega
  have hd : total draw l = 0 := by omega
  obtain ⟨h3,h4⟩ := size_cost hl (show z = m/2+1 from rfl)
  rw [hv] at h3
  rw [hs,hv,hd,add_zero] at h4
  refine obstruction (w := total win l) (z := z) (by omega) (by unfold z;omega)
    (by rw [mul_comm]; omega) ?_
  rw [he] at h4 ⊢
  linarith

/-- The witness in A380383. Eighteen wins of size 9, one draw
    of size 10 and seventeen losses of size 10. -/
theorem witness_342 : a 342 = 95 ∧ OptimalCount 342 36 := by
  let b : District := ⟨9,5⟩
  let d : District := ⟨10,5⟩
  let u : District := ⟨10,0⟩
  let L := List.replicate 18 b ++ List.replicate 1 d ++ List.replicate 17 u
  have hl : ∀ t ∈ L, valid 9 t := by
    intro t ht
    simp only [L,List.mem_append,List.mem_replicate] at ht
    rcases ht with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩) <;> norm_num [valid,b,d,u]
  have hs : total District.size L = 342 := by
    simp only [L,total_cat,total_many]
    norm_num [b,d,u]
  have hv : total District.votes L = 95 := by
    simp only [L,total_cat,total_many]
    norm_num [b,d,u]
  have hw : total loss L < total win L := by
    simp only [L,total_cat,total_many]
    norm_num [b,d,u,win,loss]
  have ha : a 342 = 95 := le_antisymm (minimal ⟨9,L,by norm_num,hl,hs,hv,hw⟩) lower_342
  exact ⟨ha,9,L,by norm_num,hl,hs,hv.trans ha.symm,hw,
    by simp only [L,List.length_append,List.length_replicate]⟩

/-- Pontus von Brömssen's conjecture on the final term of A380383. -/
theorem last_even : IsGreatest {n : ℕ | EvenOpt n} 342 :=
  ⟨⟨18,witness_342.2⟩,fun _ h => upper_endpoint h⟩

#print axioms monotone_pos
#print axioms capacity
#print axioms extra_bound
#print axioms budget
#print axioms penalty_cost
#print axioms sharp_shape
#print axioms upper_endpoint
#print axioms lower_342
#print axioms witness_342
#print axioms last_even

end EvenDistricts
end
