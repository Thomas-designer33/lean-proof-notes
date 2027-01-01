/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Integer Lunar Lander, A360923. Sloane's time formula, the unique pair of
  neighboring states with a jump greater than three, and safe optimality.
  If any safe trajectory exists, every optimal trajectory is safe.
-/
module
public import LandingShells
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace SafeLanding
open LandingShells

/-- Distance traveled while decelerating from speed k to zero. -/
def brake (k : ℕ) := shift 1 k

theorem brake_next (k : ℕ) : brake (k+1) = brake k+k := by
  simp [brake,shift]

theorem brake_twice (k : ℕ) : 2*brake k+k = k^2 := by
  induction k with
  | zero => simp [brake,shift]
  | succ k ih =>
    rw [brake_next]
    nlinarith

theorem brake_mono : Monotone brake :=
  monotone_nat_of_le_succ fun k => by rw [brake_next]; omega

def rest (x : ℕ) := if x = 0 then 0 else Nat.sqrt (4*x-3)+1
def time (v h : ℕ) := v + rest (h+brake v)

private theorem square (n : ℕ) : n^2 ≤ 4*quarter n+1 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [quarter]
  | one => norm_num [quarter]
  | more n h _ =>
    rw [step_two]
    nlinarith

theorem rest_le (x t : ℕ) : rest x ≤ t ↔ x ≤ quarter t := by
  by_cases hx : x = 0
  · simp [hx,rest]
  rw [rest,ite_eq_right hx,Nat.succ_le_iff,Nat.sqrt_lt']
  have h := square t
  unfold quarter at *
  omega

theorem byTime (v h n : ℕ) : Lands 1 1 n v h ↔ time v h ≤ n := by
  rw [quadrant,time]
  change (∃ t, n = v+t ∧ h + brake v ≤ quarter t) ↔ _
  constructor
  · rintro ⟨t,rfl,ht⟩
    exact Nat.add_le_add_left ((rest_le _ _).mpr ht) _
  · intro h
    exact ⟨n-v,by omega,(rest_le _ _).mp (by omega)⟩

theorem sloane (v h : ℕ) : Exact 1 1 (time v h) v h := by
  refine ⟨(byTime _ _ _).mpr le_rfl,?_⟩
  intro k hk hl
  exact hk.not_ge ((byTime _ _ _).mp hl)

private theorem small {v h : ℕ} (hlt : rest (h+brake v) < v) :
    v = 1 ∧ h = 0 := by
  let t := rest (h+brake v)
  have ht : h+brake v ≤ quarter t := (rest_le _ _).mp le_rfl
  have hu : 4*(h+brake v) ≤ t^2 := by unfold quarter at ht; omega
  have hs : t+1 ≤ v := hlt
  have hv : v ≤ 1 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left hs 2
    have hb := brake_twice v
    nlinarith
  have ht₀ : t = 0 := by omega
  rw [ht₀] at hu
  norm_num at hu
  omega

/-- The exceptional pair has times 1 and 5. -/
theorem exception : time 1 0 = 1 ∧ time 2 1 = 5 := by
  have hh : Nat.sqrt 5 < 3 := Nat.sqrt_lt.mpr (by omega)
  have hl : ¬Nat.sqrt 5 < 2 := mt Nat.sqrt_lt.mp (by omega)
  norm_num [time,brake,shift,rest,show Nat.sqrt 5 = 2 by omega]

/-- A sharp one-sided bound. The other state may be anywhere lower or
to the left, and at most one step higher or to the right. -/
theorem hasler {v h w j : ℕ} (hw : w ≤ v+1) (hj : j ≤ h+1) :
    time v h+3 < time w j ↔ v = 1 ∧ h = 0 ∧ w = 2 ∧ j = 1 := by
  constructor
  · intro hlt
    unfold time at hlt
    let t := rest (h+brake v)
    have ht : h+brake v ≤ quarter t := (rest_le _ _).mp le_rfl
    have he : quarter (t+2) < j+brake w := by
      by_contra! hle
      have h' := (rest_le _ _).mpr hle
      unfold t at h'
      omega
    rw [step_two] at he
    have hb := brake_mono hw
    rw [brake_next] at hb
    obtain ⟨rfl,rfl⟩ := small (v := v) (h := h) (by change t < v; omega)
    have hh : brake 1 = 0 := by simp [brake,shift]
    have hw' : w = 2 := by
      by_contra! hn
      have := brake_mono (show w ≤ 1 by omega)
      omega
    omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rw [exception.1,exception.2]
    omega


/-- Nonnegative altitude along some successful route. -/
def Safe : ℕ → ℤ → ℤ → Prop
  | 0, v, h => v = 0 ∧ h = 0
  | n+1, v, h => 0 ≤ h ∧ ∃ r : ℤ, -1 ≤ r ∧ r ≤ 1 ∧ Safe n (v+r) (h+(v+r))

/-- Require safety on every successful route of the given length.
The theorems using this predicate also establish existence. -/
def AllSafe : ℕ → ℤ → ℤ → Prop
  | 0, _, h => 0 ≤ h
  | n+1, v, h => 0 ≤ h ∧ ∀ r : ℤ, -1 ≤ r → r ≤ 1 →
      Lands 1 1 n (v+r) (h+(v+r)) → AllSafe n (v+r) (h+(v+r))

/-- Downward speed k requires at least 0+1+...+(k-1) units of altitude. -/
def Viable (v h : ℤ) := (brake (-v).toNat : ℤ) ≤ h

variable {v h w : ℤ} {n : ℕ}

theorem necessary (hs : Safe n v h) : Viable v h := by
  induction n generalizing v h with
  | zero =>
    rw [Safe] at hs
    obtain ⟨rfl,rfl⟩ := hs
    simp [Viable,brake,shift]
  | succ n ih =>
    rw [Safe] at hs
    obtain ⟨hh,r,_,hr,hs⟩ := hs
    have hnext := ih hs
    unfold Viable at *
    by_cases hv : 0 ≤ v
    · rw [show (-v).toNat = 0 by omega]
      simpa [brake,shift] using hh
    · have hl := brake_mono (show (-v).toNat ≤ (-(v+r)).toNat+1 by omega)
      rw [brake_next] at hl
      omega

private theorem every_some (hl : Lands 1 1 n v h) (hs : AllSafe n v h) :
    Safe n v h := by
  induction n generalizing v h with
  | zero => exact hl
  | succ n ih =>
    rw [Lands] at hl
    obtain ⟨r,hlo,hhi,hl⟩ := hl
    rw [AllSafe] at hs
    rw [Safe]
    exact ⟨hs.1,r,hlo,hhi,ih hl (hs.2 r hlo hhi hl)⟩

/-- Braking every step is a landing from the threshold altitude. -/
private theorem stop (s : ℕ) : Lands 1 1 s (-(s : ℤ)) (brake s) := by
  induction s with
  | zero => simp [Lands,brake,shift]
  | succ s ih =>
    rw [Lands,brake_next]
    refine ⟨1,by omega,by omega,?_⟩
    rw [show -((s+1 : ℕ) : ℤ) + 1 = -(s : ℤ) by omega,
      show (↑(brake s+s) : ℤ) + -(s : ℤ) = ↑(brake s) by omega]
    exact ih

/-- To spend an extra i units of altitude, hold speed i for one step. -/
private theorem coast (s i : ℕ) (hi : i ≤ s) :
    Lands 1 1 (s+1) (-(s : ℤ)) ((brake s : ℤ)+i) := by
  induction s generalizing i with
  | zero =>
    rw [show i = 0 by omega,Nat.cast_zero,add_zero]
    exact wait (stop 0)
  | succ s ih =>
    rw [Lands]
    rcases hi.eq_or_lt with h|h
    · refine ⟨0,by omega,by omega,?_⟩
      rw [add_zero,show (brake (s+1) : ℤ)+i + -↑(s+1 : ℕ) = (brake (s+1) : ℤ) by omega]
      exact stop _
    · refine ⟨1,by omega,by omega,?_⟩
      rw [brake_next,show -((s+1 : ℕ) : ℤ) + 1 = -(s : ℤ) by omega,
        show (↑(brake s+s) : ℤ)+i + -(s : ℤ) = (brake s : ℤ)+i by omega]
      exact ih i (by omega)

/-- Even maximum upward acceleration cannot recover in k steps. -/
private theorem too_low (k : ℕ) (hv : v ≤ -(k : ℤ)) (hh : h < (brake k : ℤ)) :
    ¬ Lands 1 1 k v h := by
  induction k generalizing v h with
  | zero => simp [brake,shift] at hh; rw [Lands]; omega
  | succ k ih =>
    rw [brake_next] at hh
    rw [Lands]
    rintro ⟨r,_,hr,hl⟩
    exact ih (v := v+r) (h := h+(v+r)) (by omega) (by omega) hl

/-- If a first move leaves the viable region, a strictly shorter route
exists. Pick the largest s with s(s+1)/2 ≤ h, start downward at speed s,
and spend the remaining altitude by holding one speed for a single step. -/
private theorem preserved (he : Exact 1 1 (n+1) v h) (hv : Viable v h)
    (hw : v-1 ≤ w) (hl : Lands 1 1 n w (h+w)) : Viable w (h+w) := by
  unfold Viable at *
  by_contra! bad
  have hw₀ : w < 0 := by
    by_contra! hp
    rw [show (-w).toNat = 0 by omega,show brake 0 = 0 by rfl] at bad
    omega
  let k := (-w).toNat
  have hk : w = -(k : ℤ) := by unfold k; omega
  have hbad : h+w < (brake k : ℤ) := bad
  have htime : k < n := by
    by_contra! hnk
    exact too_low k hk.le hbad (nested hnk hl)
  have hex : ∃ s, h < (brake (s+1) : ℤ) := by
    refine ⟨k,?_⟩
    rw [brake_next]
    omega
  let u := Nat.find hex
  have hu : h < (brake (u+1) : ℤ) := Nat.find_spec hex
  have hlo : (brake u : ℤ) ≤ h := by
    by_cases hz : u = 0
    · rw [hz,show brake 0 = 0 by rfl]
      omega
    · have h₀ := Nat.find_min hex (show u-1 < u by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at h₀
      omega
  have hu₀ : u < k+1 := Nat.lt_succ_of_le (Nat.find_min' hex (by rw [brake_next]; omega))
  have hu₁ : (-v).toNat < u+1 := by
    by_contra! hn
    have := brake_mono hn
    omega
  have hu₂ : 0 < u := by
    by_contra! hz
    rw [show u = 0 by omega,show brake 1 = 0 by rfl] at hu
    omega
  let s := u-1
  have hs : u = s+1 := by unfold s; omega
  have hrun : (brake s : ℤ)+s ≤ h ∧ h ≤ (brake s : ℤ)+s+s := by
    rw [brake_next] at hu
    rw [hs,brake_next] at hlo hu
    omega
  let i := (h-(brake s : ℤ)-s).toNat
  have hi : i ≤ s := by unfold i; omega
  apply he.2 (s+1+1) (by omega)
  rw [Lands]
  refine ⟨-(s : ℤ)-v,by omega,by omega,?_⟩
  rw [show v+(-(s : ℤ)-v) = -(s : ℤ) by omega,
    show h + -(s : ℤ) = (brake s : ℤ)+i by unfold i; omega]
  exact coast s i hi

private theorem tail {r : ℤ} (he : Exact 1 1 (n+1) v h)
    (hr : -1 ≤ r) (hu : r ≤ 1) (hl : Lands 1 1 n (v+r) (h+(v+r))) :
    Exact 1 1 n (v+r) (h+(v+r)) := by
  refine ⟨hl,?_⟩
  intro k hk hshort
  apply he.2 (k+1) (by omega)
  rw [Lands]
  exact ⟨r,hr,hu,hshort⟩

theorem optimal (he : Exact 1 1 n v h) (hv : Viable v h) : AllSafe n v h := by
  have hh : 0 ≤ h := by unfold Viable at hv; omega
  induction n generalizing v h with
  | zero => exact hh
  | succ n ih =>
    rw [AllSafe]
    refine ⟨hh,?_⟩
    intro r hlo hhi hl
    have hnext := preserved he hv (show v-1 ≤ v+r by omega) hl
    exact ih (tail he hlo hhi hl) hnext (by unfold Viable at hnext; omega)

theorem safe_iff (he : Exact 1 1 n v h) :
    (∃ k, Safe k v h) ↔ AllSafe n v h := by
  constructor
  · rintro ⟨_,hs⟩
    exact optimal he (necessary hs)
  · intro hs
    exact ⟨n,every_some he.1 hs⟩

/-- For a downward initial velocity and viable altitude, the upper
endpoint is the only constraint after n ≥ s steps. -/
private theorem low_down (n s : ℕ) (hs : s ≤ n) :
    low 2 n (n+s) ≤ brake n + brake s := by
  induction s generalizing n with
  | zero =>
    simpa [brake,shift] using low_center n
  | succ s ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [low,show n+1+(s+1)-2 = n+s by omega,brake_next,brake_next]
      have := ih n (by omega)
      omega

private theorem high_down (n s : ℕ) (hs : s ≤ n) :
    high 2 n (n+s)+brake (s+1) = brake n + quarter (n+s) := by
  have h (t : ℕ) : high 2 (n+t) (n+s) = high 2 n (n+s)+t*(n+s) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← add_assoc,high,ih,min_eq_left (by omega),Nat.succ_mul]
      omega
  have he := h s
  rw [high_center] at he
  change brake (n+s)+_ = _ at he
  rw [brake_next]
  nlinarith [brake_twice (n+s),brake_twice n,brake_twice s]

theorem downward {s h : ℕ} (hv : brake s ≤ h) (n : ℕ) :
    Lands 1 1 n (-(s : ℤ)) h ↔ rest (h+brake (s+1)) ≤ n+s := by
  rw [translate,rest_le]
  constructor
  · rintro ⟨x,z,hf,hx,hz⟩
    have eq : x = n+s := by omega
    subst x
    obtain ⟨h₁,_,h₂⟩ := (strips (by omega : 0 < 1+1) _ _ _).mp hf
    have hn : s ≤ n := by omega
    have he := high_down n s hn
    unfold brake at he ⊢
    change z ≤ high 2 n (n+s) at h₂
    omega
  · intro ht
    have hn : s ≤ n := by
      have hsq : s^2 ≤ quarter (n+s) := by
        rw [brake_next] at ht
        have := brake_twice s
        omega
      unfold quarter at hsq
      have hl : 4*s^2 ≤ (n+s)^2 := by omega
      by_contra! h
      nlinarith
    refine ⟨n+s,h+brake n,?_,by omega,by unfold brake; omega⟩
    apply (strips (by omega : 0 < 1+1) _ _ _).mpr
    change n+s ≤ 2*n ∧ low 2 n (n+s) ≤ h+brake n ∧ h+brake n ≤ high 2 n (n+s)
    have hlo := low_down n s hn
    have hhi := high_down n s hn
    omega

def downTime (s h : ℕ) := rest (h+brake (s+1))-s

theorem descending {s h : ℕ} (hv : brake s ≤ h) :
    Exact 1 1 (downTime s h) (-(s : ℤ)) h := by
  unfold downTime
  refine ⟨(downward hv _).mpr (by omega),?_⟩
  intro n hn hl
  have := (downward hv n).mp hl
  omega

theorem possible (v h : ℤ) : (∃ n, Safe n v h) ↔ Viable v h := by
  constructor
  · rintro ⟨n,hn⟩
    exact necessary hn
  · intro hv
    have hh : 0 ≤ h := by unfold Viable at hv; omega
    by_cases up : 0 ≤ v
    · have he := sloane v.toNat h.toNat
      rw [Int.toNat_of_nonneg up,Int.toNat_of_nonneg hh] at he
      exact (safe_iff he).mpr (optimal he hv)
    · have hb : brake (-v).toNat ≤ h.toNat := by unfold Viable at hv; omega
      have he := descending hb
      rw [show -(((-v).toNat : ℕ) : ℤ) = v by omega,Int.toNat_of_nonneg hh] at he
      exact (safe_iff he).mpr (optimal he hv)

#print axioms sloane
#print axioms exception
#print axioms hasler
#print axioms necessary
#print axioms optimal
#print axioms safe_iff
#print axioms downward
#print axioms descending
#print axioms possible

/-- The consecutive differences on the zero-altitude axis are 2 or 3
after its first step, as asked for A360925. -/
theorem axis {v : ℕ} (hv : 0 < v) :
    time v 0 + 2 ≤ time (v+1) 0 ∧ time (v+1) 0 ≤ time v 0 + 3 := by
  have upper := hasler (v := v) (w := v+1) (h := 0) (j := 0) le_rfl (by omega)
  refine ⟨?_,by omega⟩
  simp only [time,zero_add,brake_next]
  have hlt : quarter (rest (brake v)) < brake v+v := by
    cases he : rest (brake v) with
    | zero => simp [quarter]; omega
    | succ t =>
      have h : quarter t < brake v := by
        by_contra! h
        have := (rest_le _ _).mpr h
        omega
      unfold quarter at *
      have h₁ : t^2 < 4*brake v := by omega
      have h₂ : t < 2*v := by
        by_contra! h
        have := Nat.pow_le_pow_left h 2
        nlinarith [brake_twice v]
      rw [show (t+1)^2 = t^2+2*t+1 by ring]
      omega
  have hu : rest (brake v) < rest (brake v+v) := by
    by_contra! h
    exact hlt.not_ge ((rest_le _ _).mp h)
  omega

#print axioms axis

end SafeLanding
end
