/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A279026. Exact comparison of the dyadic windows of Catalan numbers.
  All estimates are rational. No approximation of pi is needed.
-/
module
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Rat.Floor

@[expose] public section
noncomputable section
namespace CatalanWindows

def W (n : ℕ) : ℚ := ((4:ℚ)^n / catalan n)^2
def L (n : ℕ) : ℚ := 4*n+3
def U (n : ℕ) : ℚ := 10*n+7

theorem catPos (n : ℕ) : 0 < catalan n := by
  have h := n.centralBinom_pos
  rw [← succ_mul_catalan_eq_centralBinom] at h
  exact Nat.pos_of_mul_pos_left h

theorem recurrence (n : ℕ) : (n+2)*catalan (n+1) = 2*(2*n+1)*catalan n := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  rw [succ_mul_catalan_eq_centralBinom (n+1), Nat.succ_mul_centralBinom_succ,
    ← succ_mul_catalan_eq_centralBinom n, Nat.succ_eq_add_one]
  ring

theorem wpos (n : ℕ) : 0 < W n := by
  have := catPos n
  unfold W
  positivity

theorem step (n : ℕ) :
    W (n+1)*(2*n+1:ℚ)^2 = W n*(2*n+4:ℚ)^2 := by
  have h : ((n:ℚ)+2)*catalan (n+1) = 2*(2*n+1:ℚ)*catalan n := by
    exact_mod_cast recurrence n
  have a := catPos n
  have b := catPos (n+1)
  unfold W
  rw [pow_succ (4:ℚ) n, ← mul_pow, ← mul_pow]
  congr 1
  field_simp
  linear_combination -2 * h

theorem ratio {n : ℕ} {a b : ℚ} (h : (2*n+1:ℚ)^2*b ≤ (2*n+4:ℚ)^2*a) :
    W n * b ≤ W (n+1) * a := by
  apply le_of_mul_le_mul_right _ (show 0 < (2*n+1:ℚ)^2 by positivity)
  rw [mul_right_comm _ a, step]
  exact (by simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left h (wpos n).le)

theorem strict : StrictMono W := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (2*n+1:ℚ)^2 by positivity)
  rw [step]
  apply mul_lt_mul_of_pos_left _ (wpos n)
  nlinarith [(Nat.cast_nonneg n : (0:ℚ) ≤ n)]

theorem above (n : ℕ) : (n:ℚ)+1 ≤ W n := by
  induction n with
  | zero => norm_num [W]
  | succ n ih =>
    have t : W n * ((n:ℚ)+2) ≤ W (n+1) * ((n:ℚ)+1) := by
      apply ratio
      nlinarith [(Nat.cast_nonneg n : (0:ℚ) ≤ n)]
    push_cast
    apply le_of_mul_le_mul_right _ (show (0:ℚ)<n+1 by positivity)
    rw [show (n:ℚ)+1+1=n+2 by ring, mul_comm]
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans t

theorem lowerStep (n : ℕ) : W n * L (n+1)^3 ≤ W (n+1) * L n^3 := by
  apply ratio
  unfold L
  push_cast
  have t : 0 ≤ 89+200*(n:ℚ)+80*(n:ℚ)^2 := by positivity
  linear_combination t

theorem upperStep (n : ℕ) (hn : 1 ≤ n) : W (n+1) * U n^3 ≤ W n * U (n+1)^3 := by
  have b : (2*n+4:ℚ)^2 * U n^3 ≤ (2*n+1:ℚ)^2 * U (n+1)^3 := by
    obtain ⟨r,rfl⟩ : ∃ r, n=r+1 := ⟨n-1,by omega⟩
    unfold U
    push_cast
    have t : 0 ≤ 279+2994*(r:ℚ)+2740*(r:ℚ)^2+600*(r:ℚ)^3 := by positivity
    linear_combination t
  apply le_of_mul_le_mul_right _ (show 0 < (2*n+1:ℚ)^2 by positivity)
  rw [mul_right_comm _ (U n^3), step]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left b (wpos n).le

theorem lower {i j : ℕ} (h : i ≤ j) : W i * L j^3 ≤ W j * L i^3 := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have a := mul_le_mul_of_nonneg_right ih (show 0 ≤ L (j+1)^3 by unfold L; positivity)
    have b := mul_le_mul_of_nonneg_right (lowerStep j) (show 0 ≤ L i^3 by unfold L; positivity)
    apply le_of_mul_le_mul_right _ (show 0 < L j^3 by unfold L; positivity)
    linear_combination a + b

theorem upper {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : W j * U i^3 ≤ W i * U j^3 := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have a := mul_le_mul_of_nonneg_right ih (show 0 ≤ U (j+1)^3 by unfold U; positivity)
    have b := mul_le_mul_of_nonneg_right (upperStep j (by omega)) (show 0 ≤ U i^3 by unfold U; positivity)
    apply le_of_mul_le_mul_right _ (show 0 < U j^3 by unfold U; positivity)
    linear_combination a + b

theorem unbounded (x : ℚ) : ∃ n, x < W n := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact ⟨n, by linarith [above n]⟩

def cut (x : ℚ) := Nat.find (unbounded x)
def stop (x : ℚ) := cut (16*x/9)
def width (x : ℚ) := stop x - cut x

theorem high (x : ℚ) : x < W (cut x) := Nat.find_spec (unbounded x)

theorem before (n : ℕ) (x : ℚ) : n < cut x ↔ W n ≤ x := by
  constructor
  · exact fun h => le_of_not_gt (Nat.find_min (unbounded x) h)
  · exact fun h => strict.lt_iff_lt.mp (h.trans_lt (high x))

theorem mono : Monotone cut := by
  intro x y h
  exact strict.le_iff_le.mp (by
    by_contra! e
    have u := (before _ _).mp (strict.lt_iff_lt.mp e)
    linarith [high y])

theorem prev {x : ℚ} (h : 1 ≤ cut x) : W (cut x - 1) ≤ x :=
  (before _ _).mp (by omega)

theorem stretch {x y r : ℚ} (hx : 0 < x) (h : x ≤ y)
    (hp : 2 ≤ cut x) (e : x*r^3 ≤ y) :
    r * U (cut x - 1) < U (cut y) := by
  let p := cut x - 1
  let q := cut y
  have a : W p ≤ x := prev (by omega)
  have b : y < W q := high y
  have c : W q * U p ^ 3 ≤ W p * U q ^ 3 :=
    upper (by unfold p; omega) (by unfold p q; have := mono h; omega)
  have u : 0 < U p := by unfold U; positivity
  have v : 0 < U q := by unfold U; positivity
  by_contra! z
  have t := pow_le_pow_left₀ v.le z 3
  rw [mul_pow] at t
  have m := mul_le_mul_of_nonneg_left t hx.le
  have w := mul_le_mul_of_nonneg_right a (pow_nonneg v.le 3)
  have k := mul_lt_mul_of_pos_right (e.trans_lt b) (pow_pos u 3)
  exact (not_lt_of_ge (c.trans (w.trans m))) (by rwa [mul_assoc] at k)

theorem startBound {x : ℚ} (hx : 0 < x) (hp : 2 ≤ cut x) :
    15870 * cut x < 10000 * cut (4*x) + 11761 := by
  have e := stretch (r:=1587/1000) hx (show x ≤ 4*x by linarith) hp
    (by linarith)
  unfold U at e
  rw [Nat.cast_sub (by omega : 1 ≤ cut x), Nat.cast_one] at e
  exact_mod_cast (show 15870*(cut x:ℚ) < 10000*(cut (4*x):ℚ) + 11761 by linarith)

theorem widthLower {x : ℚ} (hx : 0 < x) (hp : 2 ≤ cut x) :
    2110 * cut x < 10000 * width x + 10633 := by
  have e := stretch (r:=1211/1000) hx (show x ≤ 16*x/9 by linarith) hp
    (by linarith)
  unfold U at e
  rw [Nat.cast_sub (by omega : 1 ≤ cut x), Nat.cast_one] at e
  have t : 12110*cut x < 10000*stop x + 10633 := by
    unfold stop
    exact_mod_cast (show 12110*(cut x:ℚ) < 10000*(cut (16*x/9):ℚ) + 10633 by linarith)
  unfold width
  omega

theorem widthUpper {x : ℚ} (hx : 0 < x) :
    1000 * width x < 212 * cut x + 1159 := by
  by_cases hp : cut x < stop x
  · let p := cut x
    let j := stop x - 1
    have c : W p * L j^3 ≤ W j * L p^3 := lower (by unfold p j; omega)
    have a : W j ≤ 16*x/9 := prev (by change 1 ≤ stop x; omega)
    have b : W j < W p * (303/250:ℚ)^3 := by
      have z : x < W p := high x
      linarith
    have u : 0 < L p := by unfold L; positivity
    have t : L j < (303/250:ℚ) * L p := by
      by_contra! z
      have e := pow_le_pow_left₀ (by positivity : 0 ≤ (303/250:ℚ) * L p) z 3
      rw [mul_pow] at e
      have d := mul_le_mul_of_nonneg_left e (wpos p).le
      have f := mul_lt_mul_of_pos_right b (pow_pos u 3)
      rw [mul_assoc] at f
      exact (not_lt_of_ge (d.trans c)) f
    unfold L j p at t
    rw [Nat.cast_sub (by omega : 1 ≤ stop x), Nat.cast_one] at t
    have g : 1000*stop x < 1212 * cut x + 1159 := by
      exact_mod_cast (show 1000*(stop x:ℚ) < 1212*(cut x:ℚ) + 1159 by linarith)
    unfold width
    omega
  · unfold width; omega

theorem growth {x : ℚ} (hx : 0 < x) (hp : 16 ≤ cut x)
    (gap : cut x ≤ 18 ∨ 21 ≤ cut x) :
    width x < width (4*x) := by
  have a := widthUpper hx
  have b := startBound hx (by omega)
  have c := widthLower (show 0 < 4*x by positivity) (by omega)
  rcases gap with u|u
  · have cap : width x ≤ 4 := by omega
    have jump : 25 ≤ cut (4*x) := by omega
    omega
  · omega

theorem reference : W 4 = 16384/49 := by
  have t := step 3
  norm_num [show W 3 = 4096/25 by norm_num [W, catalan_three]] at t
  linarith

theorem cutLower {x : ℚ} {n : ℕ} (h : 4 ≤ n)
    (e : (16384/49:ℚ)*U n^3 ≤ x*U 4^3) : n < cut x := by
  have t := upper (by omega : 1 ≤ 4) h
  rw [reference] at t
  exact (before _ _).mpr (le_of_mul_le_mul_right (t.trans e) (by unfold U; positivity))

theorem cutUpper {x : ℚ} {n : ℕ} (h : 4 ≤ n)
    (e : x*L 4^3 < (16384/49:ℚ)*L n^3) : cut x ≤ n := by
  have t := lower h
  rw [reference] at t
  exact le_of_not_gt fun u => (e.trans_le t).not_ge
    (mul_le_mul_of_nonneg_right ((before _ _).mp u) (by unfold L; positivity))

def level (k : ℕ) := (4:ℚ)^(k+4)
def len (k : ℕ) := width (level k)

theorem levelPos (k : ℕ) : 0 < level k := by unfold level; positivity
theorem levelNext (k : ℕ) : level (k+1) = 4*level k := by
  unfold level
  rw [show k+1+4=k+4+1 by omega, pow_succ, mul_comm]

theorem levelMono : StrictMono level := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [levelNext]
  linarith [levelPos k]

theorem leftZero : cut (level 0) = 4 := by
  have z : 3 < cut (level 0) := (before _ _).mpr (by norm_num [level,W,catalan_three])
  have w : cut (level 0) ≤ 4 := cutUpper le_rfl (by norm_num [level,L])
  omega

theorem starts : 7 ≤ cut (level 1) ∧ 11 ≤ cut (level 2) ∧ 16 ≤ cut (level 3) := by
  have a : 6 < cut (level 1) := cutLower (by omega) (by norm_num [U,level])
  have b : 10 < cut (level 2) := cutLower (by omega) (by norm_num [U,level])
  have c := startBound (levelPos 2) (by omega)
  rw [← levelNext, show (2:ℕ)+1=3 by rfl] at c
  omega

theorem first : len 0 = 1 := by
  have a : 4 < cut (16*level 0/9) := cutLower le_rfl (by norm_num [U,level])
  have b : cut (16*level 0/9) ≤ 5 := cutUpper (by omega) (by norm_num [L,level])
  unfold len width stop
  rw [leftZero]
  omega

theorem second : len 1 = 1 := by
  have p := starts.1
  have b : stop (level 1) ≤ 8 := cutUpper (by omega) (by norm_num [L,level])
  have a := widthLower (levelPos 1) (by omega)
  unfold width at a
  unfold len width
  omega

theorem third : len 2 = 2 := by
  have p := starts.2.1
  have b : stop (level 2) ≤ 13 := cutUpper (by omega) (by norm_num [L,level])
  have a := widthLower (levelPos 2) (by omega)
  unfold width at a
  unfold len width
  omega

theorem Wu (k : ℕ) (h : 1 ≤ k) : len k < len (k+1) := by
  have a : 3 ≤ len 3 := by
    have c := starts.2.2
    have e := widthLower (levelPos 3) (by omega)
    unfold len
    omega
  refine Nat.le_induction ?_ (fun j hj _ => ?_) k h
  · rw [second,third]; omega
  · rcases hj.eq_or_lt with rfl|hj
    · rw [third]; exact a
    have p := starts.2.2.trans (mono (levelMono.monotone (show 3 ≤ j+1 by omega)))
    unfold len
    rw [levelNext (j+1)]
    apply growth (levelPos _) p
    by_cases u : j+1 ≤ 3
    · exact Or.inl ((mono (levelMono.monotone u)).trans
        (cutUpper (by omega : 4 ≤ 18) (by norm_num [L, level])))
    · have a' := starts.2.2
      have z := startBound (levelPos 3) (by omega)
      rw [← levelNext] at z
      have b := mono (levelMono.monotone (show 3+1 ≤ j+1 by omega))
      exact Or.inr (by omega)

/-- Bit immediately to the right of the initial one. This half-open
    mantissa interval is the literal binary definition. -/
def Bit (n : ℕ) := ∃ r : ℕ, 3*(2:ℚ)^r ≤ 2*(catalan n:ℚ) ∧ (catalan n:ℚ) < 2*2^r

def window (n k : ℕ) := (4:ℚ)^k < W n ∧ W n ≤ 16*(4:ℚ)^k/9

theorem power (n : ℕ) : (4:ℚ)^n = (2:ℚ)^(2*n) := by rw [pow_mul]; norm_num

theorem convertWindow {r k n : ℕ} (e : k+r+1 = 2*n) :
    window n k ↔ 3*(2:ℚ)^r ≤ 2*(catalan n:ℚ) ∧ (catalan n:ℚ) < 2*2^r := by
  have c : (0:ℚ) < catalan n := by exact_mod_cast catPos n
  have u : W n = (4:ℚ)^k * (2*(2:ℚ)^r/catalan n)^2 := by
    rw [W, power n, ← e, pow_succ, pow_add, power k, mul_comm 2 k, pow_mul]
    ring
  have h : (0:ℚ) < 4^k := by positivity
  have v : (0:ℚ) ≤ (2*(2:ℚ)^r/catalan n) := by positivity
  unfold window
  rw [u, show 16*(4:ℚ)^k/9 = 4^k * (4/3:ℚ)^2 by ring, mul_le_mul_iff_right₀ h,
    lt_mul_iff_one_lt_right h, ← one_pow 2 (M:=ℚ),
    sq_lt_sq₀ (by norm_num) v, sq_le_sq₀ v (by norm_num),
    lt_div_iff₀ c, div_le_iff₀ c]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem bitWindow (n : ℕ) : Bit n ↔ ∃ k, window n k := by
  have c : (1:ℚ) ≤ catalan n := by exact_mod_cast catPos n
  have g : (0:ℚ) < catalan n := by linarith
  have B : (catalan n:ℚ) ≤ 4^n := by
    have t : 1 ≤ W n := by linarith [above n,(Nat.cast_nonneg n : (0:ℚ) ≤ n)]
    rw [W, ← one_pow 2 (M:=ℚ), sq_le_sq₀ (by norm_num) (by positivity),
      le_div_iff₀ g,one_mul] at t
    exact t
  constructor
  · rintro ⟨r,hr⟩
    have u : (2:ℚ)^r < 2^(2*n) := by rw [← power]; linarith [hr.1]
    have v : r < 2*n := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp u
    exact ⟨2*n-r-1,(convertWindow (by omega : 2*n-r-1+r+1 = 2*n)).mpr hr⟩
  · rintro ⟨k,hk⟩
    have t : W n ≤ (4:ℚ)^(2*n) := by
      rw [W, mul_comm 2 n, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) c) _
    have u := hk.1.trans_le t
    have v : k < 2*n := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 4)).mp u
    exact ⟨2*n-k-1,(convertWindow (by omega : k+(2*n-k-1)+1 = 2*n)).mp hk⟩

theorem small {n : ℕ} (h : Bit n) : 3 ≤ n := by
  by_contra! hn
  have m : Monotone catalan := by
    apply monotone_nat_of_le_succ
    intro j
    apply Nat.le_of_mul_le_mul_left _ (show 0 < j+2 by omega)
    rw [recurrence]
    exact Nat.mul_le_mul_right _ (by omega)
  have b := m (show n ≤ 2 by omega)
  rw [catalan_two] at b
  have c : (catalan n:ℚ) ≤ 2 := by exact_mod_cast b
  obtain ⟨r,ha,hb⟩ := h
  have r0 : r=0 := by
    by_contra e
    have z : (2:ℚ)^1 ≤ 2^r := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [r0,pow_zero] at ha hb
  have u : catalan n < 2 := by exact_mod_cast (show (catalan n:ℚ) < 2 by linarith)
  have z : (catalan n:ℚ) ≤ 1 := by exact_mod_cast (show catalan n ≤ 1 by omega)
  linarith

theorem exactly (n : ℕ) :
    Bit n ↔ ∃ k, cut (level k) ≤ n ∧ n < stop (level k) := by
  constructor
  · intro h
    have u := strict.monotone (small h)
    rw [show W 3 = 4096/25 by norm_num [W,catalan_three]] at u
    obtain ⟨k,a,b⟩ := (bitWindow n).mp h
    have t : 4 ≤ k := by
      by_contra! hn
      have d : (4:ℚ)^k ≤ 4^3 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    obtain ⟨j,rfl⟩ : ∃ j, k=j+4 := ⟨k-4,by omega⟩
    exact ⟨j,le_of_not_gt fun e => a.not_ge ((before _ _).mp e),(before _ _).mpr b⟩
  · rintro ⟨k,a,b⟩
    exact (bitWindow n).mpr ⟨k+4,(high _).trans_le (strict.monotone a),(before _ _).mp b⟩

theorem nonempty (k : ℕ) : cut (level k) < stop (level k) := by
  have h : 1 ≤ len k := by
    induction k with
    | zero => exact first.ge
    | succ k ih =>
      by_cases hk : k=0
      · subst k; exact second.ge
      · exact ih.trans (Wu k (by omega)).le
  unfold len width at h
  omega

theorem separated (k : ℕ) : stop (level k) < cut (level (k+1)) := by
  have p := mono (levelMono.monotone (Nat.zero_le k))
  rw [leftZero] at p
  have a := nonempty k
  let j := stop (level k) - 1
  have b : W j ≤ 16*level k/9 := prev (by change 1 ≤ stop (level k); omega)
  have u : (4:ℚ) ≤ j := by exact_mod_cast (show 4 ≤ j by unfold j; omega)
  have z : 4 * (2*(j:ℚ)+4)^2 ≤ 9 * (2*(j:ℚ)+1)^2 := by nlinarith
  have d : W (j+1) * 4 ≤ W j * 9 := by
    apply le_of_mul_le_mul_right _ (show 0 < (2*(j:ℚ)+1)^2 by positivity)
    rw [mul_right_comm _ 4,step]
    have h := mul_le_mul_of_nonneg_left z (wpos j).le
    linear_combination h
  rw [show j+1 = stop (level k) by unfold j; omega] at d
  rw [levelNext, before]
  linarith

#print axioms lower
#print axioms upper
#print axioms growth
#print axioms first
#print axioms second
#print axioms exactly
#print axioms nonempty
#print axioms separated
#print axioms Wu

end CatalanWindows
end
