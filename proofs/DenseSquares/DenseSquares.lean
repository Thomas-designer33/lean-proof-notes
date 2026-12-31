/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A231898. Squares with prescribed counts of ones and zeros.
  A long run of negative coefficients in a polynomial square gives
  a sublinear sufficient number of zeros by controlled borrowing.
-/
module
public import SquareWeight
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.ModEq

@[expose] public section
noncomputable section
namespace DenseSquares
open BitCycles SquareWeight Finset

/-- Counts in the ordinary binary expansion, without leading zeroes. -/
def Realizes (n m : ℕ) : Prop :=
  ∃ x : ℕ, 0 < x ∧ ones (x^2) = n ∧ zeros (x^2) = m

private theorem lenBlock (k x y : ℕ) (hx : x < 2^k) (hy : 0 < y) :
    len (x + 2^k*y) = k + len y := by
  have a := (Nat.digits_length_le_iff (by omega : 1 < 2) x).mpr hx
  have b := Nat.digits_append_zeroes_append_digits (n := x)
    (k := k-(Nat.digits 2 x).length) (by omega : 1 < 2) hy
  rw [Nat.add_sub_of_le a] at b
  unfold len
  rw [← b, List.length_append, List.length_append, List.length_replicate, Nat.add_sub_of_le a]

private theorem padding {n m x : ℕ} (hn : 0 < n) (hw : ones (x^2) = n)
    (hl : len (x^2) ≤ n+m) (hp : len (x^2)%2 = (n+m)%2) : Realizes n m := by
  have hx : 0 < x := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h, ones] at hw
    omega
  let t := (n+m-len (x^2))/2
  have h : 2*t + len (x^2) = n+m := by unfold t; omega
  refine ⟨2^t*x, by positivity, ?_⟩
  have e : (2^t*x)^2 = 0+2^(2*t)*x^2 := by
    rw [zero_add, mul_pow, ← pow_mul, Nat.mul_comm t]
  rw [zeros, e, lenBlock _ _ _ (by positivity) (by positivity), h,
    addBlock _ _ _ (by positivity), hw]
  simp [ones]

private theorem witness {n : ℕ} (hn : 3 ≤ n) (h4 : n ≠ 4) :
    ∃ y < 2^(n/2), score y + 1 = n := by
  have b : 0 < 2^(n/2) := by positivity
  by_cases e : n%2 = 1
  · refine ⟨M (n/2), Nat.sub_lt b (by omega), ?_⟩
    rw [evenFamily]
    omega
  · obtain ⟨a,c⟩ := oddFamily (show 3 ≤ n/2 by omega)
    refine ⟨short (n/2), Nat.sub_lt b (by omega), ?_⟩
    rw [score, c]
    omega

private theorem oddLength {n : ℕ} (hn : 3 ≤ n) (h4 : n ≠ 4) :
    ∃ x : ℕ, ones (x^2) = n ∧ len (x^2) = 2*n+1 := by
  obtain ⟨y, hy, e⟩ := witness hn h4
  have a : y^2 < 2^n := by
    apply lt_of_lt_of_le (Nat.pow_lt_pow_left hy (by omega : 2 ≠ 0))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have b : 2*y < 2^n := by
    have t : 2^(n/2+1) ≤ 2^n := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ'] at t
    omega
  have h : (2^n+y)^2 = y^2+2^n*(2*y+2^n*1) := by ring
  have one : ones 1 = 1 := by rw [low]; simp [ones]
  have twice : ones (2*y) = ones y := by rw [low]; simp
  have size : len 1 = 1 := lengthEq 1 0 (by norm_num) (by norm_num)
  refine ⟨2^n+y, ?_, ?_⟩
  · rw [h, addBlock _ _ _ a, addBlock _ _ _ b, one, twice]
    unfold score at e
    omega
  · rw [h, lenBlock _ _ _ a (by positivity), lenBlock _ _ _ b (by omega), size]
    omega

private theorem evenLength {n : ℕ} (hn : 3 ≤ n) :
    ones ((M n)^2) = n ∧ len ((M n)^2) = 2*n := by
  have m := evenFamily n
  rw [score, full] at m
  refine ⟨by omega, ?_⟩
  have h : 2^(n-1)*2 = 2^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have u : 4 ≤ 2^(n-1) := Nat.pow_le_pow_right (by omega : 0 < 2) (show 2 ≤ n-1 by omega)
  have a : 2^n = M n + 1 := by unfold M; omega
  have b : 2^n = (2^n-2)+2 := by omega
  have eq : (M n)^2 = 1 + 2^n * (2^n-2) := by nlinarith
  have c := lengthEq (2^n-2) (n-1) (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega)
  rw [eq, lenBlock _ _ _ (by omega) (by omega), c]
  omega

/-- A direct linear bound, also valid below the asymptotic regime. -/
theorem linearBound {n m : ℕ} (hn : 3 ≤ n) (h4 : n ≠ 4) (h : n ≤ m) : Realizes n m := by
  by_cases hp : (n+m)%2 = 0
  · obtain ⟨a,b⟩ := evenLength hn
    exact padding (by omega) a (by omega) (by omega)
  · obtain ⟨x,a,b⟩ := oddLength hn h4
    exact padding (by omega) a (by omega) (by omega)

#print axioms linearBound

/- Base B coefficients of the square of a geometric sum. -/

def geom (B p : ℕ) := ∑ i ∈ range p, B^i

private def block (B p : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range p, f i * B^i

private def down (p i : ℕ) := p-1-i

private theorem geom_succ (B p : ℕ) : geom B (p+1) = geom B p + B^p :=
  sum_range_succ _ _

private theorem carry (B p : ℕ) : 1+B*geom B p = B^p+geom B p := by
  induction p with
  | zero => simp [geom]
  | succ p ih =>
    rw [geom_succ, pow_succ, mul_add, ← add_assoc, ih]
    ring

private theorem down_succ (B p : ℕ) :
    block B (p+1) (down (p+1)) = p+B*block B p (down p) := by
  unfold block
  rw [sum_range_succ', mul_sum, add_comm]
  simp only [down, Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show p-(i+1)=p-1-i by omega, pow_succ]
  ring

private theorem down_add (B p : ℕ) :
    block B (p+1) (down (p+1)) = block B p (down p)+geom B p := by
  unfold block geom
  rw [sum_range_succ, ← sum_add_distrib]
  simp only [down, Nat.add_sub_cancel, Nat.sub_self, zero_mul, add_zero]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show p-i=(p-1-i)+1 by omega, add_mul, one_mul]

private theorem triangle (B p : ℕ) :
    B * geom B p ^ 2 =
      block B p id + p*B^p + B^(p+1)*block B p (down p) := by
  induction p with
  | zero => simp [block, geom]
  | succ p ih =>
    have step : block B p (down p)+2*geom B p+B^p =
        p+1+B*block B (p+1) (down (p+1)) := by
      calc
        _ = block B (p+1) (down (p+1)) + (B^p+geom B p) := by rw [down_add]; ring
        _ = _ := by
          rw [← carry]
          conv_lhs => rw [down_succ]
          conv_rhs => rw [down_add]
          ring
    have up : block B (p+1) id = block B p id + p*B^p := sum_range_succ _ _
    calc
      _ = B * geom B p ^ 2 + B^(p+1)*(2*geom B p+B^p) := by
        rw [geom_succ, pow_succ]; ring
      _ = block B (p+1) id + B^(p+1)*(block B p (down p)+2*geom B p+B^p) := by
        rw [ih, up]; ring
      _ = _ := by rw [step, pow_succ B (p+1)]; ring

private theorem block_info (k p : ℕ) (f : ℕ → ℕ) (hf : ∀ i < p, f i < 2^k) :
    block (2^k) p f < 2^(k*p) ∧
      ones (block (2^k) p f) = ∑ i ∈ range p, ones (f i) := by
  induction p with
  | zero => simp [block, ones]
  | succ p ih =>
    obtain ⟨b,w⟩ := ih (fun i hi => hf i (by omega))
    have e : block (2^k) (p+1) f = block (2^k) p f + 2^(k*p) * f p := by
      unfold block
      rw [sum_range_succ, pow_mul, mul_comm (f p)]
    rw [e, addBlock _ _ _ b, w, sum_range_succ]
    refine ⟨?_, rfl⟩
    have t := Nat.mul_le_mul_left (2^(k*p)) (show f p+1 ≤ 2^k from hf p (by omega))
    rw [mul_add, mul_one] at t
    rw [mul_add, mul_one, pow_add]
    omega

private def digit (B v : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  B-(v+1)+f i+(if i=0 then 1 else 0)

private theorem normalize {B p v : ℕ} (hp : 0 < p) (hv : v < B) (f : ℕ → ℕ) :
    block B p (digit B v f) + v*geom B p = B^p + block B p f := by
  have e : block B p (digit B v f) = (B-(v+1))*geom B p+block B p f+1 := by
    unfold block digit geom
    simp_rw [add_mul, sum_add_distrib]
    rw [← mul_sum]
    simp [ite_mul, hp]
  apply Nat.add_right_cancel (m := geom B p)
  rw [e, add_right_comm (B^p), ← carry]
  have h := Nat.sub_add_cancel (show v+1 ≤ B from hv)
  nlinarith [congrArg (· * geom B p) h]

def root (a b B p : ℕ) := a*B^(p+1)+b-B*geom B p

private theorem layout {a b B p : ℕ} (hp : 0 < p) (ha : 0 < a)
    (haB : 2*a < B) (hbB : 2*b < B) :
    (root a b B p)^2 = b^2 + B *
      (block B p (digit B (2*b) id) + B^p *
        ((2*a*b+p-1) + B * (block B p (digit B (2*a) (down p)) + B^p * (a^2-1)))) := by
  have h : geom B p ≤ B^p := by nlinarith [carry B p]
  have hb : B*geom B p ≤ a*B^(p+1)+b := by
    rw [pow_succ']
    have t := Nat.mul_le_mul_right (B*B^p) (show 1 ≤ a from ha)
    nlinarith
  have e : root a b B p + B*geom B p = a*B^(p+1)+b := Nat.sub_add_cancel hb
  have c := Nat.sub_add_cancel (show 1 ≤ 2*a*b+p by omega)
  have u := Nat.sub_add_cancel (show 1 ≤ a^2 by nlinarith)
  have t := normalize hp hbB id
  have s := normalize hp haB (down p)
  apply Nat.add_right_cancel (m := 2*(a*B^(p+1)+b)*(B*geom B p))
  calc
    _ = (a*B^(p+1)+b)^2 + (B*geom B p)^2 := by rw [← e]; ring
    _ = _ := by
      rw [show (B*geom B p)^2 = B*(B*geom B p^2) by ring, triangle, pow_succ B p]
      nlinarith only [congrArg (B * ·) t, congrArg (B^2*B^p * ·) s,
        congrArg (B*B^p * ·) c, congrArg ((B*B^p)^2 * ·) u]

private theorem digitBound {B p v : ℕ} (h : p < v) (hv : v < B)
    {f : ℕ → ℕ} (hf : ∀ i < p, f i < p) :
    ∀ i < p, digit B v f i < B := by
  intro i hi
  have := hf i hi
  unfold digit
  split <;> omega

private theorem weightShift (x r : ℕ) : ones (x*2^r) = ones x := by
  have e := addBlock r 0 x (by positivity)
  rw [mul_comm]
  simpa [show ones 0 = 0 by simp [ones]] using e

private theorem smallWeight (x : ℕ) : ones x ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hx : x = 0
    · simp [hx, ones]
    have t := ih (x/2) (by omega)
    rw [low]
    omega

/-- The complement of a dense digit has just two disjoint blocks. -/
private theorem digitWeight {A r k c d x : ℕ} (ha : 0 < A)
    (hc : c < 2^(r+1))
    (he : x + 2*(A*2^r) + 1 = 2^k + c) (hd : d+1 = c) :
    ones x + (r+1+ones (A-1)) = k + ones d := by
  have z := complement (r+1) (2^(r+1)-c) d (by omega)
  have u := addBlock (r+1) (2^(r+1)-c) (A-1) (by omega)
  have e : x + ((2^(r+1)-c) + 2^(r+1)*(A-1)) + 1 = 2^k := by
    have a := Nat.sub_add_cancel ha
    have b := Nat.sub_add_cancel hc.le
    rw [pow_succ'] at b ⊢
    nlinarith [congrArg (· * (2*2^r)) a]
  have f := complement _ _ _ e
  omega

def lowExtra (p : ℕ) := ∑ i ∈ range p, ones (i-1)

def bonus (i : ℕ) : ℕ := if i = 0 then 1 else 0

def highExtra (p : ℕ) := ∑ i ∈ range (p-1), ones (p-2-i + bonus i)

private def lo (k p t : ℕ) := block (2^k) p (digit (2^k) (2*2^t) id)

private def hi (k p r A : ℕ) := block (2^k) p (digit (2^k) (2*(A*2^r)) (down p))

private theorem lowInfo {k p t : ℕ} (ht : p ≤ t) (h : 2*2^t < 2^k) :
    lo k p t < 2^(k*p) ∧ ones (lo k p t)+p*(t+1) = p*k+lowExtra p := by
  have ht' : p < 2^(t+1) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := t+1))
  have hv : p < 2*2^t := by simpa [pow_succ'] using ht'
  let f := digit (2^k) (2*2^t) id
  obtain ⟨b,w⟩ := block_info k p f (digitBound hv h (fun _ hi' => hi'))
  refine ⟨b, ?_⟩
  have a (i : ℕ) (u : i < p) : ones (f i)+(t+1) = k+ones (i-1) := by
    have e := digitWeight (A := 1) (x := f i) (k := k) (r := t)
      (c := i + bonus i) (d := i-1) (by omega)
      (by unfold bonus; split <;> omega)
      (by unfold f digit bonus; simp only [id_eq, one_mul]; split <;> omega)
      (by unfold bonus; split <;> omega)
    simpa [show ones 0 = 0 by simp [ones]] using e
  have s := sum_congr (s₁ := range p) rfl (fun i hi' => a i (mem_range.mp hi'))
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at s
  change ones (block _ _ f) + _ = _
  rw [w]
  simpa [lowExtra, mul_add] using s

private theorem highInfo {k p r A : ℕ} (hp : 4 ≤ p) (hr : p ≤ r) (ha : 0 < A)
    (h : 2*(A*2^r) < 2^k) :
    hi k p r A < 2^(k*p) ∧
    ones (hi k p r A)+(p-1)*(r+1+ones (A-1))+ones A = p*k+highExtra p := by
  have u : p < 2^(r+1) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := r+1))
  have hv : p < 2*(A*2^r) := by
    rw [pow_succ'] at u
    nlinarith [Nat.mul_le_mul_right (2^r) ha]
  let f := digit (2^k) (2*(A*2^r)) (down p)
  obtain ⟨b,w⟩ := block_info k p f (digitBound hv h (by intro i _; unfold down; omega))
  refine ⟨b, ?_⟩
  have a (i : ℕ) (v : i < p-1) :
      ones (f i)+(r+1+ones (A-1)) = k+ones (p-2-i+bonus i) := by
    apply digitWeight (c := down p i + bonus i) ha
    · unfold down bonus
      split <;> omega
    · unfold f digit bonus
      omega
    · unfold down bonus
      split <;> omega
  have s := sum_congr (s₁ := range (p-1)) rfl (fun i hi' => a i (mem_range.mp hi'))
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at s
  have l := complement k (f (p-1)) (A*2^(r+1)) (by
    unfold f digit down
    rw [show A*2^(r+1) = 2*(A*2^r) by ring]
    split <;> omega)
  rw [weightShift] at l
  have t : ∑ i ∈ range p, ones (f i) =
      ∑ i ∈ range (p-1), ones (f i) + ones (f (p-1)) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega)] using
      sum_range_succ (fun i => ones (f i)) (p-1)
  change ones (block _ _ f) + _ + _ = _
  rw [w, t, highExtra]
  nlinarith [congrArg (· * k) (Nat.sub_add_cancel (show 1 ≤ p by omega))]

private theorem topInfo {A : ℕ} (ha : 2 ≤ A) (r : ℕ) :
    0 < (A*2^r)^2 - 1 ∧ ones ((A*2^r)^2 - 1) = 2*r + ones (A^2-1) ∧
    len ((A*2^r)^2 - 1) = 2*r + len (A^2-1) := by
  have a : 0 < A^2-1 := Nat.sub_pos_of_lt (by nlinarith)
  have b : 0 < 2^(2*r) := by positivity
  have u : M (2*r) < 2^(2*r) := Nat.sub_lt b (by omega)
  have e : (A*2^r)^2 - 1 = M (2*r) + 2^(2*r)*(A^2-1) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm r]
    unfold M
    have h := Nat.sub_add_cancel (show 1 ≤ A^2 by omega)
    have t := Nat.sub_add_cancel b
    have c := congrArg (fun x => 2^(2*r)*x) h
    have d : A^2*2^(2*r) = 2^(2*r)-1 + 2^(2*r)*(A^2-1)+1 := by nlinarith only [t,c]
    omega
  rw [e, addBlock _ _ _ u, full, lenBlock _ _ _ u a]
  exact ⟨by positivity, rfl, rfl⟩

private theorem sideBounds {k p r t A : ℕ} (hp : 4 ≤ p)
    (kr : r ≤ 2*p) (kt : t ≤ 2*p) (hk : 6*p ≤ k) (a : A ≤ 5) :
    2*(A*2^r) < 2^k ∧ 2*2^t < 2^k ∧ (2^t)^2 < 2^k := by
  have x : 2^(r+4) ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
  have y : 2^(t+2) ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_add] at x y
  rw [← pow_mul]
  refine ⟨?_, ?_, Nat.pow_lt_pow_right (by omega) (by omega)⟩
  · nlinarith [Nat.one_le_two_pow (n := r), Nat.mul_le_mul_right (2^r) a]
  · nlinarith [Nat.one_le_two_pow (n := t)]

private theorem middleInfo {k p r t A : ℕ} (hp : 4 ≤ p)
    (hr : p ≤ r) (kr : r ≤ 2*p) (kt : t ≤ 2*p) (hk : 6*p ≤ k) (a : A ≤ 5) :
    2*(A*2^r)*2^t+p-1 < 2^k ∧
    ones (2*(A*2^r)*2^t+p-1) = ones (p-1) + ones A := by
  have e : 2*(A*2^r)*2^t+p-1 = p-1+2^(r+t+1)*A := by
    rw [Nat.add_sub_assoc (show 1 ≤ p by omega), pow_succ, pow_add]
    ring
  have h : p-1 < 2^(r+t+1) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := r+t+1))
  rw [e, addBlock _ _ _ h]
  have x : 2^(r+t+1+3) ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_add _ _ 3] at x
  exact ⟨by nlinarith [Nat.mul_le_mul_left (2^(r+t+1)) a], rfl⟩

def offset (p A : ℕ) := 1 + ones (A^2-1) + ones (p-1) + lowExtra p + highExtra p

private theorem extraBound {p A : ℕ} (hp : 4 ≤ p) (ha : A ≤ 5) :
    offset p A ≤ 4*p^2 := by
  have hl : lowExtra p ≤ p*p := by
    simpa [lowExtra] using (sum_le_sum (s := range p) (f := fun i => ones (i-1)) (g := fun _ => p)
      (fun i hi' => (smallWeight _).trans (by have := mem_range.mp hi'; omega)))
  have hh : highExtra p ≤ (p-1)*p := by
    simpa [highExtra] using (sum_le_sum (s := range (p-1)) (f := fun i => ones (p-2-i+bonus i))
      (g := fun _ => p) (fun i _ => (smallWeight _).trans (by unfold bonus; split <;> omega)))
  unfold offset
  have a : A^2-1 ≤ 24 := by
    have : A^2 ≤ 25 := by nlinarith
    omega
  nlinarith [smallWeight (A^2-1), smallWeight (p-1), Nat.sub_le p 1]

/-- The weight and length of the polynomial square. The two controls r,t
adjust the weight, while the leading multiplier fixes the length parity. -/
theorem counts {p k r t A : ℕ} (hp : 4 ≤ p) (hr : p ≤ r) (kr : r ≤ 2*p)
    (ht : p ≤ t) (kt : t ≤ 2*p) (hk : 6*p ≤ k)
    (ha : 2 ≤ A) (ua : A ≤ 5) (wa : ones (A-1) = 1) :
    let x := root (A*2^r) (2^t) (2^k) p
    ones (x^2) + p*(r+t) + (3*p-2) = 2*p*k+3*r+offset p A ∧
      len (x^2) = 2*(p+1)*k + 2*r + len (A^2-1) := by
  obtain ⟨a,b,c⟩ := sideBounds hp kr kt hk ua
  obtain ⟨l,lw⟩ := lowInfo ht b
  obtain ⟨u,uw⟩ := highInfo hp hr (by omega : 0 < A) a
  obtain ⟨m,mw⟩ := middleInfo hp hr kr kt hk ua
  obtain ⟨top,tw,ts⟩ := topInfo ha r
  have bot : ones ((2^t)^2) = 1 := by
    rw [← pow_mul]
    simpa [show ones 1 = 1 by rw [low]; simp [ones]] using weightShift 1 (t*2)
  have lay := layout (by omega : 0 < p) (by positivity) a b
  rw [← pow_mul (2:ℕ) k p] at lay
  change _ = (2^t)^2 + 2^k *
    (lo k p t + 2^(k*p) * ((2*(A*2^r)*2^t+p-1) +
      2^k * (hi k p r A + 2^(k*p) * ((A*2^r)^2-1)))) at lay
  dsimp only
  rw [lay]
  constructor
  · rw [addBlock _ _ _ c, addBlock _ _ _ l, addBlock _ _ _ m, addBlock _ _ _ u, bot, mw, tw]
    rw [wa] at uw
    unfold offset
    nlinarith only [lw, uw, Nat.sub_add_cancel (show 2 ≤ 3*p by omega),
      congrArg (· * (r+2)) (Nat.sub_add_cancel (show 1 ≤ p by omega))]
  · rw [lenBlock _ _ _ c (by positivity), lenBlock _ _ _ l (by positivity),
        lenBlock _ _ _ m (by positivity), lenBlock _ _ _ u top, ts]
    ring

#print axioms counts

/-- Multiplication by 3 is invertible modulo p = 3h+1. The extra low
shift t changes by just one to give the desired length of the blocks. -/
private theorem tune {p h n F : ℕ} (hp : 4 ≤ p) (ph : p = 3*h+1)
    (hn : 16*p^2 ≤ n) (hf : F ≤ 4*p^2) :
    ∃ r t k : ℕ, p ≤ r ∧ r < 2*p ∧ p ≤ t ∧ t ≤ p+1 ∧ 6*p ≤ k ∧
      n + p*(r+t) + (3*p-2) = 2*p*k+3*r+F := by
  let N := n+(3*p-2)-F
  have nb : 12*p^2 ≤ N := by unfold N; omega
  let c := (2*h+1)*N
  let r := p + c%p
  have rb : p ≤ r ∧ r < 2*p := by
    have := Nat.mod_lt c (by omega : 0 < p)
    unfold r
    omega
  have res : r ≡ c [MOD p] := by
    rw [show r = p+c%p from rfl, Nat.modulus_add_modEq_iff]
    exact Nat.mod_modEq _ _
  have res3 : 3*r ≡ N [MOD p] := by
    apply (res.mul_left 3).trans
    rw [show 3*c = N + (2*N)*p by unfold c; rw [ph]; ring, Nat.add_mul_modulus_modEq_iff]
  have nr : 3*r ≤ N := by nlinarith [rb.2]
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' nr).mp res3
  have eq : N = 3*r+p*q := by omega
  have hb : 10*p ≤ q := by
    by_contra! bad
    nlinarith [rb.2, Nat.mul_le_mul_left p bad.le]
  let t := p+(q+p+r)%2
  let k := (q+t+r)/2
  have tb : p ≤ t ∧ t ≤ p+1 := by unfold t; omega
  have e : 2*k = q+r+t := by unfold k t; omega
  refine ⟨r,t,k,rb.1,rb.2,tb.1,tb.2,by omega,?_⟩
  have v : N+F = n+(3*p-2) := by unfold N; omega
  nlinarith only [v, eq, congrArg (p * ·) e]

private theorem lead (L : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ A ≤ 5 ∧ ones (A-1) = 1 ∧
      len (A^2-1) ≤ 5 ∧ len (A^2-1)%2 = L%2 := by
  have w (i : ℕ) : ones (1*2^i) = 1 := by
    rw [weightShift, low]
    simp [ones]
  by_cases e : L%2 = 0
  · have a : len (3^2-1) = 4 := lengthEq _ 3 (by norm_num) (by norm_num)
    exact ⟨3, by omega, by omega, w 1, by omega, by omega⟩
  · have a : len (5^2-1) = 5 := lengthEq _ 4 (by norm_num) (by norm_num)
    exact ⟨5, by omega, by omega, w 2, by omega, by omega⟩

private theorem lengthBudget {p k n r t F l : ℕ} (hp : 4 ≤ p) (hr : r < 2*p)
    (ht : t ≤ p+1) (hl : l ≤ 5)
    (e : n + p*(r+t) + (3*p-2) = 2*p*k+3*r+F) :
    p*(2*(p+1)*k + 2*r + l) ≤ p*n+n+5*p^3 := by
  have s : p^2*(r+t) ≤ 3*p^3 := by
    have h : r+t ≤ 3*p := by omega
    nlinarith only [Nat.mul_le_mul_left (p^2) h]
  have u : 4*p^2+9*p ≤ 2*p^3 := by
    have c : 9*p ≤ 4*p^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (p^2) hp]
  have a := Nat.mul_le_mul_left p ht
  have b := Nat.mul_le_mul_left p hl
  have d := Nat.mul_le_mul_left (p+1) (Nat.sub_le (3*p) 2)
  nlinarith only [a,b,d,s,u,congrArg ((p+1) * ·) e, Nat.zero_le (p*F), Nat.zero_le r, Nat.zero_le F]

/-- A tunable sufficient number of zeros. -/
theorem budget {n m p h : ℕ} (hp : 4 ≤ p) (ph : p = 3*h+1)
    (hn : 16*p^2 ≤ n) (hm : n+5*p^3 ≤ p*m) : Realizes n m := by
  obtain ⟨A,ha,ua,wa,la,pa⟩ := lead (n+m)
  obtain ⟨r,t,k,hr,kr,ht,kt,hk,e⟩ := tune hp ph hn (extraBound hp ua)
  obtain ⟨hw,hl⟩ := counts hp hr kr.le ht (by omega) hk ha ua wa
  have w : ones ((root (A*2^r) (2^t) (2^k) p)^2) = n := by omega
  have u := lengthBudget hp kr kt la e
  apply padding (by nlinarith : 0 < n) w
  · rw [hl]
    exact le_of_mul_le_mul_left (by linarith : p*(2*(p+1)*k + 2*r + len (A^2-1)) ≤ p*(n+m))
      (by omega)
  · rw [hl, show 2*(p+1)*k=2*((p+1)*k) by ring]
    omega

#print axioms budget

/-- Choose the last scale p = 1 mod 3 with 4 p^3 ≤ n by well-ordering. -/
private theorem scale {n : ℕ} (hn : 256 ≤ n) :
    ∃ p h : ℕ, 4 ≤ p ∧ p = 3*h+1 ∧ 4*p^3 ≤ n ∧ n < 22*p^3 := by
  have ex : ∃ h : ℕ, n < 4*(3*h+4)^3 := by
    refine ⟨n, ?_⟩
    have a := Nat.pow_le_pow_right (by omega : 0 < 3*n+4) (by omega : 1 ≤ 3)
    rw [pow_one] at a
    omega
  let h := Nat.find ex
  have hi : n < 4*(3*h+4)^3 := Nat.find_spec ex
  have hpos : 0 < h := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad] at hi
    norm_num at hi
    omega
  let p := 3*h+1
  have hp : 4 ≤ p := by unfold p; omega
  have lo : 4*p^3 ≤ n := by
    have a : ¬ n < 4*(3*(h-1)+4)^3 := Nat.find_min ex (show h-1 < h by omega)
    rw [show 3*(h-1)+4=p by unfold p; omega] at a
    omega
  refine ⟨p,h,hp,rfl,lo,?_⟩
  rw [show 3*h+4=p+3 by unfold p; omega] at hi
  have b := Nat.pow_le_pow_left (show 4*(p+3) ≤ 7*p by omega) 3
  nlinarith

/-- Every admissible number of ones has a sublinear threshold for the
number of zeros. The condition is cubed so the whole statement is integral. -/
theorem sublinear {n m : ℕ} (hn : 3 ≤ n) (h4 : n ≠ 4) (hm : 256*n^2 ≤ m^3) :
    Realizes n m := by
  by_cases small : n < 256
  · apply linearBound hn h4
    by_contra! bad
    have e := Nat.pow_le_pow_left bad.le 3
    nlinarith [Nat.mul_lt_mul_of_pos_right small (show 0 < n^2 by positivity)]
  obtain ⟨p,h,hp,ph,lo,hi'⟩ := scale (le_of_not_gt small)
  apply budget hp ph
  · nlinarith [Nat.mul_le_mul_left (p^2) hp]
  · have key : 9*n ≤ 4*(p*m) := by
      by_contra! bad
      have a := Nat.pow_le_pow_left bad.le 3
      have b := Nat.mul_le_mul_left (p^3) hm
      have c := Nat.mul_lt_mul_of_pos_right hi' (show 0 < n^2 by positivity)
      nlinarith only [a,b,c]
    omega

/-- The least threshold itself, including the convention that it may be zero. -/
theorem threshold {n : ℕ} (hn : 3 ≤ n) (h4 : n ≠ 4) :
    ∃ k ≤ n, (k-1)^3 < 256*n^2 ∧
      ∀ d : ℕ, (∀ m ≥ d, Realizes n m) ↔ k ≤ d := by
  classical
  have ex : ∃ d : ℕ, ∀ m ≥ d, Realizes n m := ⟨n, fun _ h => linearBound hn h4 h⟩
  let k := Nat.find ex
  have minimal (d : ℕ) : (∀ m ≥ d, Realizes n m) ↔ k ≤ d :=
    ⟨fun h => Nat.find_min' ex h, fun h m hm => Nat.find_spec ex m (h.trans hm)⟩
  refine ⟨k, (minimal n).mp (fun _ h => linearBound hn h4 h), ?_, minimal⟩
  by_contra! bad
  have pos : 0 < k := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e] at bad
    norm_num at bad
    omega
  have e := (minimal (k-1)).mp (fun m hm => sublinear hn h4
    (bad.trans (Nat.pow_le_pow_left hm 3)))
  omega

#print axioms sublinear
#print axioms threshold

/-- For any fixed positive denominator s, the fraction 1/s of n suffices
as soon as n reaches 256 s³. -/
theorem anyFraction {s n m : ℕ} (hs : 0 < s) (hn : 256*s^3 ≤ n) (hm : n ≤ s*m) :
    Realizes n m := by
  have b : 1 ≤ s^3 := Nat.one_le_pow _ _ hs
  apply sublinear (by omega) (by omega)
  apply le_of_mul_le_mul_left _ (show 0 < s^3 by positivity)
  nlinarith only [Nat.mul_le_mul_left (n^2) hn, Nat.pow_le_pow_left hm 3]

#print axioms anyFraction

end DenseSquares
end
end
