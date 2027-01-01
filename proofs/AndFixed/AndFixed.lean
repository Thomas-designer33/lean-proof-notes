/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The fixed points of the greedy binary AND permutation (A316385).
  Each nontrivial fixed point has exactly one trailing zero.
-/
module
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace AndFixed


/-- Indices start at one. Index zero is unused. -/
structure Legal (b : ℕ → ℕ) : Prop where
  pos : ∀ n, 0 < n → 0 < b n
  inj : ∀ i j, 0 < i → 0 < j → b i = b j → i = j
  bits : ∀ n, 0 < n → b n &&& b (2*n) = b n

def Least (b : ℕ → ℕ) : Prop :=
  Legal b ∧ ∀ c, Legal c → ∀ n, 0 < n →
    (∀ i, 0 < i → i < n → c i = b i) → b n ≤ c n

def a (n : ℕ) : ℕ :=
  if n < 2 then n
  else if n%2 = 0 then 2^(Nat.log 2 n) + a (n/2)
  else 2^(Nat.log 2 n)/2 + n/2
termination_by n
decreasing_by omega

theorem start : a 1 = 1 := by rw [a]; rfl

def band (p x : ℕ) := p ≤ x ∧ x < 2*p

theorem locate {n : ℕ} (hn : 0 < n) : band (2^Nat.log 2 n) n := by
  refine ⟨Nat.pow_log_le_self _ hn.ne',?_⟩
  simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by omega : 1 < 2) n

theorem log_band {k n : ℕ} (h : band (2^k) n) : Nat.log 2 n = k :=
  Nat.log_eq_of_pow_le_of_lt_pow h.1 (by rw [pow_succ']; exact h.2)

theorem even_step {k x : ℕ} (h : band (2^k) x) :
    a (2*x) = 2*2^k + a x := by
  have hp : 0 < (2:ℕ)^k := Nat.pow_pos (by omega)
  have hh : band (2^(k+1)) (2*x) := by rw [pow_succ']; unfold band at *; omega
  unfold band at h
  rw [a,ite_eq_right (by omega),ite_eq_left (by omega),log_band hh,pow_succ',
    show 2*x/2=x by omega]

theorem odd_step {k x : ℕ} (h : band (2^k) x) :
    a (2*x+1) = 2^k + x := by
  have hp : 0 < (2:ℕ)^k := Nat.pow_pos (by omega)
  have hh : band (2^(k+1)) (2*x+1) := by rw [pow_succ']; unfold band at *; omega
  unfold band at h
  rw [a,ite_eq_right (by omega),ite_eq_right (by omega),log_band hh,pow_succ']
  omega

/-- Odd positions fill the lower half of a binary length class in order.
Even positions fill the upper half in the order of the preceding class. -/
theorem forward {k n : ℕ} (h : band (2^k) n) : band (2^k) (a n) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h ⊢
    have : n = 1 := by unfold band at h; omega
    rw [this,start]
    exact this ▸ h
  | succ k ih =>
    rw [pow_succ'] at h ⊢
    have hx : band (2^k) (n/2) := by unfold band at *; omega
    have hy := ih hx
    have split : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
    rcases split with he|he
    · rw [he,even_step hx]
      unfold band at *
      omega
    · rw [he,odd_step hx]
      unfold band at *
      omega

theorem cover {k y : ℕ} (h : band (2^k) y) :
    ∃ n, band (2^k) n ∧ a n = y := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero] at h ⊢
    have : y = 1 := by unfold band at h; omega
    exact ⟨y,h,by rw [this,start]⟩
  | succ k ih =>
    rw [pow_succ'] at h ⊢
    by_cases hl : y < 3*2^k
    · have hx : band (2^k) (y-2^k) := by unfold band at *; omega
      refine ⟨2*(y-2^k)+1,by unfold band at *; omega,?_⟩
      rw [odd_step hx]
      unfold band at h
      omega
    · have hx : band (2^k) (y-2*2^k) := by unfold band at *; omega
      obtain ⟨x,hx',he⟩ := ih hx
      refine ⟨2*x,by unfold band at *; omega,?_⟩
      rw [even_step hx',he]
      unfold band at h
      omega

theorem unique_in_band {k i j : ℕ} (hi : band (2^k) i) (hj : band (2^k) j)
    (he : a i = a j) : i = j := by
  let s := Set.Ico (2^k : ℕ) (2*2^k)
  have hm : Set.MapsTo a s s := fun _ h => forward (k:=k) h
  have hs : Set.SurjOn a s s := fun _ h => cover (k:=k) h
  have hb := ((Set.finite_Ico _ _).surjOn_iff_bijOn_of_mapsTo hm).mp hs
  exact hb.injOn hi hj he

theorem earlier {k y : ℕ} (hy : 0 < y) (hl : y < 2^k) :
    ∃ i, 0 < i ∧ i < 2^k ∧ a i = y := by
  obtain ⟨i,hi,he⟩ := cover (locate hy)
  have hk : Nat.log 2 y < k := by
    by_contra! hn
    exact (not_le.mpr hl) ((Nat.pow_le_pow_right (by omega : 0 < 2) hn).trans (locate hy).1)
  have hlt := Nat.pow_le_pow_right (by omega : 0 < 2) (show Nat.log 2 y + 1 ≤ k by omega)
  rw [pow_succ'] at hlt
  exact ⟨i,lt_of_lt_of_le (Nat.pow_pos (by omega)) hi.1,hi.2.trans_le hlt,he⟩

theorem low_bits {k x : ℕ} (hx : x < 2^k) (y : ℕ) : x &&& y = x &&& (y % 2^k) := by
  have hh : x &&& y < 2^k := lt_of_le_of_lt Nat.and_le_left hx
  calc
    _ = (x &&& y) % 2^k := (Nat.mod_eq_of_lt hh).symm
    _ = _ := by rw [Nat.and_mod_two_pow,Nat.mod_eq_of_lt hx]

theorem legal_a : Legal a := by
  constructor
  · intro n hn
    exact lt_of_lt_of_le (Nat.two_pow_pos _) (forward (locate hn)).1
  · intro i j hi hj he
    have ii := (log_band (forward (locate hi))).symm
    rw [he,log_band (forward (locate hj))] at ii
    have hh := locate hi
    rw [ii] at hh
    exact unique_in_band hh (locate hj) he
  · intro n hn
    have h := locate hn
    have hs := (forward h).2
    rw [even_step h,← pow_succ']
    rw [← pow_succ'] at hs
    rw [low_bits hs,Nat.add_mod_left,Nat.mod_eq_of_lt hs,Nat.and_self]


theorem least_a : Least a := by
  refine ⟨legal_a,?_⟩
  intro b hb n hn h
  have fresh (i : ℕ) (hi : 0 < i) (hl : i < n) : a i ≠ b n :=
    fun he => hl.ne (hb.inj i n hi hn ((h i hi hl).trans he))
  have first := hb.pos n hn
  have step : ∀ k, band (2^k) n → a n ≤ b n := by
    intro k hn'
    have bound : 2^k ≤ b n := by
      by_contra! lt
      obtain ⟨i,hi,hl,he⟩ := earlier first lt
      exact fresh i hi (hl.trans_le hn'.1) he
    cases k with
    | zero =>
      rw [pow_zero] at hn'
      have h1 : n = 1 := by unfold band at hn'; omega
      rw [h1,start]
      exact hb.pos 1 (by omega)
    | succ k =>
      rw [pow_succ'] at hn'
      have hx : band (2^k) (n/2) := by unfold band at *; omega
      have hp := Nat.two_pow_pos k
      have hsmall : 0 < n/2 ∧ n/2 < n := by unfold band at *; omega
      have alt : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
      rcases alt with he|he
      · have heq := (congrArg a he).trans (even_step hx)
        have bits := hb.bits _ hsmall.1
        rw [← he,h _ hsmall.1 hsmall.2] at bits
        have hh := (forward hx).2
        rw [← pow_succ'] at hh
        rw [low_bits hh] at bits
        have hl : a (n/2) ≤ b n % 2^(k+1) := bits ▸ Nat.and_le_right
        rw [Nat.mod_eq_sub_mod bound] at hl
        have ht := hl.trans (Nat.mod_le _ _)
        rw [pow_succ'] at bound ht
        omega
      · have heq := (congrArg a he).trans (odd_step hx)
        rw [pow_succ'] at bound
        by_contra! lt
        have hh : band (2^k) (b n-2^k) := by unfold band at *; omega
        apply fresh (2*(b n-2^k)+1) (by omega) (by omega)
        rw [odd_step hh]
        omega
  exact step _ (locate hn)

theorem agrees {b : ℕ → ℕ} (hb : Least b) {n : ℕ} (hn : 0 < n) : b n = a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    exact le_antisymm
      (hb.2 a legal_a n hn fun i hi h => (ih i h hi).symm)
      (least_a.2 b hb.1 n hn fun i hi h => ih i h hi)

/-- Doubling an index raises the upper endpoint by exactly the amount
added to its image. Thus the distance of the image from that endpoint
is invariant. Written as a sum to avoid truncated subtraction. -/
theorem gap {m q : ℕ} (hq : band (2^m) q) (t : ℕ) :
    a (2^t*q) + 2*2^m = 2^t*(2*2^m) + a q := by
  induction t with
  | zero => simp [add_comm]
  | succ t ih =>
    have ht : band (2^(t+m)) (2^t*q) := by
      rw [pow_add]
      refine ⟨Nat.mul_le_mul_left _ hq.1,?_⟩
      rw [mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left hq.2 (Nat.two_pow_pos _)
    rw [pow_succ',mul_assoc,even_step ht,pow_add]
    linarith only [ih]

theorem exponent {t k : ℕ} (hp : t ≠ 0) (h : 2^(t+1)-1 ∣ (2:ℕ)^(k+1)+1) :
    t = 1 ∧ ∃ j, k = 2*j := by
  let p := t+1
  let d := 2^p-1
  let r := (k+1)%p
  have hr : r < p := Nat.mod_lt _ (Nat.succ_pos t)
  have hu : 2^p ≡ 1 [MOD d] := by
    symm
    exact (Nat.modEq_iff_dvd' (Nat.two_pow_pos p)).2 (dvd_refl _)
  have hm : 2^(k+1) ≡ 2^r [MOD d] := by
    conv_lhs => rw [← Nat.div_add_mod (k+1) p, pow_add, pow_mul]
    simpa only [one_pow,one_mul] using (hu.pow ((k+1)/p)).mul_right (2^r)
  have hd : d ∣ 2^r+1 := Nat.modEq_zero_iff_dvd.mp
    ((hm.symm.add_right 1).trans h.modEq_zero_nat)
  have hl := Nat.le_of_dvd (Nat.succ_pos (2^r)) hd
  have hr' : r ≤ t := Nat.le_of_lt_succ hr
  have hu' := Nat.pow_le_pow_right (by omega : 0 < 2) hr'
  change 2^(t+1)-1 ≤ _ at hl
  rw [pow_succ] at hl
  have ht : t = 1 := by
    by_contra! hn
    have hh := Nat.pow_le_pow_right (by omega : 0 < 2) (show 2 ≤ t by omega)
    norm_num at hh
    omega
  subst t
  have he : r = 1 := by
    by_contra! hn
    have : r = 0 := by omega
    rw [this] at hl
    norm_num at hl
  refine ⟨rfl,(k+1)/2,?_⟩
  change (k+1)%2 = 1 at he
  omega

/-- The odd part is 2s+1, where s itself has leading bit 2^k.
The distance from the end of its block is the quotient below. -/
theorem obstruction {s k t : ℕ} (hs : band (2^k) s)
    (hf : a (2^t*(2*s+1)) = 2^t*(2*s+1)) :
    (2^(t+1)-1)*(4*2^k-(2*s+1)) = 2^(k+1)+1 := by
  have hq : band (2^(k+1)) (2*s+1) := by rw [pow_succ']; unfold band at *; omega
  have he := gap hq t
  rw [hf,odd_step hs,pow_succ'] at he
  have hd : 4*2^k-(2*s+1)+(2*s+1) = 4*2^k := by unfold band at hs; omega
  have hm := congrArg (fun x => 2^t*x) hd
  have hu : 2^(t+1)-1+1 = 2*2^t := by rw [pow_succ']; have := Nat.two_pow_pos t; omega
  have ht := congrArg (fun x => x*(4*2^k-(2*s+1))) hu
  rw [pow_succ' _ k]
  linarith only [he,hd,hm,ht]

def point (j : ℕ) := (5*4^j-2)/3

theorem point_eq (j : ℕ) : 3*point j + 2 = 5*4^j := by
  unfold point
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

theorem classified {n : ℕ} (hn : 0 < n) (hf : a n = n) : ∃ j, n = point j := by
  obtain ⟨t,q,hq,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨s,rfl⟩ := hq
  by_cases hz : s = 0
  · subst s
    have he := gap (m:=0) (q:=1) (by unfold band; norm_num) t
    norm_num [start] at he hf ⊢
    exact ⟨0,by rw [hf] at he; change 2^t = 1; omega⟩
  · have hs := locate (Nat.pos_of_ne_zero hz)
    have hp : t ≠ 0 := by
      rintro rfl
      rw [pow_zero,one_mul,odd_step hs] at hf
      unfold band at hs
      omega
    have he := obstruction hs hf
    obtain ⟨ht,j,hj⟩ := exponent (t:=t) (k:=Nat.log 2 s) hp ⟨_,he.symm⟩
    refine ⟨j+1,?_⟩
    have hx : 2^Nat.log 2 s = 4^j := by rw [hj,pow_mul]; rfl
    rw [pow_succ' _ (Nat.log 2 s),hx,ht] at he
    rw [ht,point,pow_succ]
    norm_num at he ⊢
    omega

theorem point_fixed (j : ℕ) : a (point j) = point j := by
  cases j with
  | zero => exact start
  | succ j =>
    have he := point_eq j
    have hn := point_eq (j+1)
    rw [pow_succ] at hn
    have hh : 2^(2*j) = 4^j := by rw [pow_mul]; rfl
    have hs : band (2^(2*j)) (point j) := by
      rw [hh]
      have : 0 < (4:ℕ)^j := Nat.pow_pos (by omega)
      unfold band
      omega
    have hq : band (2^(2*j+1)) (2*point j+1) := by rw [pow_succ']; unfold band at *; omega
    have hid : point (j+1) = 2*(2*point j+1) := by omega
    rw [hid,even_step hq,odd_step hs,pow_succ' _ (2*j),hh]
    omega

/-- The fixed points of the lexicographically least AND sequence are
precisely the terms of A020989, with offset zero in the parameter j. -/
theorem A316385 {b : ℕ → ℕ} (hb : Least b) {n : ℕ} (hn : 0 < n) :
    b n = n ↔ ∃ j : ℕ, n = (5*4^j-2)/3 := by
  rw [agrees hb hn]
  exact ⟨classified hn,fun ⟨j,hj⟩ => hj.symm ▸ point_fixed j⟩

#print axioms cover
#print axioms least_a
#print axioms agrees
#print axioms gap
#print axioms exponent
#print axioms obstruction
#print axioms classified
#print axioms point_fixed
#print axioms A316385

end AndFixed
end
