/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Recurrences at every starting vertex of a three-row strip.
  A213954. The lag-four term must follow the same starting vertex.
-/
module
public import ThreeRowPaths

@[expose] public section
namespace ThreeRowStarts
noncomputable section
open ThreeRowPaths

variable {a b n : ℕ} {r : ℤ}

/-- a columns to the left, b to the right. The starting column is zero-based. -/
def start (r : ℤ) (a b : ℕ) : ℤ :=
  (count (grid (a+b+1)) ((a:ℤ),r) : ℤ)

def X := start 1
def Y := start 0

theorem start_box (a b : ℕ) : Box (grid (a+b+1)) (a:ℤ) a b := by
  have h := box_grid (show a < a+b+1 by omega)
  rwa [show a+b+1-1-a = b by omega] at h

/-- Directional counts. No contribution is possible on a zero-width side. -/
def f (b : ℕ) : ℤ := if b = 0 then 0 else (Z b).f
def m (b : ℕ) : ℤ := if b = 0 then 0 else (Z b).mid
def c (a : ℕ) : ℤ := (rebate a : ℤ)-1

theorem f_pos (hb : 1 ≤ b) : f b = (Z b).f := by simp [f,show b ≠ 0 by omega]
theorem m_pos (hb : 1 ≤ b) : m b = (Z b).mid := by simp [m,show b ≠ 0 by omega]

theorem rim_side (a b : ℕ) :
    ((forward a b : ℕ) : ℤ) + halfMid b + toOpp b = f b + b*c a := by
  cases b with
  | zero => simp [forward,halfMid,toOpp,f,prev]
  | succ b =>
    rw [f_pos (by omega)]
    simp only [forward,halfMid,toOpp,prev,outer,c,Z,next,(rebate_pos a).ne',
      ↓reduceIte,Int.natCast_add,Int.natCast_mul,Int.natCast_one,
      Int.ofNat_sub (show 1 ≤ rebate a from rebate_pos a)]
    ring

theorem mid_side (b : ℕ) : (fullMid b : ℤ) + 2*toRim b = m b := by
  cases b with
  | zero => simp [fullMid,toRim,prev,m]
  | succ b =>
    rw [m_pos (by omega)]
    simp [fullMid,toRim,prev,Z,next]

theorem rim_formula (hr : Rim r) (hab : 1 ≤ a+b) :
    start r a b = f a + f b + b*c a + a*c b := by
  rw [start,outer_start (start_box a b) hab hr]
  push_cast
  linarith [rim_side a b,rim_side b a]

theorem X_formula (hab : 1 ≤ a+b) : X a b = f a + f b + b*c a + a*c b :=
  rim_formula (.inl rfl) hab

theorem Y_formula (hab : 1 ≤ a+b) : Y a b = m a + m b := by
  rw [Y,start,center_start (start_box a b) hab]
  push_cast
  linarith [mid_side a,mid_side b]

/-- The lag-four operator applies to any one fixed starting position. -/
def L (v : ℕ → ℤ) (b : ℕ) := v (b+4) - 2*v (b+3) - v b

theorem scalar (hb : 1 ≤ b) : L f b = 2 ∧ L m b = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k, b = k+1 := ⟨b-1,by omega⟩
  simp only [L,f,m,Nat.add_eq_zero_iff,OfNat.ofNat_ne_zero,and_false,↓reduceIte,Z,next]
  omega

theorem rear (hb : 4 ≤ b) : L c b = 4 := by
  obtain ⟨k,rfl⟩ : ∃ k, b = k+4 := ⟨b-4,by omega⟩
  simp only [L,c,rebate_succ,Z,next]
  omega

theorem rear_edge : L c 3 = 5 := by
  norm_num [L,c,rebate_succ,Z,next]

theorem rim_reduction (a : ℕ) (hb : 1 ≤ b) :
    L (X a) b = 2 - 2*f a - 2*((b:ℤ)+1)*c a + a*L c b := by
  have hs := (scalar hb).1
  unfold L at *
  rw [X_formula (by omega),X_formula (by omega),X_formula (by omega)]
  push_cast
  linarith only [hs]

theorem mid_law (a : ℕ) (hb : 1 ≤ b) : L (Y a) b = -2*m a := by
  have hs := (scalar hb).2
  unfold L at *
  rw [Y_formula (by omega),Y_formula (by omega),Y_formula (by omega)]
  linarith

theorem rim_law (a : ℕ) (hb : 4 ≤ b) :
    L (X a) b = 2 - 2*f a + 4*a - 2*((b:ℤ)+1)*c a := by
  rw [rim_reduction _ (by omega),rear hb]
  ring

theorem sharp_rim (a : ℕ) :
    L (X a) 3 = 2 - 2*f a + 4*a - 2*((3:ℤ)+1)*c a + a := by
  rw [rim_reduction _ (by omega),rear_edge]
  ring

theorem sharp_mid (ha : 1 ≤ a) : L (Y a) 0 = -2*m a + 4 := by
  rw [L,Y_formula (by omega),Y_formula (by omega),Y_formula (by omega)]
  have he : m 4 - 2*m 3 - m 0 = 4 := by norm_num [m,Z,next]
  simp only [zero_add]
  linarith


/-! The first four entries are read in pairs, one outer and one middle start
in each successive column. All formulas below use valid table entries. -/

def entry (n k : ℕ) := start (if k%2 = 1 then 1 else 0) ((k-1)/2) (n-1-(k-1)/2)

theorem one (n : ℕ) : entry n 1 = X 0 (n-1) := by rfl
theorem two (n : ℕ) : entry n 2 = Y 0 (n-1) := by rfl
theorem three (n : ℕ) : entry n 3 = X 1 (n-2) := by rfl
theorem four (n : ℕ) : entry n 4 = Y 1 (n-2) := by rfl

def residual (n k lag : ℕ) := entry n k - 2 * entry (n-1) k - entry (n-4) lag

theorem op_shift (v : ℕ → ℤ) {d : ℕ} (h : d+4 ≤ n) :
    v (n-d) - 2*v (n-1-d) - v (n-4-d) = L v (n-4-d) := by
  rw [L,show n-4-d+4 = n-d by omega,show n-4-d+3 = n-1-d by omega]

theorem first (hn : 6 ≤ n) : residual n 1 1 = 2 := by
  simp only [residual,one]
  rw [op_shift _ (by omega),rim_reduction _ (by omega)]
  simp [f,c,rebate,prev]

theorem second (hn : 6 ≤ n) : residual n 2 2 = 0 := by
  simp only [residual,two]
  rw [op_shift _ (by omega),mid_law _ (by omega)]
  simp [m]

theorem third (hn : 10 ≤ n) : residual n 3 3 = 0 := by
  simp only [residual,three]
  rw [op_shift _ (by omega),rim_law _ (by omega)]
  norm_num [f,c,rebate_succ,Z,next]

theorem fourth (hn : 7 ≤ n) : residual n 4 4 = -8 := by
  simp only [residual,four]
  rw [op_shift _ (by omega),mid_law _ (by omega)]
  norm_num [m,Z,next]

theorem third_sharp : residual 9 3 3 = 1 := by
  simp only [residual,three]
  rw [op_shift _ (by omega)]
  change L (X 1) 3 = _
  rw [sharp_rim]
  norm_num [f,c,rebate_succ,Z,next]

theorem f_gap (k : ℕ) : (Z k).f ≤ (Z k).g ∧ (Z k).g ≤ (Z k).f + 1 := by
  cases k with
  | zero => simp [Z]
  | succ j => simp [Z,next]

theorem m_large (k : ℕ) : 2 ≤ (Z k).mid := by
  cases k with
  | zero => simp [Z]
  | succ i =>
    have hp := Z_pos i
    unfold Pos at hp
    simp only [Z,next]
    omega

theorem h_large (k : ℕ) : 3 ≤ (Z (k+1)).h := by
  have := m_large k
  have hp := Z_pos k
  unfold Pos at hp
  simp only [Z,next]
  omega

theorem p_le (k : ℕ) : (Z k).p ≤ (Z k).d + 1 := by
  cases k with
  | zero => simp [Z]
  | succ k => exact (f_gap k).2

theorem corner_middle (hb : 2 ≤ b) : m b < f b := by
  rw [f_pos (by omega),m_pos (by omega)]
  obtain ⟨j,rfl⟩ : ∃ j, b = j+1+1 := ⟨b-2,by omega⟩
  have hh : (Z j).p ≤ (Z j).d + (Z j).h - 1 := by
    cases j with
    | zero => simp [Z]
    | succ k => have := h_large k; have := p_le (k+1); omega
  have := f_gap j
  have hp := Z_pos j
  unfold Pos at hp
  simp only [Z,next]
  omega

theorem behind_bound (k : ℕ) : (Z k).back ≤ (Z k).f := by
  cases k with
  | zero => simp [Z]
  | succ j =>
    have := f_gap j
    simp only [Z,next]
    omega

theorem corner_inner (hb : 1 ≤ b) : X 1 b < f (b+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, b = k+1 := ⟨b-1,by omega⟩
  rw [X_formula (by omega),show f 1 = 3 by rfl,show c 1 = 0 by rfl,
    f_pos (by omega),f_pos (by omega),mul_zero,add_zero,Nat.cast_one,one_mul,c,rebate_succ]
  have := h_large k
  have := behind_bound k
  simp only [Z,next] at *
  omega

theorem corner_inner_mid (hb : 2 ≤ b) : Y 1 b < f (b+1) := by
  rw [Y_formula (by omega),show m 1 = 4 by rfl,f_pos (by omega),m_pos (by omega)]
  have hm := corner_middle hb
  rw [m_pos (by omega),f_pos (by omega)] at hm
  have hh : 3 ≤ (Z b).h := by
    obtain ⟨k,rfl⟩ : ∃ k, b = k+1 := ⟨b-1,by omega⟩
    exact h_large k
  have := f_gap b
  have hp := Z_pos b
  unfold Pos at hp
  rw [Z,next]
  dsimp
  omega


theorem corner (hb : 1 ≤ b) : X 0 b = f b := by
  rw [X_formula (by omega),show f 0 = 0 by rfl,show c 0 = 0 by rfl]
  simp

theorem middle (hb : 1 ≤ b) : Y 0 b = m b := by
  rw [Y_formula (by omega),show m 0 = 0 by rfl,zero_add]

theorem lag_change (n k : ℕ) :
    residual n k 1 = residual n k k + entry (n-4) k - entry (n-4) 1 := by
  unfold residual
  ring

/-- For the second printed formula the residual is +1 at the first width and
strictly negative thereafter. -/
theorem second_printed (hn : 6 ≤ n) :
    (n = 6 → residual n 2 1 = 1) ∧ (7 ≤ n → residual n 2 1 < 0) := by
  rw [lag_change,second hn,two,one,middle (by omega),corner (by omega),zero_add]
  constructor
  · rintro rfl
    norm_num [f,m,Z,next]
  · intro hl
    exact sub_neg.mpr (corner_middle (by omega))

theorem third_printed (hn : 10 ≤ n) : residual n 3 1 < 0 := by
  rw [lag_change,third hn,three,one,corner (by omega),zero_add,
    show n-4-1 = n-4-2+1 by omega]
  exact sub_neg.mpr (corner_inner (by omega))

theorem fourth_printed (hn : 7 ≤ n) :
    (n = 7 → residual n 4 1 = -8) ∧ (8 ≤ n → residual n 4 1 < -8) := by
  rw [lag_change,fourth hn,four,one,corner (by omega)]
  constructor
  · rintro rfl
    rw [Y_formula (by omega)]
    norm_num [f,m,Z,next]
  · intro h
    rw [show n-4-1 = n-4-2+1 by omega]
    have := corner_inner_mid (show 2 ≤ n-4-2 by omega)
    omega

/-- The corrected laws, retaining the lower bounds in the source. -/
theorem A213954 (n : ℕ) :
    (6 ≤ n → residual n 1 1 = 2 ∧ residual n 2 2 = 0) ∧
    (10 ≤ n → residual n 3 3 = 0) ∧ (7 ≤ n → residual n 4 4 = -8) :=
  ⟨fun hn => ⟨first hn,second hn⟩,third,fourth⟩

#print axioms rim_formula
#print axioms Y_formula
#print axioms rim_law
#print axioms mid_law
#print axioms sharp_rim
#print axioms sharp_mid
#print axioms third_sharp
#print axioms second_printed
#print axioms third_printed
#print axioms fourth_printed
#print axioms A213954

end
end ThreeRowStarts
end
