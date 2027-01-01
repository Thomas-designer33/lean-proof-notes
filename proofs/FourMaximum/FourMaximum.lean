/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Maximum coordinate sum in a four-square representation (OEIS A307531).
  We use the signed-sum method of Goldmakher and Pollack, and the
  ThreeSquaresLib.Arith library by Juan Pablo Traverso Gianini for the
  positive direction of the three-squares criterion. See Proof.md.
-/
module

public import ThreeSquaresLib.Arith
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace FourMaximum

/-- All possible scores in the order and domain of the original problem. -/
def scores (n : ℕ) := {s : ℕ | ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧
  a^2+b^2+c^2+d^2 = n ∧ a+b+c+d = s}

def signed (n s : ℕ) := ∃ a b c d : ℤ, a^2+b^2+c^2+d^2 = n ∧ a+b+c+d = s

variable {n s t : ℕ}

theorem pair (a b : ℕ) : min a b + max a b = a+b ∧
    min a b ^ 2 + max a b ^ 2 = a^2+b^2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_right h]
    exact ⟨rfl,rfl⟩
  · rw [min_eq_right h,max_eq_left h]
    exact ⟨add_comm ..,add_comm ..⟩

/-- Two pairwise comparisons, two more for the extremes, and one for the middle. -/
theorem reorder (a b c d : ℕ) : a+b+c+d ∈ scores (a^2+b^2+c^2+d^2) := by
  let p := min a b
  let q := max a b
  let r := min c d
  let t := max c d
  let v := max p r
  let w := min q t
  have hp : p ≤ q := min_le_max
  have hr : r ≤ t := min_le_max
  have hv : min p r ≤ v := min_le_max
  have hw : min p r ≤ w := le_min ((min_le_left ..).trans hp) ((min_le_right ..).trans hr)
  have hv' : v ≤ max q t := max_le (hp.trans (le_max_left ..)) (hr.trans (le_max_right ..))
  have hw' : w ≤ max q t := min_le_max
  refine ⟨min p r,min v w,max v w,max q t,le_min hv hw,min_le_max,max_le hv' hw',?_⟩
  have h₁ := pair a b
  have h₂ := pair c d
  have h₃ := pair p r
  have h₄ := pair q t
  have h₅ := pair v w
  change p+q = _ ∧ p^2+q^2 = _ at h₁
  change r+t = _ ∧ r^2+t^2 = _ at h₂
  change min p r + v = _ ∧ min p r ^ 2 + v^2 = _ at h₃
  change w + max q t = _ ∧ w^2 + max q t ^ 2 = _ at h₄
  constructor <;> omega

theorem to_signed (h : s ∈ scores n) : signed n s := by
  obtain ⟨a,b,c,d,_,_,_,h₁,h₂⟩ := h
  exact ⟨a,b,c,d,by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem positive_score (h : signed n s) : ∃ t ∈ scores n, s ≤ t := by
  obtain ⟨a,b,c,d,h₁,h₂⟩ := h
  have hp : a.natAbs^2+b.natAbs^2+c.natAbs^2+d.natAbs^2 = n := by
    rw [← Int.natAbs_sq a,← Int.natAbs_sq b,← Int.natAbs_sq c,← Int.natAbs_sq d] at h₁
    exact_mod_cast h₁
  refine ⟨a.natAbs+b.natAbs+c.natAbs+d.natAbs,?_,?_⟩
  · rw [← hp]
    exact reorder a.natAbs b.natAbs c.natAbs d.natAbs
  · omega

theorem bit (x : ℤ) : x^2 % 4 = x % 2 := by
  let k := x/2
  rcases (show x = 2*k ∨ x = 2*k+1 by unfold k; omega) with h|h
  · have : x^2 = 4*k^2 := by rw [h]; ring
    omega
  · have : x^2 = 4*(k^2+k)+1 := by rw [h]; ring
    omega

theorem odd_square {x : ℤ} (h : x % 2 = 1) : x^2 % 8 = 1 := by
  let k := x/2
  have hx : x = 2*k+1 := by unfold k; omega
  obtain ⟨t,ht⟩ : ∃ t, k*(k+1) = 2*t := by
    have := bit k
    exact ⟨(k^2+k)/2,by rw [show k*(k+1) = k^2+k by ring]; omega⟩
  have h2 : x^2 = 8*t+1 := by rw [hx]; linarith only [ht]
  omega

theorem limits (h : signed n s) : s^2 ≤ 4*n ∧ s%2 = n%2 := by
  obtain ⟨a,b,c,d,h₁,h₂⟩ := h
  constructor
  · zify
    rw [← h₁,← h₂]
    linarith only [sq_nonneg (a+b-c-d),sq_nonneg (a-b+c-d),sq_nonneg (a-b-c+d)]
  · have ha := bit a
    have hb := bit b
    have hc := bit c
    have hd := bit d
    omega


/-- The only obstruction in the three-squares criterion. -/
def forbidden (m : ℕ) := ∃ a b : ℕ, m = 4^a*(8*b+7)
def ternary (m : ℕ) := ∃ x y z : ℤ, x^2+y^2+z^2 = m

theorem same_parity {a b c d : ℤ} (h : (a^2+b^2+c^2+d^2) % 4 = 0) :
    b%2 = a%2 ∧ c%2 = a%2 ∧ d%2 = a%2 := by
  have ha := bit a
  have hb := bit b
  have hc := bit c
  have hd := bit d
  omega

theorem three_bits {x y z : ℤ} (h : (x^2+y^2+z^2) % 4 = 3) :
    x%2 = 1 ∧ y%2 = 1 ∧ z%2 = 1 := by
  have hx := bit x
  have hy := bit y
  have hz := bit z
  omega

theorem down_three (h : ternary (4*n)) : ternary n := by
  obtain ⟨x,y,z,e⟩ := h
  push_cast at e
  obtain ⟨hx,hy,hz⟩ := same_parity (a:=0) (b:=x) (c:=y) (d:=z) (by
    rw [zero_pow (by norm_num : 2 ≠ 0),zero_add,e]; omega)
  obtain ⟨a,ha⟩ : ∃ a, x = 2*a := ⟨x/2,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, y = 2*b := ⟨y/2,by omega⟩
  obtain ⟨c,hc⟩ : ∃ c, z = 2*c := ⟨z/2,by omega⟩
  rw [ha,hb,hc] at e
  exact ⟨a,b,c,by linarith only [e]⟩

theorem necessary (h : ternary n) : ¬ forbidden n := by
  rintro ⟨a,b,rfl⟩
  induction a with
  | zero =>
    obtain ⟨x,y,z,e⟩ := h
    push_cast at e
    obtain ⟨hx,hy,hz⟩ := three_bits (x:=x) (y:=y) (z:=z) (by rw [e]; norm_num; omega)
    have h₁ := odd_square hx
    have h₂ := odd_square hy
    have h₃ := odd_square hz
    norm_num at e
    omega
  | succ a ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (down_three h)

theorem primitive (h : n%4 ≠ 0) (h' : n%8 ≠ 7) : ternary n := by
  obtain ⟨a,b,ha,hd,hdiv⟩ := ThreeSquares.exists_param h h'
  exact ThreeSquares.sum_three_sq_of_dvd n ha hd hdiv

theorem sufficient (h : ¬ forbidden n) : ternary n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · exact ⟨0,0,0,by simp [h0]⟩
    by_cases hd : n % 4 = 0
    · have hh : ¬ forbidden (n/4) := by
        rintro ⟨a,b,he⟩
        apply h
        exact ⟨a+1,b,by rw [pow_succ',mul_assoc,← he]; omega⟩
      obtain ⟨x,y,z,he⟩ := ih (n/4) (by omega) hh
      have h4 : (n:ℤ) = 4*↑(n/4) := by omega
      exact ⟨2*x,2*y,2*z,by linarith only [he,h4]⟩
    · exact primitive hd (fun h7 => h ⟨0,n/8,by norm_num; omega⟩)

theorem hadamard {x y z : ℤ} (hs : (s:ℤ)^2+x^2+y^2+z^2 = 4*n)
    (hx : x%2 = (s:ℤ)%2) (hy : y%2 = (s:ℤ)%2) (hz : z%2 = (s:ℤ)%2)
    (ha : ((s:ℤ)+x+y+z)%4 = 0) : signed n s := by
  obtain ⟨a,e₁⟩ : ∃ a : ℤ, 4*a = (s:ℤ)+x+y+z := ⟨(s+x+y+z)/4,by omega⟩
  obtain ⟨b,e₂⟩ : ∃ b : ℤ, 4*b = (s:ℤ)+x-y-z := ⟨(s+x-y-z)/4,by omega⟩
  obtain ⟨c,e₃⟩ : ∃ c : ℤ, 4*c = (s:ℤ)-x+y-z := ⟨(s-x+y-z)/4,by omega⟩
  obtain ⟨d,e₄⟩ : ∃ d : ℤ, 4*d = (s:ℤ)-x-y+z := ⟨(s-x-y+z)/4,by omega⟩
  refine ⟨a,b,c,d,?_,by omega⟩
  have e : (4*a)^2+(4*b)^2+(4*c)^2+(4*d)^2 = 16*(n:ℤ) := by
    rw [e₁,e₂,e₃,e₄]
    linarith only [hs]
  linarith only [e]

theorem odd_signed (hn : n%2 = 1) (hs : s%2 = 1) (hle : s^2 ≤ 4*n) :
    signed n s := by
  have hs8 := odd_square (x:=(s:ℤ)) (by omega)
  have hs' : s^2 % 8 = 1 := by exact_mod_cast hs8
  have hd : (4*n-s^2) % 8 = 3 := by omega
  obtain ⟨x,y,z,he⟩ := primitive (n:=4*n-s^2) (by omega) (by omega)
  rw [Nat.cast_sub hle] at he
  push_cast at he
  obtain ⟨hx,hy,hz⟩ := three_bits (x:=x) (y:=y) (z:=z) (by omega)
  by_cases ha : ((s:ℤ)+x+y+z)%4 = 0
  · exact hadamard (x:=x) (y:=y) (z:=z) (by linarith only [he])
      (by omega) (by omega) (by omega) ha
  · exact hadamard (x:=-x) (y:=y) (z:=z) (by linarith only [he])
      (by omega) (by omega) (by omega) (by omega)

theorem even_signed {k : ℕ} (hn : n%2 = 0) (hle : k^2 ≤ n) :
    signed n (2*k) ↔ ¬ forbidden (n-k^2) := by
  constructor
  · rintro ⟨a,b,c,d,h₁,h₂⟩
    apply necessary
    refine ⟨a+b-k,a+c-k,a+d-k,?_⟩
    rw [Nat.cast_sub hle]
    push_cast at h₂ ⊢
    have hd : d = 2*(k:ℤ)-a-b-c := by omega
    rw [hd] at h₁ ⊢
    linarith only [h₁]
  · intro h
    obtain ⟨x,y,z,he⟩ := sufficient h
    rw [Nat.cast_sub hle] at he
    push_cast at he
    have hk := bit k
    have hx := bit x
    have hy := bit y
    have hz := bit z
    apply hadamard (x:=2*x) (y:=2*y) (z:=2*z)
    · push_cast
      linarith only [he]
    all_goals omega

theorem attain (h : signed n s) (hu : ∀ t, signed n t → t ≤ s) :
    IsGreatest (scores n) s := by
  obtain ⟨t,ht,he⟩ := positive_score h
  rw [le_antisymm he (hu t (to_signed ht))]
  exact ⟨ht,fun {u} h' => (hu u (to_signed h')).trans he⟩

/-- Robert Israel's observation on square inputs, including zero. -/
theorem A307531 (m : ℕ) : IsGreatest (scores (m^2)) (2*m-m%2) := by
  have hp : m^2%2 = m%2 := by
    have h : (m:ℤ)^2%2 = (m:ℤ)%2 := by have := bit m; omega
    exact_mod_cast h
  apply attain
  · by_cases he : m%2 = 0
    · rw [he,Nat.sub_zero]
      obtain ⟨k,rfl⟩ : ∃ k, m = 2*k := ⟨m/2,by omega⟩
      exact ⟨k,k,k,k,by push_cast; ring,by push_cast; ring⟩
    · apply odd_signed (by omega) (by omega)
      exact (Nat.pow_le_pow_left (Nat.sub_le ..) 2).trans (by ring_nf; exact le_rfl)
  · intro t ht
    obtain ⟨hl,hp'⟩ := limits ht
    have hle : t ≤ 2*m := Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0) |>.mp
      (show t^2 ≤ (2*m)^2 by linarith)
    omega

/-- For odd n take the largest odd integer at most the square root of 4n. -/
def oddTop (n : ℕ) := (4*n).sqrt - ((4*n).sqrt+1)%2

theorem odd_formula (hn : n%2 = 1) : IsGreatest (scores n) (oddTop n) := by
  have hp := Nat.sqrt_pos.mpr (show 0 < 4*n by omega)
  unfold oddTop
  apply attain
  · exact odd_signed hn (by omega) (Nat.le_sqrt'.mp (Nat.sub_le ..))
  · intro t ht
    obtain ⟨hl,hm⟩ := limits ht
    have := Nat.le_sqrt'.mpr hl
    omega

theorem even_bound (hn : n%2 = 0) (h : signed n t) :
    t%2 = 0 ∧ t ≤ 2*n.sqrt := by
  obtain ⟨hl,hm⟩ := limits h
  have he : t = 2*(t/2) := by omega
  have h' : (t/2)^2 ≤ n := by
    have := congrArg (fun x : ℕ => x^2) he
    linarith
  have := Nat.le_sqrt'.mpr h'
  omega

theorem even_exact (hn : n%2 = 0) (h : ¬ forbidden (n-n.sqrt^2)) :
    IsGreatest (scores n) (2*n.sqrt) :=
  attain ((even_signed hn (Nat.sqrt_le' n)).mpr h) fun _ ht => (even_bound hn ht).2

theorem odd_residual (hn : n%2 = 0) (h₈ : n%8 ≠ 0)
    {k : ℕ} (hk : k%2 = 1) (hle : k^2 ≤ n) : ¬ forbidden (n-k^2) := by
  have hk' : k^2 % 8 = 1 := by exact_mod_cast odd_square (x:=k) (by omega)
  exact necessary (primitive (n:=n-k^2) (by omega) (by omega))

/-- If the top even candidate is obstructed, one step of size two suffices
after the scaling by powers of four has been removed. -/
theorem even_drop (hn : n%2 = 0) (h₈ : n%8 ≠ 0) (h : forbidden (n-n.sqrt^2)) :
    IsGreatest (scores n) (2*(n.sqrt-1)) := by
  have hp := Nat.sqrt_pos.mpr (show 0 < n by omega)
  have hsq := Nat.sqrt_le' n
  have he : n.sqrt%2 ≠ 1 := fun hodd => odd_residual hn h₈ hodd hsq h
  have hl : (n.sqrt-1)^2 ≤ n := Nat.le_sqrt'.mp (Nat.sub_le ..)
  apply attain ((even_signed hn hl).mpr (odd_residual hn h₈ (by omega) hl))
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := even_bound hn ht
  have hne : t ≠ 2*n.sqrt := by
    rintro rfl
    exact (even_signed hn hsq).mp ht h
  omega

theorem all_even {a b c d : ℤ} (h : (a^2+b^2+c^2+d^2)%8 = 0) :
    a%2 = 0 ∧ b%2 = 0 ∧ c%2 = 0 ∧ d%2 = 0 := by
  obtain ⟨hb,hc,hd⟩ := same_parity (a:=a) (b:=b) (c:=c) (d:=d) (by omega)
  by_contra! hne
  have ha' := odd_square (x:=a) (by omega)
  have hb' := odd_square (x:=b) (by omega)
  have hc' := odd_square (x:=c) (by omega)
  have hd' := odd_square (x:=d) (by omega)
  omega

theorem scale_max (hn : n%2 = 0) (h : IsGreatest (scores n) s) :
    IsGreatest (scores (4*n)) (2*s) := by
  apply attain
  · obtain ⟨a,b,c,d,he,hs⟩ := to_signed h.1
    exact ⟨2*a,2*b,2*c,2*d,by push_cast; linarith only [he],by push_cast; omega⟩
  · rintro t ⟨a,b,c,d,he,hs⟩
    push_cast at he
    obtain ⟨ha,hb,hc,hd⟩ := all_even (a:=a) (b:=b) (c:=c) (d:=d) (by rw [he]; omega)
    obtain ⟨x,rfl⟩ : ∃ x, a = 2*x := ⟨a/2,by omega⟩
    obtain ⟨y,rfl⟩ : ∃ y, b = 2*y := ⟨b/2,by omega⟩
    obtain ⟨z,rfl⟩ : ∃ z, c = 2*z := ⟨c/2,by omega⟩
    obtain ⟨w,rfl⟩ : ∃ w, d = 2*w := ⟨d/2,by omega⟩
    have ht : signed n (t/2) := ⟨x,y,z,w,by linarith only [he],by omega⟩
    obtain ⟨u,hu,hle⟩ := positive_score ht
    have := h.2 hu
    omega

/-- Strip all factors of four, leaving zero unchanged. -/
def strip (m : ℕ) : ℕ :=
  if h : 0 < m ∧ m%4 = 0 then strip (m/4) else m
termination_by m
decreasing_by omega

theorem forbidden_four : forbidden (4*n) ↔ forbidden n := by
  constructor
  · rintro ⟨a,b,h⟩
    cases a with
    | zero => simp at h; omega
    | succ a =>
      rw [pow_succ',mul_assoc] at h
      exact ⟨a,b,by omega⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨a+1,b,by ring⟩

theorem strip_test (m : ℕ) : strip m % 8 = 7 ↔ forbidden m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [strip]
    split
    · rename_i h
      rw [ih _ (by omega),← forbidden_four (n:=m/4),show 4*(m/4) = m by omega]
    · rename_i h
      constructor
      · intro h7
        exact ⟨0,m/8,by norm_num; omega⟩
      · rintro ⟨a,b,rfl⟩
        cases a with
        | zero => simp
        | succ a =>
          have hp : 0 < 4^a*(8*b+7) := by positivity
          rw [pow_succ',mul_assoc] at h
          omega

/-- One integer square root and a three-squares obstruction test after descent. -/
def maximum (m : ℕ) : ℕ :=
  if m = 0 then 0
  else if m%2 = 1 then oddTop m
  else if h : m%8 = 0 then 2 * maximum (m/4)
  else if strip (m-m.sqrt^2) % 8 = 7 then 2*(m.sqrt-1)
  else 2*m.sqrt
termination_by m
decreasing_by omega

theorem all_inputs (m : ℕ) : IsGreatest (scores m) (maximum m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [maximum]
    by_cases h0 : m = 0
    · subst m
      simpa using A307531 0
    rw [ite_eq_right h0]
    split
    · exact odd_formula (by assumption)
    · rename_i ho
      have he : m%2 = 0 := by omega
      split
      · rename_i h
        have hm := scale_max (n:=m/4) (by omega) (ih (m/4) (by omega))
        rw [show 4*(m/4) = m by omega] at hm
        exact hm
      · rename_i h8
        split
        · exact even_drop he h8 ((strip_test _).mp (by assumption))
        · exact even_exact he (mt (strip_test _).mpr (by assumption))

theorem square_formula (m : ℕ) : maximum (m^2) = 2*m-m%2 :=
  (all_inputs _).unique (A307531 m)

#print axioms reorder
#print axioms positive_score
#print axioms limits
#print axioms necessary
#print axioms sufficient
#print axioms hadamard
#print axioms odd_signed
#print axioms even_signed
#print axioms A307531
#print axioms odd_formula
#print axioms even_drop
#print axioms scale_max
#print axioms strip_test
#print axioms all_inputs
#print axioms square_formula

end FourMaximum
end
