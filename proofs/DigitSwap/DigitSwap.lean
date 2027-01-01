/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A308005. The odd-total-even digit map reduces, in every
  base at least seven, to transposing two binary indicators.
-/
module
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace DigitSwap

/-- The digit 0 has width one and contributes no odd digit. -/
def width (b n : ℕ) := max 1 (b.digits n).length
def odds (b n : ℕ) := ((b.digits n).map (· % 2)).sum

/-- Concatenate the three counts in the order odd, total, even.
Multiplication by the appropriate power also handles a zero last field. -/
def f (b n : ℕ) :=
  let L := width b n
  let u := odds b n
  let v := L-u
  v + b^(width b v) * (L + b^(width b L) * u)

theorem count_le (b n : ℕ) : odds b n ≤ width b n := by
  have aux (l : List ℕ) : (l.map (· % 2)).sum ≤ l.length := by
    induction l with
    | nil => simp
    | cons x t ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      omega
  exact (aux _).trans (le_max_right _ _)

theorem one_le (b n : ℕ) : 1 ≤ width b n := le_max_left _ _

variable {b : ℕ}

theorem fit (hb : 1 < b) (n : ℕ) : n < b^(width b n) :=
  (Nat.lt_base_pow_length_digits hb).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

theorem width_le (hb : 1 < b) {n k : ℕ} (hk : 1 ≤ k) (h : n < b^k) : width b n ≤ k :=
  max_le hk ((Nat.digits_length_le_iff hb n).mpr h)

theorem single (hb : 1 < b) {n : ℕ} (h : n < b) : width b n = 1 :=
  le_antisymm (width_le hb le_rfl (by simpa)) (one_le _ _)

theorem append_bound (hb : 1 < b) {x y k : ℕ} (hx : x < b^k) :
    y + b^(width b y)*x < b^(width b y+k) := by
  rw [pow_add]
  have hy := fit hb y
  calc
    _ < b^(width b y) * (x+1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hx

theorem three_fields (hb : 1 < b) (n : ℕ) :
    width b (f b n) ≤ 3*width b (width b n) := by
  let L := width b n
  let u := odds b n
  let v := L-u
  let k := width b L
  have hk : 1 ≤ k := one_le _ _
  have ht : L < b^k := fit hb _
  have hu : u < b^k := (count_le b n).trans_lt ht
  have hv : width b v ≤ k := width_le hb hk ((Nat.sub_le _ _).trans_lt ht)
  have hw : f b n < b^(width b v+(k+k)) :=
    append_bound hb (append_bound (y:=L) hb hu)
  change width b (f b n) ≤ 3*k
  exact (width_le hb (by omega) hw).trans (by omega)

theorem length_drop (hb : 7 ≤ b) {L : ℕ} (h : 3 < L) : 3*width b L < L := by
  have hc : 1 < b := by omega
  by_cases h1 : width b L ≤ 1
  · omega
  have big (i : ℕ) (hi : 1 ≤ i) : 3*(i+1) < b^i := by
    induction i,hi using Nat.le_induction with
    | base => rw [pow_one]; omega
    | succ i hi ih =>
      rw [pow_succ]
      have he := Nat.mul_le_mul_left (b^i) hb
      omega
  have hlow : b^(width b L-1) ≤ L := by
    by_contra! hs
    have := width_le hc (by omega) hs
    omega
  have hhi := big (width b L-1) (by omega)
  omega

theorem descend (hb : 7 ≤ b) (n : ℕ) :
    ∃ k : ℕ, width b ((f b)^[k] n) ≤ 3 := by
  have aux (m : ℕ) : ∀ x, width b x = m → ∃ k : ℕ, width b ((f b)^[k] x) ≤ 3 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x hx
      by_cases h : width b x ≤ 3
      · exact ⟨0,h⟩
      · have hd := (three_fields (b:=b) (by omega) x).trans_lt (length_drop hb (by omega))
        obtain ⟨k,hk⟩ := ih _ (hd.trans_eq hx) (f b x) rfl
        exact ⟨k+1,by rw [Function.iterate_succ_apply]; exact hk⟩
  exact aux _ n rfl

/-- Once all counts fit one digit, the last field is L-u. -/
def pack (b L u : ℕ) := L-u+b*(L+b*u)

theorem small (hb : 7 ≤ b) {n : ℕ} (h : width b n ≤ 3) :
    f b n = pack b (width b n) (odds b n) := by
  have hc : 1 < b := by omega
  dsimp only [f,pack]
  rw [single hc (show width b n-odds b n < b by omega),
    single hc (show width b n < b by omega),pow_one]

def bit (n : ℕ) := if n=0 then 0 else 1

theorem fields (hb : 7 ≤ b) {L u : ℕ} (hl : 1 ≤ L) (hu : u ≤ L) (hs : L ≤ 3) :
    width b (pack b L u) = 2 + bit u ∧
    odds b (pack b L u) = (L-u)%2 + (L%2 + u%2) := by
  have hc : 1 < b := by omega
  have hu' : (b.digits u).length = bit u ∧ odds b u = u%2 := by
    by_cases h : u=0
    · simp [h,odds,bit]
    · simp [Nat.digits_of_lt b u h (by omega),odds,bit,h]
  have h0 : L+b*u ≠ 0 := by omega
  have he : b.digits (pack b L u) = (L-u)::L::b.digits u := by
    rw [pack,Nat.digits_add b hc _ _ (by omega) (.inr h0),
      Nat.digits_add b hc L u (by omega) (.inl (by omega))]
  unfold odds at hu'
  constructor
  · rw [width,he,List.length_cons,List.length_cons,hu'.1,max_eq_right (by omega)]
    omega
  · rw [odds,he,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,hu'.2]

/-- After one short step the odd count is even, since the three digits
sum to 2L. Dropping a leading zero changes no parity. -/
theorem enter (hb : 7 ≤ b) {n : ℕ} (h : width b n ≤ 3) :
    2 ≤ width b (f b n) ∧ width b (f b n) ≤ 3 ∧
    odds b (f b n) % 2 = 0 ∧ odds b (f b n) ≤ 2 := by
  rw [small hb h]
  have hu := count_le b n
  obtain ⟨h1,h2⟩ := fields hb (one_le b n) hu h
  have h3 : bit (odds b n) ≤ 1 := by unfold bit; split <;> omega
  omega

/-- Write x for the excess of the width over two, and y for half the
odd count. These are the two indicators before concatenation. -/
def code (b x y : ℕ) := pack b (2+x) (2*y)

theorem transposition (hb : 7 ≤ b) {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    f b (code b x y) = code b y x := by
  have hw := fields (L:=2+x) (u:=2*y) hb (by omega) (by omega) (by omega)
  have he : bit (2*y) = y := by unfold bit; split <;> omega
  have ho : odds b (code b x y) = 2*x := by rw [code,hw.2]; omega
  have hl : width b (code b x y) = 2+y := hw.1.trans (by rw [he])
  rw [small hb (by omega),ho,hl,code]

theorem reach (hb : 7 ≤ b) (n : ℕ) :
    ∃ k x y : ℕ, x ≤ 1 ∧ y ≤ 1 ∧ (f b)^[k] n = code b x y := by
  obtain ⟨k,hk⟩ := descend hb n
  let m := f b ((f b)^[k] n)
  have he : 2 ≤ width b m ∧ width b m ≤ 3 ∧
      odds b m % 2 = 0 ∧ odds b m ≤ 2 := enter hb hk
  refine ⟨k+2,width b m-2,odds b m/2,by omega,by omega,?_⟩
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  change f b m = _
  rw [small hb he.2.1,code,show 2+(width b m-2) = width b m by omega,
    show 2*(odds b m/2) = odds b m by omega]

theorem tail (hb : 7 ≤ b) (n : ℕ) :
    ∃ k x y : ℕ, x ≤ 1 ∧ y ≤ 1 ∧
      ∀ i : ℕ, (f b)^[k+2*i] n = code b x y ∧ (f b)^[k+2*i+1] n = code b y x := by
  obtain ⟨k,x,y,hx,hy,he⟩ := reach hb n
  refine ⟨k,x,y,hx,hy,?_⟩
  intro i
  have even : (f b)^[k+2*i] n = code b x y := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [show k+2*(i+1) = k+2*i+1+1 by omega,Function.iterate_succ_apply',
        Function.iterate_succ_apply',ih,transposition hb hx hy,transposition hb hy hx]
  exact ⟨even,by rw [Function.iterate_succ_apply',even,transposition hb hx hy]⟩

theorem decimal_code {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    code 10 x y = 22 + 11*x + 198*y := by
  unfold code pack
  omega

def terminal (n : ℕ) := n = 22 ∨ n = 231 ∨ n = 33 ∨ n = 220

/-- Every decimal orbit reaches one of the indicated values. We give
both coordinates of its entire tail, including the starting input 0. -/
theorem A308005 (n : ℕ) :
    ∃ k u v : ℕ, terminal u ∧
      ((u = 22 ∨ u = 231) ∧ v = u ∨ (u = 33 ∧ v = 220) ∨ (u = 220 ∧ v = 33)) ∧
      ∀ i : ℕ, (f 10)^[k+2*i] n = u ∧ (f 10)^[k+2*i+1] n = v := by
  obtain ⟨k,x,y,hx,hy,hh⟩ := tail (b:=10) (by omega) n
  refine ⟨k,code 10 x y,code 10 y x,?_,?_,hh⟩
  · rw [decimal_code hx hy]
    unfold terminal
    omega
  · rw [decimal_code hx hy,decimal_code hy hx]
    omega

theorem cycles :
    f 10 22 = 22 ∧ f 10 231 = 231 ∧ f 10 33 = 220 ∧ f 10 220 = 33 := by
  have h {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) := transposition (b:=10) (by omega) hx hy
  exact ⟨h (x:=0) (y:=0) (by omega) (by omega),h (x:=1) (y:=1) le_rfl le_rfl,
    h (x:=1) (y:=0) le_rfl (by omega),h (x:=0) (y:=1) (by omega) le_rfl⟩

#print axioms three_fields
#print axioms descend
#print axioms enter
#print axioms transposition
#print axioms reach
#print axioms tail
#print axioms A308005
#print axioms cycles

end DigitSwap
end
