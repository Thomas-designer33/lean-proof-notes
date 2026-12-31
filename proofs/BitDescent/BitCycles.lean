/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A271497 / A271498. Every odd width at least five supplies a new
  three-cycle. The two blocks of a small multiple of 2^w-1 complement
  each other, so the binary weight is fixed without a trajectory search.
-/
module
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BitCycles
open Function

def ones (n : ℕ) := (Nat.digits 2 n).sum
def len (n : ℕ) := (Nat.digits 2 n).length
def zeros (n : ℕ) := len n - ones n
def M (w : ℕ) := 2^w-1
def pair (w z : ℕ) := M w * (2^z+1)

/-- Sorting the w ones and z zeros gives the low and high blocks
    M w and M w * 2^z. This is their sum in factored form. -/
def step (n : ℕ) := if 3 ∣ n then n/3 else pair (ones n) (zeros n)

theorem low (n : ℕ) : ones n = n%2 + ones (n/2) := by
  by_cases hn : n=0
  · simp [hn,ones]
  · unfold ones
    rw [Nat.digits_of_two_le_of_pos (by omega : 2 ≤ 2) (by omega : 0<n),List.sum_cons]

theorem addBlock (w x y : ℕ) (hx : x < 2^w) :
    ones (x+2^w*y) = ones x + ones y := by
  induction w generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [show x=0 by omega,ones]
  | succ w ih =>
    rw [pow_succ'] at hx ⊢
    rw [mul_assoc,low,low x,
      show (x+2*(2^w*y))%2=x%2 by omega,
      show (x+2*(2^w*y))/2=x/2+2^w*y by omega,ih (x/2) (by omega),add_assoc]

theorem complement (w x y : ℕ) (h : x+y+1=2^w) : ones x+ones y=w := by
  induction w generalizing x y with
  | zero =>
    simp only [pow_zero] at h
    simp [show x=0 by omega,show y=0 by omega,ones]
  | succ w ih =>
    rw [pow_succ] at h
    have r := ih (x/2) (y/2) (by omega)
    rw [low x,low y]
    omega

theorem weight (w q : ℕ) (h : 1 ≤ q) (b : q ≤ 2^w) :
    ones (M w*q) = w := by
  have z : M w*q=(2^w-q)+2^w*(q-1) := by
    unfold M
    rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one]
    have v := Nat.mul_le_mul_left (2^w) h
    omega
  rw [z,addBlock _ _ _ (by omega),complement _ _ _ (by omega : 2^w-q+(q-1)+1 = 2^w)]

theorem lengthEq (n l : ℕ) (lo : 2^l ≤ n) (hi : n < 2^(l+1)) : len n = l+1 := by
  have x := (Nat.lt_digits_length_iff (by omega : 1<2) n).mpr lo
  have y := (Nat.digits_length_le_iff (by omega : 1<2) n).mpr hi
  unfold len
  omega

theorem shape (w r q : ℕ) (lo : 2^r < q) (hi : q ≤ 2^(r+1)) (b : q ≤ 2^w) :
    ones (M w*q)=w ∧ zeros (M w*q)=r+1 := by
  have t : 1 ≤ 2^r := Nat.one_le_two_pow
  have p := weight w q (by omega) b
  have l : len (M w*q) = w+r+1 := by
    apply lengthEq
    · rw [pow_add,M,Nat.sub_mul,one_mul]
      have h := Nat.mul_le_mul_left (2^w) lo
      rw [Nat.succ_eq_add_one,mul_add,mul_one] at h
      omega
    · rw [add_assoc,pow_add,M,Nat.sub_mul,one_mul]
      have h := Nat.mul_le_mul_left (2^w) hi
      have j := Nat.mul_le_mul_left (2^w) (show 1 ≤ q by omega)
      omega
  exact ⟨p,by unfold zeros; omega⟩

theorem powMod (w : ℕ) : 2^w % 3 = 1+w%2 := by
  induction w using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more w ih _ =>
    rw [show (2:ℕ)^(w+2)=2^w+3*2^w by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left,Nat.add_mod_right,ih]

theorem mMod (w : ℕ) : M w % 3 = w % 2 := by
  have b : 1 ≤ 2^w := Nat.one_le_two_pow
  have t : (M w+1)%3 = 1+w%2 := by rw [M,Nat.sub_add_cancel b,powMod]
  rw [Nat.add_mod] at t
  have u := Nat.mod_lt (M w) (by omega : 0<3)
  omega

theorem mPos (w : ℕ) (h : 0 < w) : 0 < M w := by
  have p : 2^1 ≤ (2:ℕ)^w := Nat.pow_le_pow_right (by omega) h
  unfold M
  omega

theorem sort (n w z : ℕ) (x : ¬ 3 ∣ n) (s : ones n=w ∧ zeros n=z) :
    step n = pair w z := by rw [step,ite_eq_right x,s.1,s.2]

theorem divide (x : ℕ) : step (3*x)=x := by simp [step]

def Orbit (a b c : ℕ) : Prop := step a=b ∧ step b=c ∧ step c=a

theorem orbitClosed {a b c : ℕ} (h : Orbit a b c) (j : ℕ) :
    step^[j] a=a ∨ step^[j] a=b ∨ step^[j] a=c := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    rcases ih with e|e|e
    · exact Or.inr (Or.inl (by rw [e,h.1]))
    · exact Or.inr (Or.inr (by rw [e,h.2.1]))
    · exact Or.inl (by rw [e,h.2.2])

variable {w : ℕ}

theorem room (hw : 5 ≤ w) : 32 ≤ (2:ℕ)^w := by
  exact Nat.pow_le_pow_right (by omega : 0<2) hw

theorem family (hw : 5 ≤ w) (odd : w%2=1) :
    Orbit (M w*11) (M w*17) (M w*33) := by
  have s := mMod w
  refine ⟨?_,?_,?_⟩
  · exact sort _ w 4 (by omega) (shape w 3 11 (by norm_num) (by norm_num)
      (by have := room hw; omega))
  · exact sort _ w 5 (by omega) (shape w 4 17 (by norm_num) (by norm_num)
      (by have := room hw; omega))
  · rw [show M w*33=3*(M w*11) by ring,divide]

theorem firstExample : Orbit 341 527 1023 := family (w:=5) le_rfl (by norm_num)

theorem minimum (hw : 5 ≤ w) (odd : w%2=1) (j : ℕ) :
    M w*11 ≤ step^[j] (M w*11) := by
  have h := orbitClosed (family hw odd) j
  omega

theorem noBase (hw : 5 ≤ w) (odd : w%2=1) (j r : ℕ) (hr : r%2=1) :
    step^[j] (M w*11) ≠ M r := by
  have cap := room hw
  have p : 0 < M w := mPos _ (by omega)
  have z : ones (M r) = r := by
    simpa using weight r 1 le_rfl Nat.one_le_two_pow
  intro e
  rw [← e] at z
  rcases orbitClosed (family hw odd) j with a|a|a
  · rw [a,weight _ _ (by omega) (by omega)] at z
    subst r
    omega
  · rw [a,weight _ _ (by omega) (by omega)] at z
    subst r
    omega
  · have t := mMod r
    omega

theorem avoids (hw : 5 ≤ w) (odd : w%2=1) (j r : ℕ) (hr : r%2=1) :
    step^[j] (M w*11) ≠ M r ∧ step^[j] (M w*11) ≠ 2*M r ∧
    step^[j] (M w*11) ≠ 3*M r := by
  refine ⟨noBase hw odd j r hr,?_,?_⟩
  · have o : M w%2=1 := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show w ≠ 0 by omega)
      unfold M
      rw [pow_succ]
      have t : 1 ≤ 2^u := Nat.one_le_two_pow
      omega
    have x := orbitClosed (family hw odd) j
    omega
  · intro e
    apply noBase hw odd (j+1) r hr
    rw [iterate_succ_apply',e,divide]

theorem distinct {v : ℕ} (lt : w < v) : M w*11 < M v*11 := by
  have p := Nat.pow_lt_pow_right (by omega : 1<2) lt
  have b : 1 ≤ 2^w := Nat.one_le_two_pow
  unfold M
  omega

#print axioms weight
#print axioms shape
#print axioms family
#print axioms firstExample
#print axioms minimum
#print axioms avoids
#print axioms distinct

end BitCycles
end
