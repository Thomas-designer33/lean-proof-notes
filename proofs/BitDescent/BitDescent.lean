/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Classification for the positive binary sorting dynamics of A271497.
  A short descent takes every positive integer to a parametrized cycle.
-/
module
public import BitCycles
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section
noncomputable section
namespace BitDescent
open BitCycles Function
variable {n w z q : ℕ}

theorem lower (n : ℕ) : M (ones n) ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases t : n=0
    · simp [t,M,ones]
    have u := ih (n/2) (by omega)
    rw [low n]
    unfold M at *
    by_cases b : n%2=0
    · rw [b,zero_add]; omega
    · rw [show n%2=1 by omega,pow_add,pow_one]
      omega

theorem positive (hn : 0<n) : 0<ones n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [low n]
    by_cases b : n/2=0
    · omega
    · have := ih (n/2) (by omega) (by omega)
      omega

theorem length (n : ℕ) : len n = ones n + zeros n := by
  have u := lower n
  have v : n < 2^(len n) := Nat.lt_base_pow_length_digits (by omega)
  have z : ones n ≤ len n := by
    by_contra! h
    have k := Nat.pow_lt_pow_right (by omega : 1<2) h
    unfold M at u
    omega
  unfold zeros
  omega

theorem narrow (hn : 0<n) : 2^(len n) ≤ 2*n := by
  have h := positive hn
  have l := length n
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show len n≠0 by omega)
  have e : 2^i ≤ n := (Nat.lt_digits_length_iff (by omega : 1<2) n).mp
    (show i < len n by omega)
  rw [hi,pow_succ]
  omega

theorem full (hz : zeros n=0) : n = M (ones n) := by
  have u := lower n
  have v : n < 2^(len n) := Nat.lt_base_pow_length_digits (by omega)
  rw [length,hz,add_zero] at v
  unfold M at *
  omega

theorem weightM (w : ℕ) : ones (M w) = w := by
  simpa using weight w 1 le_rfl Nat.one_le_two_pow

theorem lenM (w : ℕ) : len (M w) = w := by
  have u : len (M w) ≤ w := (Nat.digits_length_le_iff (by omega : 1<2) _).mpr
    (by unfold M; have z : 1 ≤ 2^w := Nat.one_le_two_pow; omega)
  have v := length (M w)
  rw [weightM] at v
  omega

theorem pairPos (hw : 0<w) (z : ℕ) : 0 < pair w z := Nat.mul_pos (mPos _ hw) (Nat.succ_pos _)

theorem small (w : ℕ) (hz : 0<z) : 2*pair w z < 3*2^(w+z) := by
  have a : 2 ≤ 2^z := Nat.pow_le_pow_right (by omega : 0<2) hz
  have b := Nat.mul_le_mul_left (2^w) a
  rw [pair,M,Nat.sub_mul,one_mul,mul_add,mul_one,pow_add]
  have c : 0 < 2^w*2^z := by positivity
  omega

theorem short (hn : 0<n) : pair (ones n) (zeros n) < 3*n := by
  by_cases b : zeros n=0
  · rw [pair,b,← full b,pow_zero]
    omega
  · have x := small (ones n) (show 0<zeros n by omega)
    rw [← length] at x
    have t := narrow hn
    omega

theorem sparse (hw : 0<w) (lt : w<z) :
    ones (pair w z) = 2*w ∧ zeros (pair w z) = z-w := by
  have a : M w < 2^w := by unfold M; have : 1 ≤ 2^w := Nat.one_le_two_pow; omega
  have b := Nat.pow_lt_pow_right (by omega : 1<2) lt
  have f : pair w z = M w + 2^z*M w := by unfold pair; ring
  have o : ones (pair w z) = 2*w := by
    rw [f,addBlock _ _ _ (by omega),weightM,two_mul]
  have l : len (pair w z) = w+z := by
    have lo : 2^(w+z) ≤ 2*pair w z := by
      have r : 2^w ≤ 2*M w := by
        have u := mPos _ hw
        unfold M at *
        omega
      have t := Nat.mul_le_mul_left (2^z) r
      rw [pow_add,mul_comm,f]
      nlinarith only [t,Nat.zero_le (M w)]
    have hi : pair w z < 2^(w+z) := by
      have v : 2^w = M w+1 := by unfold M; omega
      rw [f,pow_add,v,add_mul,one_mul,mul_comm (2^z)]
      omega
    obtain ⟨i,hi'⟩ := Nat.exists_eq_succ_of_ne_zero (show w+z≠0 by omega)
    rw [hi',pow_succ] at lo
    rw [hi'] at hi ⊢
    exact lengthEq _ _ (by omega) hi
  exact ⟨o,by unfold zeros;omega⟩

theorem dense (lt : z<w) :
    ones (pair w z)=w ∧ zeros (pair w z)=z+1 := by
  have t : 1 ≤ 2^z := Nat.one_le_two_pow
  exact shape w z _ (by omega) (by rw [pow_succ];omega)
    (Nat.pow_lt_pow_right (by omega : 1<2) lt)

theorem divTest (w z : ℕ) : 3 ∣ pair w z ↔ w%2=0 ∨ z%2=1 := by
  rw [pair,Nat.prime_three.dvd_mul]
  have a := mMod w
  have b := powMod z
  omega

theorem quotientShape (lt : z<w) (eq : 2^(z+1)+1=3*q) :
    ones (M w*q) = w ∧ zeros (M w*q) = z := by
  cases z with
  | zero =>
    norm_num at eq
    rw [show q=1 by omega,mul_one,zeros,lenM,weightM,Nat.sub_self]
    exact ⟨rfl,rfl⟩
  | succ z =>
    rw [pow_succ,pow_succ] at eq
    have u : 1 ≤ 2^z := Nat.one_le_two_pow
    have a : q ≤ 2^(z+1) := by rw [pow_succ];omega
    exact shape w z q (by omega) a (a.trans (Nat.pow_le_pow_right (by omega) lt.le))

structure Index (w z q : ℕ) : Prop where
  odd : w%2=1
  even : z%2=0
  bound : z<w
  eq : 2^(z+1)+1=3*q
  good : ¬ 3 ∣ q

theorem upperStep (odd : w%2=1) (even : z%2=0) (lt : z<w) :
    step (pair w z) = pair w (z+1) :=
  sort _ _ _ (by rw [divTest];omega) (dense lt)

theorem orbit (i : Index w z q) : Orbit (M w*q) (pair w z) (pair w (z+1)) := by
  refine ⟨sort _ _ _ ?_ (quotientShape i.bound i.eq),upperStep i.odd i.even i.bound,?_⟩
  · rw [Nat.prime_three.dvd_mul]
    have t := mMod w
    exact not_or.mpr ⟨by have := i.odd;omega,i.good⟩
  · rw [pair,i.eq,show M w*(3*q)=3*(M w*q) by ring,divide]

theorem ordered (i : Index w z q) :
    0 < M w*q ∧ M w*q < pair w z ∧ pair w z < pair w (z+1) := by
  have t := i.eq
  rw [pow_succ] at t
  have h : 1 ≤ 2^z := Nat.one_le_two_pow
  have p := mPos w (by have := i.bound; omega)
  unfold pair
  rw [pow_succ]
  exact ⟨Nat.mul_pos p (by omega),Nat.mul_lt_mul_of_pos_left (by omega) p,
    Nat.mul_lt_mul_of_pos_left (by omega) p⟩

#print axioms sparse
#print axioms quotientShape
#print axioms orbit
#print axioms ordered

def Reaches (n : ℕ) : Prop := ∃ w z q j, Index w z q ∧ step^[j] n = M w*q

theorem back {x y : ℕ} (s : step x = y) (h : Reaches y) : Reaches x := by
  obtain ⟨w,z,q,j,i,e⟩ := h
  exact ⟨w,z,q,j+1,i,by rw [iterate_succ_apply,s,e]⟩

theorem classify (n : ℕ) (hn : 0 < n) : Reaches n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have shrink (x : ℕ) (p : 0<x) (b : x < 3*n) (t : 3 ∣ x) : Reaches x := by
      apply back (show step x=x/3 by rw [step,ite_eq_left t])
      exact ih (x/3) (by omega) (by omega)
    by_cases t : 3 ∣ n
    · exact shrink n hn (by omega) t
    let u := ones n
    let v := zeros n
    have up : 0 < u := positive hn
    have l : len n = u+v := length n
    apply back (sort n u v t ⟨rfl,rfl⟩)
    by_cases t₁ : 3 ∣ pair u v
    · exact shrink _ (pairPos up _) (short hn) t₁
    rw [divTest] at t₁
    have odd : u%2=1 := by omega
    have even : v%2=0 := by omega
    rcases lt_or_ge u v with lt|ge
    · apply back (sort _ _ _ (by rw [divTest];exact t₁) (sparse up lt))
      have r := small (2*u) (show 0<v-u by omega)
      have s := narrow hn
      rw [l,← show 2*u+(v-u)=u+v by omega] at s
      exact shrink _ (pairPos (by omega) _) (by omega) (by rw [divTest];omega)
    · have lt : v<u := by omega
      apply back (upperStep odd even lt)
      have eq : 3 ∣ 2^(v+1)+1 := by
        have a := powMod (v+1)
        omega
      obtain ⟨k,hk⟩ := eq
      apply back (show step (pair u (v+1))=M u*k by
        rw [pair,hk,show M u*(3*k)=3*(M u*k) by ring,divide])
      by_cases a : 3 ∣ k
      · have d := quotientShape lt hk
        have e : M u*k < 2^len (M u*k) := Nat.lt_base_pow_length_digits (by omega)
        rw [length,d.1,d.2,← l] at e
        have r := narrow hn
        exact shrink _ (Nat.mul_pos (mPos u up) (by omega)) (by omega) (dvd_mul_of_dvd_right a _)
      · exact ⟨u,v,k,0,⟨odd,even,lt,hk,a⟩,rfl⟩

theorem everyPositive (n : ℕ) (hn : 0<n) :
    ∃ w z q j, Index w z q ∧ step^[j] n = M w*q ∧
      M w*q < pair w z ∧ pair w z < pair w (z+1) ∧
      Orbit (M w*q) (pair w z) (pair w (z+1)) := by
  obtain ⟨u,v,k,j,i,e⟩ := classify n hn
  exact ⟨u,v,k,j,i,e,(ordered i).2.1,(ordered i).2.2,orbit i⟩

theorem eventuallyThree (n : ℕ) (hn : 0<n) :
    ∃ j, ∀ k ≥ j, step^[k+3] n = step^[k] n ∧ step^[k+1] n ≠ step^[k] n ∧
      step^[k+2] n ≠ step^[k] n := by
  obtain ⟨u,v,q,j,i,e,a,b,h⟩ := everyPositive n hn
  refine ⟨j,?_⟩
  intro k hk
  have r : step^[k] n=M u*q ∨ step^[k] n=pair u v ∨ step^[k] n=pair u (v+1) := by
    rw [← Nat.sub_add_cancel hk,iterate_add_apply,e]
    exact orbitClosed h _
  rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply']
  rcases r with r|r|r
  · rw [r,h.1,h.2.1,h.2.2];omega
  · rw [r,h.2.1,h.2.2,h.1];omega
  · rw [r,h.2.2,h.1,h.2.1];omega

#print axioms everyPositive
#print axioms eventuallyThree

end BitDescent
end
