/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A261751. The cube-prefix condition is a short interval
  containing a power of two. An odd exponent gives at most one
  extra solution per scale and an exact square-root rounding test.
-/
module
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace CubePrefix

def Starts (n : ℕ) := ∃ k : ℕ, (Nat.digits 2 (n^3)).drop k = Nat.digits 2 n
def Match (n k : ℕ) := n^3/2^k=n
def D (r : ℕ) := 2*(2^r)^2
def q (r : ℕ) := Nat.sqrt (D r)
def hit (r : ℕ) := (q r+1)^3/2^(2*r+1)=q r+1

lemma drop (m k : ℕ) : (Nat.digits 2 m).drop k = Nat.digits 2 (m/2^k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    by_cases z : m=0
    · simp [z]
    rw [Nat.digits_eq_cons_digits_div (by omega : 1<2) z,List.drop_succ_cons,ih,
      Nat.div_div_eq_div_mul,pow_succ']

theorem digits (n : ℕ) : Starts n ↔ ∃ k, Match n k := by
  simp only [Starts,drop,Nat.digits_inj_iff,Match]

theorem interval {n : ℕ} (p : 0<n) (k : ℕ) :
    Match n k ↔ 2^k≤n^2 ∧ n^2<2^k+n := by
  have pos : 0<(2:ℕ)^k := by positivity
  constructor
  · intro h
    unfold Match at h
    have l := Nat.div_mul_le_self (n^3) (2^k)
    rw [h] at l
    have u := (Nat.div_lt_iff_lt_mul pos).mp (show n^3/2^k<n+1 by omega)
    constructor
    · by_contra! g
      nlinarith [Nat.mul_lt_mul_of_pos_left g p]
    · by_contra! g
      nlinarith [Nat.mul_le_mul_left n g]
  · rintro ⟨l,u⟩
    apply Nat.div_eq_of_lt_le
    · nlinarith [Nat.mul_le_mul_left n l]
    · have g : n^2+1≤2^k+n := u
      nlinarith [Nat.mul_le_mul_left n g]

theorem even {n : ℕ} (p : 0<n) (r : ℕ) : Match n (2*r) ↔ n=2^r := by
  rw [interval p,Nat.mul_comm 2 r,pow_mul]
  constructor
  · rintro ⟨l,u⟩
    by_contra e
    have v := (Nat.pow_le_pow_iff_left (by omega : 2≠0)).mp l
    have h := Nat.pow_le_pow_left (show 2^r+1≤n by omega) 2
    have g := Nat.mul_le_mul_left n (show 2^r+1≤n by omega)
    have b := Nat.mul_le_mul_left (2^r) (show 2^r+1≤n by omega)
    nlinarith
  · rintro rfl
    exact ⟨le_rfl,by omega⟩

lemma scale (r : ℕ) : 2^(2*r+1)=D r := by
  rw [pow_succ',mul_comm 2 r,pow_mul,D]

lemma stepD (r : ℕ) : D (r+1)=4*D r := by
  unfold D
  rw [pow_succ];ring

lemma nonsquare (r n : ℕ) : D r ≠ n^2 := by
  induction r generalizing n with
  | zero =>
    change 2≠n^2
    by_cases b : n≤1 <;> nlinarith
  | succ r ih =>
    intro e
    rw [stepD] at e
    have h : 2∣n^2 := by rw [← e];exact dvd_mul_of_dvd_left (by omega : 2∣4) _
    obtain ⟨m,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow h
    exact ih m (by nlinarith)

lemma bounds (r : ℕ) : (q r)^2<D r ∧ D r<(q r+1)^2 := by
  exact ⟨lt_of_le_of_ne (Nat.sqrt_le' _) (nonsquare r _).symm,Nat.lt_succ_sqrt' _⟩

theorem odd {n : ℕ} (p : 0<n) (r : ℕ) :
    Match n (2*r+1) ↔ D r<n^2 ∧ (2*n-1)^2<4*D r := by
  rw [interval p,scale]
  have e := nonsquare r n
  have a : 2*n-1+1=2*n := by omega
  constructor
  · rintro ⟨l,h⟩
    exact ⟨lt_of_le_of_ne l e,by nlinarith⟩
  · rintro ⟨l,h⟩
    exact ⟨l.le,by nlinarith⟩

theorem candidate {n : ℕ} (p : 0<n) (r : ℕ) :
    Match n (2*r+1) ↔ n=q r+1 ∧ hit r := by
  constructor
  · intro h
    obtain ⟨v,w⟩ := (interval p _).mp h
    rw [scale] at v w
    have ⟨l,u⟩ := bounds r
    have e : n=q r+1 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with a|a
      · nlinarith
      · nlinarith
    exact ⟨e,by rw [e] at h;exact h⟩
  · rintro ⟨rfl,h⟩
    exact h

theorem all (n : ℕ) : Starts n ↔ n=0 ∨ (∃ r : ℕ, n=2^r) ∨
    ∃ r : ℕ, n=q r+1 ∧ hit r := by
  rw [digits]
  constructor
  · rintro ⟨k,h⟩
    by_cases z : n=0
    · exact Or.inl z
    right
    by_cases b : k%2=0
    · left
      exact ⟨k/2,(even (by omega) _).mp (by rwa [show 2*(k/2)=k by omega])⟩
    · right
      exact ⟨k/2,(candidate (by omega) _).mp (by rwa [show 2*(k/2)+1=k by omega])⟩
  · rintro (rfl|⟨r,rfl⟩|⟨r,rfl,h⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨2*r,(even (by positivity) r).mpr rfl⟩
    · exact ⟨2*r+1,h⟩

#print axioms digits
#print axioms interval
#print axioms even
#print axioms odd
#print axioms all

theorem digitTest (r : ℕ) : hit r ↔ q (r+1)=2*q r+1 := by
  have a := (odd (n:=q r+1) (by omega) r)
  have ⟨_,v⟩ := bounds r
  have ⟨l,u⟩ := bounds (r+1)
  rw [stepD] at l u
  change Match (q r+1) (2*r+1) ↔ _
  rw [a,show 2*(q r+1)-1=2*q r+1 by omega]
  constructor
  · rintro ⟨_,h⟩
    have i : q (r+1)≤2*q r+1 := by
      by_contra! g
      have j := Nat.pow_le_pow_left (show 2*q r+2≤q (r+1) by omega) 2
      nlinarith
    have t : 2*q r+1≤q (r+1) := by
      by_contra! g
      have j := Nat.pow_le_pow_left (show q (r+1)+1≤2*q r+1 by omega) 2
      omega
    omega
  · intro e
    rw [e] at l
    exact ⟨v,l⟩

lemma miss {r : ℕ} (h : ¬hit r) : q (r+1)=2*q r := by
  have g := (digitTest r).not.mp h
  have ⟨l,u⟩ := bounds r
  have ⟨a,b⟩ := bounds (r+1)
  rw [stepD] at a b
  by_contra e
  by_cases i : q (r+1)<2*q r
  · have v := Nat.pow_le_pow_left (show q (r+1)+1≤2*q r by omega) 2
    nlinarith
  · have v := Nat.pow_le_pow_left (show 2*q r+2≤q (r+1) by omega) 2
    nlinarith

lemma expand (r j : ℕ) : D (r+j)=(2^j)^2*D r := by
  rw [D,D,pow_add];ring

theorem unbounded (r : ℕ) : ∃ s≥r, hit s := by
  by_contra! h
  have z (j : ℕ) : q (r+j)=2^j*q r := by
    induction j with
    | zero => simp
    | succ j ih => rw [← add_assoc,miss (h _ (by omega)),ih,pow_succ',mul_assoc]
  let j := 2*q r+1
  let v := 2^j
  have big : 2*q r+1<v := Nat.lt_two_pow_self
  have a := (bounds (r+j)).2
  rw [expand,z] at a
  change v^2*D r<(v*q r+1)^2 at a
  have d := Nat.mul_le_mul_left (v^2) (show (q r)^2+1≤D r from (bounds r).1)
  have g := Nat.mul_le_mul_left v (show 2*q r+2≤v by omega)
  nlinarith only [d,a,g,big,Nat.zero_le (q r)]

theorem gaps (r : ℕ) : ∃ s≥r, ¬hit s := by
  by_contra! h
  have z (j : ℕ) : q (r+j)+1=2^j*(q r+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc,(digitTest _).mp (h _ (by omega)),pow_succ',mul_assoc,← ih]
      ring
  let j := 2*(q r+1)
  let v := 2^j
  have big : 2*(q r+1)<v := Nat.lt_two_pow_self
  have a := (bounds (r+j)).1
  rw [expand] at a
  change (q (r+j))^2<v^2*D r at a
  have d := Nat.mul_le_mul_left (v^2) (show D r+1≤(q r+1)^2 from (bounds r).2)
  have g := Nat.mul_le_mul_left v big.le
  have b : (q (r+j)+1)^2=(v*(q r+1))^2 := congrArg (· ^ 2) (z j)
  have f : q (r+j)+1=v*(q r+1) := z j
  nlinarith only [d,a,g,b,f]

lemma later {n i j : ℕ} (p : 2≤n) (x : Match n i) (y : Match n j) : j≤i := by
  by_contra! h
  have e : 2^(i+1)≤(2:ℕ)^j := Nat.pow_le_pow_right (by omega) h
  rw [pow_succ] at e
  have a := (interval (by omega : 0<n) i).mp x
  have b := (interval (by omega : 0<n) j).mp y
  nlinarith

theorem extra (N : ℕ) : ∃ n>N, Starts n ∧ ∀ r : ℕ, n≠2^r := by
  obtain ⟨r,l,h⟩ := unbounded N
  have a : 2^r≤q r := by
    apply Nat.le_sqrt.mpr
    rw [D,sq]
    omega
  have b : r<2^r := Nat.lt_two_pow_self
  have c : Match (q r+1) (2*r+1) := h
  refine ⟨q r+1,by omega,(digits _).mpr ⟨_,c⟩,?_⟩
  intro s e
  have t := (even (by omega : 0<q r+1) s).mpr e
  have u := later (by omega : 2≤q r+1) t c
  have v := later (by omega : 2≤q r+1) c t
  omega

#print axioms digitTest
#print axioms unbounded
#print axioms gaps
#print axioms extra

end CubePrefix
end
