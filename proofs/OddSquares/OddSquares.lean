/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  OEIS A005411. The Jacobi fraction proposed by Peter Bala (7 Mar 2011).
  Starting point: the propagator Riccati equation of Cvitanovic, Lautrup
  and Pearson (3.53), with the variable x equal to the squared coupling.
  All statements are formal. Depth zero has zero numerator in the tail.
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open PowerSeries Finset
namespace OddSquares
abbrev R := PowerSeries ℚ

def θ (f : R) : R := X * derivative f
lemma tc (f : R) (n : ℕ) : coeff n (θ f) = n*coeff n f := by
  cases n with
  | zero => simp [θ]
  | succ n => rw [θ,coeff_succ_X_mul,coeff_derivative]; push_cast; ring

lemma tprod (f g : R) : θ (f*g) = θ f * g + f * θ g := by
  rw [θ,θ,θ,Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

lemma tsub (f g : R) : θ (f-g) = θ f - θ g := by
  rw [θ,θ,θ,map_sub,mul_sub]

lemma tC (c : ℚ) : θ (C c) = 0 := by simp [θ]
lemma tX : θ X = X := by simp [θ]
lemma tXX : θ (X^2) = 2*X^2 := by rw [sq,tprod,tX];ring

/-- Clear the square of the denominator in a Riccati equation. -/
def err (u a b : ℚ) (p d : R) :=
  p*d-d^2-C a*X*p*d-C u*X*(θ p*d-p*θ d)-C b*X^2*p^2

theorem move (u a b : ℚ) (p d : R) :
    err u a b d (d-C a*X*d-C (b+u*a)*X^2*p) =
    C (b+u*a)*X^2*err u (a+2*u) (b+u*a) p d := by
  unfold err
  rw [tsub,tsub,tprod _ d,tprod (C a) X,tC,tX,tprod _ p,tprod _ (X^2),tXX,tC]
  simp only [map_add,map_mul,map_ofNat]
  ring

/-- The two sequences are linked by two first differences. -/
structure Law where
  u : ℚ
  a : ℕ → ℚ
  b : ℕ → ℚ
  da : ∀ j, a (j+1) = a j + 2*u
  db : ∀ j, b (j+1) = b j + u*a j

variable (L : Law)

def pair : ℕ → ℕ → R × R
  | 0,_ => (0,1)
  | h+1,j =>
    let y := pair h (j+1)
    (y.2, y.2-C (L.a j)*X*y.2-C (L.b (j+1))*X^2*y.1)

def W (h j : ℕ) := ∏ k ∈ range h, L.b (j+1+k)

lemma normal (h j : ℕ) : constantCoeff (pair L h j).2 = 1 := by
  induction h generalizing j with
  | zero => simp [pair]
  | succ h ih => rw [pair];simp [ih]

theorem residual (h j : ℕ) :
    err L.u (L.a j) (L.b j) (pair L h j).1 (pair L h j).2 =
      -(X^(2*h)*C (W L h j)) := by
  induction h generalizing j with
  | zero => simp [pair,W,err,θ]
  | succ h ih =>
    rw [pair]
    dsimp only
    rw [L.db,move,← L.da,← L.db,ih]
    have e : W L (h+1) j = W L h (j+1) * L.b (j+1) := by
      simp only [W,prod_range_succ',Nat.add_zero]
      have s : ∀ k, j+1+(k+1) = j+1+1+k := by intros;omega
      congr 1
      exact prod_congr rfl (fun k _ => by rw [s])
    rw [e,map_mul,show 2*(h+1)=2*h+2 by omega,pow_add]
    ring

lemma preserve (E : R) (k : ℕ) (h : X^k ∣ E) : X^k ∣ θ E := by
  rw [X_pow_dvd_iff] at *
  intro n hn
  rw [tc,h n hn,mul_zero]

lemma compare {u a b : ℚ} {Y : R} (hy : Y = 1 + C a*X*Y + C u*X*θ Y + C b*X^2*Y^2)
    {p d : R} (hd : constantCoeff d = 1) (k : ℕ) (he : X^k ∣ d*Y-p) :
    X^(k+1) ∣ (d*Y-p) + err u a b p d := by
  let E := d*Y-p
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr (show constantCoeff (d-1) = 0 by rw [map_sub,hd,map_one,sub_self])
  let v := C a*d + C b*X*(d*Y+p) - C u*θ d - q
  have id : E+err u a b p d = X*(E*v+C u*d*θ E) := by
    dsimp only [E,v,err]
    rw [tsub,tprod]
    linear_combination d^2*hy - (d*Y-p)*hq
  rw [id,pow_succ']
  exact mul_dvd_mul_left X (dvd_add (dvd_mul_of_dvd_left he _)
    (dvd_mul_of_dvd_right (preserve _ k he) _))

theorem transfer {u a b : ℚ} {Y : R} (hy : Y = 1 + C a*X*Y + C u*X*θ Y + C b*X^2*Y^2)
    {p d : R} (hd : constantCoeff d = 1) (k : ℕ) (he : X^k ∣ err u a b p d) :
    X^k ∣ d*Y-p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih ((pow_dvd_pow X (Nat.le_succ k)).trans he)
    exact (dvd_add_left he).mp (compare hy hd k h)

def qed : Law where
  u := 2
  a j := 4*(j+1)
  b j := (2*j+1)^2
  da j := by push_cast;ring
  db j := by push_cast;ring

def Equation (A : R) := A = 1 + 2*X*θ A + X*A^2

lemma shifted {A : R} (h : Equation A) :
    ∃ Y : R, A = 1+X*Y ∧
      Y = 1+C (qed.a 0)*X*Y+C qed.u*X*θ Y+C (qed.b 0)*X^2*Y^2 := by
  unfold Equation at h
  have c : constantCoeff A = 1 := by
    have e := congrArg constantCoeff h
    simpa using e
  obtain ⟨Y,hY⟩ := X_dvd_iff.mpr (show constantCoeff (A-1) = 0 by simp [c])
  have e : A = 1+X*Y := by linear_combination hY
  refine ⟨Y,e,?_⟩
  rw [e,show θ (1+X*Y) = X*Y+X*θ Y from by
    have s : θ (1+X*Y) = θ (X*Y) := by simp [θ,map_add]
    rw [s,tprod,tX]] at h
  norm_num [qed,map_ofNat]
  apply mul_left_cancel₀ (X_ne_zero (R:=ℚ))
  linear_combination h

abbrev P (h : ℕ) := (pair qed h 0).1
abbrev D (h : ℕ) := (pair qed h 0).2
abbrev missed (h : ℕ) := ∏ k ∈ range h, (2*(k:ℚ)+3)^2

theorem exactError {A : R} (hA : Equation A) (h : ℕ) :
    IsUnit (D h) ∧ X^(2*h+2) ∣ D h*A - (D h+X*P h) - X^(2*h+1)*C (missed h) := by
  have n : constantCoeff (D h) = 1 := normal qed h 0
  refine ⟨by simp [PowerSeries.isUnit_iff_constantCoeff,n],?_⟩
  obtain ⟨Y,rfl,hy⟩ := shifted hA
  have w : W qed h 0 = missed h := by
    refine prod_congr rfl fun k _ => ?_
    dsimp [qed]
    push_cast
    ring
  have r : err qed.u (qed.a 0) (qed.b 0) (P h) (D h) = -(X^(2*h)*C (missed h)) := by
    rw [← w];exact residual qed h 0
  have e := compare hy n (p:=P h) (2*h) (transfer hy n (p:=P h) (2*h) (by rw [r];simp))
  rw [r] at e
  convert! mul_dvd_mul_left X e using 1
  · rw [pow_succ' X (2*h+1)]
  · rw [pow_succ X (2*h)];ring

#print axioms move
#print axioms residual
#print axioms exactError
/-- The coefficient form of the propagator equation. -/
def count : ℕ → ℚ
  | 0 => 1
  | n+1 => 2*n*count n + ∑ i : Fin (n+1), count i.val * count (n-i.val)
termination_by n => n
decreasing_by all_goals omega

theorem propagator : Equation (mk count) := by
  unfold Equation
  ext n
  cases n with
  | zero => simp [count]
  | succ n =>
    rw [coeff_mk,count,Fin.sum_univ_eq_sum_range (fun i => count i*count (n-i)),
      map_add,map_add,coeff_one,ite_eq_right (by omega),mul_assoc (2:R) X,two_mul (X*θ (mk count)),map_add,
      coeff_succ_X_mul,tc,coeff_mk,coeff_succ_X_mul,pow_two,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk count) * coeff j (mk count))]
    simp only [coeff_mk]
    ring

theorem conjecture (h : ℕ) :
    IsUnit (D h) ∧ X^(2*h+2) ∣ D h*mk count - (D h+X*P h) - X^(2*h+1)*C (missed h) :=
  exactError propagator h

theorem firstMissed (h : ℕ) :
    coeff (2*h+1) (D h*mk count - (D h+X*P h)) = missed h ∧ 0 < missed h := by
  have e := X_pow_dvd_iff.mp (conjecture h).2 (2*h+1) (by omega)
  rw [map_sub,sub_eq_zero] at e
  constructor
  · rw [e,show ∀ k, coeff k (X^k*C (missed h)) = missed h from by
      intro k
      rw [mul_comm,coeff_C_mul,coeff_X_pow,ite_eq_left rfl,mul_one]]
  · exact prod_pos fun _ _ => by positivity

#print axioms conjecture
#print axioms firstMissed

end OddSquares
end
