/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A progression of missing partners in Alex Ratushnyak's OEIS A401860.
  Two primes, two sum-of-squares obstructions, no search for partners.
-/
module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Partners

def Square (x : ℕ) : Prop := ∃ s : ℕ, x=s^2
def Triangular (x : ℕ) : Prop := ∃ u : ℕ, 2*x=u*(u+1)
def Partner (n k : ℕ) : Prop :=
  0<k ∧ ((Square (n+k) ∧ Triangular (n*k)) ∨ (Square (n*k) ∧ Triangular (n+k)))
def Missing (n : ℕ) : Prop := ∀ k : ℕ, ¬Partner n k

variable {p n k x y : ℕ}

/-- For the two primes we need, the binomial theorem gives Fermat's
    identity immediately by induction. -/
theorem cube (x : ℕ) : (x:ZMod 3)^3=x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.cast_succ]
    have h : (3:ZMod 3)=0 := by exact_mod_cast ZMod.natCast_self 3
    linear_combination ih+((x:ZMod 3)^2+x)*h

theorem seventh (x : ℕ) : (x:ZMod 7)^7=x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.cast_succ]
    have h : (7:ZMod 7)=0 := by exact_mod_cast ZMod.natCast_self 7
    linear_combination ih+((x:ZMod 7)^6+3*(x:ZMod 7)^5+5*(x:ZMod 7)^4+
      5*(x:ZMod 7)^3+3*(x:ZMod 7)^2+x)*h

/-- A sum of squares divisible by p is divisible by p².
    The even exponent (p+1)/2 removes the minus sign. -/
theorem both (pr : p.Prime) (odd : ¬p∣2) (shape : ∃ t : ℕ, p+1=2*(2*t))
    (ferm : ∀ a : ℕ, (a:ZMod p)^p=a) (dv : p∣x^2+y^2) : p∣x ∧ p∣y := by
  obtain ⟨t,e⟩ := shape
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at eq
  have pow (a : ℕ) : ((a:ZMod p)^2)^(2*t)=(a:ZMod p)^2 := by
    rw [← pow_mul,← e,pow_succ,ferm,sq]
  have same : (x:ZMod p)^2=(y:ZMod p)^2 := by
    calc
      _ = ((x:ZMod p)^2)^(2*t) := (pow x).symm
      _ = ((y:ZMod p)^2)^(2*t) := by
        rw [eq_neg_of_add_eq_zero_left eq,pow_mul,neg_sq,pow_mul]
      _ = _ := pow y
  have zero : (2:ZMod p)*(x:ZMod p)^2=0 := by linear_combination eq+same
  have two : p∣2*x^2 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact zero)
  have xx : p∣x^2 := (pr.dvd_mul.mp two).resolve_left odd
  have yy : p∣y^2 := by
    rw [← ZMod.natCast_eq_zero_iff] at xx ⊢
    push_cast at xx ⊢
    exact same.symm.trans xx
  exact ⟨pr.dvd_of_dvd_pow xx,pr.dvd_of_dvd_pow yy⟩

theorem triangular_identity (h : Triangular x) : ∃ t : ℕ, t^2=8*x+1 := by
  obtain ⟨u,eq⟩ := h
  exact ⟨2*u+1,by nlinarith⟩

theorem first (a : ℕ) (eq : n=7*a+6) (exc : n%49≠27) (sq : Square (n+k)) (tr : Triangular (n*k)) :
    False := by
  obtain ⟨s,hs⟩ := sq
  obtain ⟨t,ht⟩ := triangular_identity tr
  have norm : t^2+8*n^2=8*n*s^2+1 := by rw [← hs,ht]; ring
  rw [eq] at norm
  ring_nf at norm
  have dv : 7∣t^2+s^2 := by omega
  obtain ⟨dl,dr⟩ := both Nat.prime_seven (by omega) ⟨2,rfl⟩ seventh dv
  obtain ⟨u,hu⟩ := dl
  obtain ⟨v,hv⟩ := dr
  rw [hu,hv] at norm
  ring_nf at norm
  omega

theorem second (a : ℕ) (eq : n=3*a+1) (exc : n%9≠1) (sq : Square (n*k)) (tr : Triangular (n+k)) :
    False := by
  obtain ⟨s,hs⟩ := sq
  obtain ⟨t,ht⟩ := triangular_identity tr
  rw [eq] at hs ht
  ring_nf at hs ht
  have dv : 3∣t^2+s^2 := by omega
  obtain ⟨dl,dr⟩ := both Nat.prime_three (by omega) ⟨1,rfl⟩ cube dv
  obtain ⟨u,hu⟩ := dl
  obtain ⟨v,hv⟩ := dr
  rw [hu] at ht
  rw [hv] at hs
  ring_nf at hs ht
  have three : 3∣k := by omega
  obtain ⟨w,hw⟩ := three
  rw [hw] at hs ht
  ring_nf at hs ht
  omega

/-- Twelve residue classes modulo 441, specified without listing them. -/
theorem obstruction (a : n%7=6) (b : n%49≠27) (c : n%3=1) (d : n%9≠1) :
    Missing n := by
  rintro k ⟨_,⟨s,h⟩|⟨s,h⟩⟩
  · exact first (n/7) (by omega) b s h
  · exact second (n/3) (by omega) d s h

theorem progression (t : ℕ) : Missing (441*t+13) :=
  obstruction (by omega) (by omega) (by omega) (by omega)

theorem A401860 : Set.Infinite {n : ℕ | Missing n} := by
  have inj : Function.Injective (fun t : ℕ => 441*t+13) := by
    intro a b eq
    dsimp at eq
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨t,rfl⟩
  exact progression t

#print axioms first
#print axioms second
#print axioms obstruction
#print axioms progression
#print axioms A401860
end Partners
