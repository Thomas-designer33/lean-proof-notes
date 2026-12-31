/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A262202. Pair complementary divisors, remove every square divisor
  and count what remains with prime exponents. This gives the exact
  two-prime formula and the characterization proposed by Israel.
-/
module
public import Mathlib.Data.Nat.Factorization.Root
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace UnpairedSquares
open Nat Finset

def a (n : ℕ) := #(n.divisors.filter fun d => d^2<n ∧ ¬d^2∣n)
def below (n : ℕ) := #(n.divisors.filter fun d => d^2≤n)
def T (n : ℕ) := ∏ p ∈ n.primeFactors, (n.factorization p+1)
def S (n : ℕ) := ∏ p ∈ n.primeFactors, (n.factorization p/2+1)

lemma squareCount {n : ℕ} (p : n≠0) :
    #(n.divisors.filter fun d => d^2∣n) = S n := by
  have e : floorRoot 2 n ∣ n :=
    dvd_trans (dvd_pow_self _ (by omega : 2≠0)) floorRoot_pow_dvd
  have u : floorRoot 2 n ≠ 0 := floorRoot_ne_zero.mpr ⟨by omega,p⟩
  have l : (floorRoot 2 n).primeFactors ⊆ n.primeFactors := by
    intro q h
    obtain ⟨h,d,_⟩ := mem_primeFactors.mp h
    exact mem_primeFactors.mpr ⟨h,d.trans e,p⟩
  simp only [pow_dvd_iff_dvd_floorRoot,divisors_filter_dvd_of_dvd p e,card_divisors u]
  calc
    _ = ∏ q ∈ n.primeFactors, ((floorRoot 2 n).factorization q+1) := by
      apply prod_subset l
      intro q h ne
      have z : ¬q∣floorRoot 2 n := fun b => ne <| mem_primeFactors.mpr
        ⟨prime_of_mem_primeFactors h,b,u⟩
      rw [factorization_eq_zero_of_not_dvd z,zero_add]
    _ = S n := by simp [S,factorization_floorRoot]

theorem subtractSquares {n : ℕ} (p : n≠0) : below n=a n+S n := by
  rw [← squareCount p,below,a,card_filter,card_filter,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  by_cases h : d^2∣n
  · simp [h,Nat.le_of_dvd (Nat.pos_of_ne_zero p) h]
  · have e : d^2≠n := fun v => h (dvd_of_eq v)
    simp [h,le_iff_lt_or_eq,e]

lemma pairing {n d : ℕ} (h : d∈n.divisors) : n<d^2 ↔ (n/d)^2<n := by
  have e := Nat.mul_div_cancel' (dvd_of_mem_divisors h)
  have x := pos_of_mem_divisors h
  have y : 0<n/d := Nat.div_pos (divisor_le h) x
  calc
    n<d^2 ↔ n/d<d := by
      have g : d*(n/d)<d*d ↔ n/d<d := Nat.mul_lt_mul_left x
      rwa [e,← sq] at g
    _ ↔ (n/d)^2<n := by
      rw [sq,← Nat.mul_lt_mul_right y,e]

theorem half {n : ℕ} (p : n≠0) : below n=(T n+1)/2 := by
  let lt := n.divisors.filter fun d => d^2<n
  let eq := n.divisors.filter fun d => d^2=n
  have u : #eq ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have e := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact (Nat.pow_left_injective (by omega : 2≠0)) e
  have su : below n=#lt+#eq := by
    unfold below lt eq
    rw [card_filter,card_filter,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    by_cases e : d^2=n
    · simp [e]
    · simp [le_iff_lt_or_eq,e]
  have uv : below n+#lt=T n := by
    have b : #(n.divisors.filter fun d => ¬d^2≤n)=#lt := by
      unfold lt
      rw [card_filter,card_filter,← Nat.sum_div_divisors n (fun d => if d^2<n then 1 else 0)]
      apply sum_congr rfl
      intro d hd
      simp only [not_le,pairing hd]
    rw [below,← b,card_filter_add_card_filter_not,Nat.card_divisors p,T]
  omega

theorem formula {n : ℕ} (p : n≠0) : a n+S n=(T n+1)/2 :=
  (subtractSquares p).symm.trans (half p)

theorem twoFactors {n x y : ℕ} (p : n≠0) (h : n.primeFactors={x,y}) (d : x≠y) :
    a n=((n.factorization x+1)/2)*((n.factorization y+1)/2) := by
  have t := formula p
  unfold S T at t
  rw [h,prod_pair d,prod_pair d] at t
  let i := n.factorization x
  let j := n.factorization y
  let r (i : ℕ) := (i+1)/2
  let e (i : ℕ) := (i+1)%2
  have l (z : ℕ) : z+1=2*r z+e z := by unfold r e;omega
  have g (z : ℕ) : z/2+1=r z+e z := by unfold r e;omega
  have w : (i+1)*(j+1)+e i*e j = 2*(r i*r j)+2*((i/2+1)*(j/2+1)) := by
    rw [l i,l j,g i,g j];ring
  have b := Nat.mul_le_mul (show e i≤1 by unfold e;omega) (show e j≤1 by unfold e;omega)
  change a n+(i/2+1)*(j/2+1)=((i+1)*(j+1)+1)/2 at t
  change a n=r i*r j
  omega

#print axioms formula
#print axioms twoFactors

lemma expPos {n x : ℕ} (h : x∈n.primeFactors) : 0<n.factorization x := by
  obtain ⟨p,d,z⟩ := mem_primeFactors.mp h
  exact p.factorization_pos_of_dvd z d

lemma sparse {n : ℕ} (p : n≠0) (h : #n.primeFactors≤1) : a n=0 := by
  have e := formula p
  unfold S T at e
  by_cases z : #n.primeFactors=0
  · rw [card_eq_zero.mp z,prod_empty,prod_empty] at e
    omega
  obtain ⟨x,hx⟩ := card_eq_one.mp (show #n.primeFactors=1 by omega)
  rw [hx,prod_singleton,prod_singleton] at e
  omega

lemma ratio (n : ℕ) : 3^(#n.primeFactors)*S n≤2^(#n.primeFactors)*T n := by
  unfold S T
  rw [← prod_const (s:=n.primeFactors) 3,← prod_const (s:=n.primeFactors) 2,
    ← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod
  intro x hx
  have h := expPos hx
  omega

theorem many {n : ℕ} (p : n≠0) (h : 3≤#n.primeFactors) : 2≤a n := by
  let k := #n.primeFactors
  have u : 2^k≤T n := by
    unfold k T
    rw [← prod_const (s:=n.primeFactors) 2]
    exact prod_le_prod fun x hx => by have v := expPos hx;omega
  have b (t : ℕ) (q : 3≤t) : 27*2^t≤8*3^t := by
    induction t, q using Nat.le_induction with
    | base => norm_num
    | succ t _ ih => rw [pow_succ,pow_succ];omega
  have z := Nat.mul_le_mul_right (S n) (b k h)
  have v := Nat.mul_le_mul_left 8 (ratio n)
  have d : 27*S n≤8*T n := by
    suffices 2^k*(27*S n)≤2^k*(8*T n) from Nat.le_of_mul_le_mul_left this (by positivity)
    change 8*(3^k*S n)≤8*(2^k*T n) at v
    nlinarith only [z,v]
  have l : 2^3≤(2:ℕ)^k := Nat.pow_le_pow_right (by omega) h
  have f := formula p
  omega

theorem classification {n : ℕ} (p : n≠0) :
    a n=1 ↔ ∃ x y i j : ℕ, x.Prime ∧ y.Prime ∧ x≠y ∧ 1≤i ∧ i≤2 ∧
      1≤j ∧ j≤2 ∧ n=x^i*y^j := by
  constructor
  · intro h
    have l : 2≤#n.primeFactors := by
      by_contra! e
      have u := sparse p (by omega)
      omega
    have u : #n.primeFactors≤2 := by
      by_contra! e
      have v := many p (by omega)
      omega
    obtain ⟨x,y,d,g⟩ := card_eq_two.mp (show #n.primeFactors=2 by omega)
    have hx : x∈n.primeFactors := by simp [g]
    have hy : y∈n.primeFactors := by simp [g]
    have t := (twoFactors p g d).symm.trans h
    have r := Nat.eq_one_of_dvd_one (show (n.factorization x+1)/2 ∣ 1 from
      ⟨_,t.symm⟩)
    have s := Nat.eq_one_of_dvd_one (show (n.factorization y+1)/2 ∣ 1 from
      ⟨_,(mul_comm _ _).trans t |>.symm⟩)
    refine ⟨x,y,n.factorization x,n.factorization y,prime_of_mem_primeFactors hx,
      prime_of_mem_primeFactors hy,d,expPos hx,by omega,expPos hy,by omega,?_⟩
    have v := prod_primeFactors_pow_factorization p
    rwa [g,prod_pair d] at v
  · rintro ⟨x,y,i,j,hx,hy,d,l,u,l',u',rfl⟩
    have a : x^i≠0 := pow_ne_zero _ hx.ne_zero
    have b : y^j≠0 := pow_ne_zero _ hy.ne_zero
    have g : (x^i*y^j).primeFactors={x,y} := by
      rw [primeFactors_mul a b,primeFactors_pow x (by omega),primeFactors_pow y (by omega),
        hx.primeFactors,hy.primeFactors]
      simp
    rw [twoFactors p g d,factorization_mul a b,hx.factorization_pow,hy.factorization_pow]
    simp [d,d.symm,show (i+1)/2=1 by omega,show (j+1)/2=1 by omega]

#print axioms many
#print axioms classification

end UnpairedSquares
end
