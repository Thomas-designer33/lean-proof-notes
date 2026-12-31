/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A273691. Heron's formula at a rational diagonal.
  The reduced denominator cannot contain 2 or 3, and each rescaled
  triangle contributes a multiple of six to the area.
-/
module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace HeronSplit

def heron (x y t : ℤ) := (2*x*y)^2 - (x^2+y^2-t^2)^2

lemma bothEven {a b c : ℤ} (h : a^2+b^2=(2*c)^2) : 2 ∣ a ∧ 2 ∣ b := by
  have u := Int.sq_emod_four a
  have v := Int.sq_emod_four b
  rw [mul_pow] at h
  norm_num at h
  omega

lemma evenArea {x y t r : ℤ} (h : r^2 = heron x y t) : 8 ∣ r := by
  have m : r^2+(x^2+y^2-t^2)^2=(2*(x*y))^2 := by
    unfold heron at h
    linear_combination h
  have v := (bothEven m).2
  have z (u : ℤ) : u^2%4=u%2 := Int.sq_emod_four u
  obtain ⟨s,hs⟩ : 2 ∣ x+y+t := by
    have a := z x
    have b := z y
    have c := z t
    omega
  have e : r^2 = 4^2*(s*(s-x)*(s-y)*(s-t)) := by
    rw [show t=2*s-x-y by omega] at h ⊢
    unfold heron at h
    linear_combination h
  obtain ⟨a,ha⟩ : 4 ∣ r := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_,e⟩
  have f : a^2=s*(s-x)*(s-y)*(s-t) := by
    rw [ha] at e
    apply mul_left_cancel₀ (show (16:ℤ)≠0 by norm_num)
    linear_combination e
  have odd (b : ℤ) (hb : b ∣ s*(s-x)*(s-y)*(s-t)) (na : ¬2 ∣ a) : ¬2 ∣ b := by
    intro d
    have u := d.trans hb
    rw [← f,sq] at u
    exact (Int.prime_two.dvd_mul.mp u).elim na na
  suffices 2 ∣ a by omega
  by_contra na
  have u := odd s (by exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) na
  have i := odd (s-x) (by exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) na
  have j := odd (s-y) (by exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) na
  have k := odd (s-t) (dvd_mul_left _ _) na
  obtain ⟨b,rfl⟩ : 2 ∣ x := by omega
  obtain ⟨c,rfl⟩ : 2 ∣ y := by omega
  obtain ⟨d,rfl⟩ : 2 ∣ t := by omega
  rw [ha] at m
  have v' : a^2+(b^2+c^2-d^2)^2=(2*(b*c))^2 := by
    apply mul_left_cancel₀ (show (16:ℤ)≠0 by norm_num)
    linear_combination m
  exact na (bothEven v').1

abbrev K := ZMod 3
lemma cube (x : K) : x^3=x := ZMod.pow_card x
lemma fourth (x : K) : x^4=x^2 := by rw [pow_succ x 3,cube,sq]

lemma threeArea {x y t r : ℤ} (h : r^2 = heron x y t) : 3 ∣ r := by
  have v : ∀ a b c u : K, u^2=(2*a*b)^2-(a^2+b^2-c^2)^2 → u=0 := by
    intro a b c u e
    have m : (3:K)=0 := by simpa using CharP.cast_eq_zero K 3
    let j := a^2+b^2+c^2-1
    have z : u^2+1=j^2 := by
      unfold j
      linear_combination e - 2*fourth a - 2*fourth b - 2*fourth c
    by_contra ne
    have s : u^2=1 := ZMod.pow_card_sub_one_eq_one ne
    have q : j^2=2 := by rw [← z,s];ring
    have b' := fourth j
    rw [show j^4=(j^2)^2 by ring,q] at b'
    have o : (1:K)=0 := by linear_combination m - b'
    exact one_ne_zero o
  rw [← show ((3:ℕ):ℤ) = 3 by norm_num,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply v x y t
  unfold heron at h
  have z := congrArg (Int.cast : ℤ → K) h
  push_cast at z
  exact z

theorem triangle {x y t r : ℤ} (h : r^2 = heron x y t) : 24 ∣ r := by
  have a := evenArea h
  have b := threeArea h
  omega

#print axioms triangle

theorem denominator {p a b u t x : ℤ} (prime : Prime p) (cop : IsCoprime t u)
    (h : x^2 = heron (u*a) (u*b) t) (dx : p ∣ x) : ¬ p ∣ u := by
  intro du
  have ua := dvd_mul_of_dvd_left du a
  have ub := dvd_mul_of_dvd_left du b
  have v : p ∣ ((u*a)^2+(u*b)^2-t^2)^2 := by
    unfold heron at h
    rw [show ((u*a)^2+(u*b)^2-t^2)^2 = (2*(u*a)*(u*b))^2-x^2 by linarith only [h]]
    exact dvd_sub (dvd_pow (dvd_mul_of_dvd_right ub _) (by omega : (2:ℕ)≠0))
      (dvd_pow dx (by omega : (2:ℕ)≠0))
  have k := prime.dvd_of_dvd_pow v
  have f : p ∣ t^2 := by
    have z := dvd_add (dvd_pow ua (by omega : (2:ℕ)≠0)) (dvd_pow ub (by omega : (2:ℕ)≠0))
    simpa only [sub_sub_cancel] using dvd_sub z k
  have dt := prime.dvd_of_dvd_pow f
  obtain ⟨i,j,e⟩ := cop
  exact prime.not_isUnit (isUnit_of_dvd_one
    (e ▸ dvd_add (dvd_mul_of_dvd_right dt i) (dvd_mul_of_dvd_right du j)))

theorem splitTriangle (a b c d s u t : ℤ) (p : a*b+c*d ≠ 0)
    (h : 16*s^2+(a^2+b^2-c^2-d^2)^2=(2*(a*b+c*d))^2)
    (v : t^2*(a*b+c*d)=u^2*((a*c+b*d)*(a*d+b*c))) :
    ∃ x : ℤ, 4*u^2*s*(a*b)=(a*b+c*d)*x ∧ x^2=heron (u*a) (u*b) t := by
  let m := a*b+c*d
  let k := (u*a)^2+(u*b)^2-t^2
  let l := u^2*(a*b)
  let z := a^2+b^2-c^2-d^2
  have w : m*k = l*z := by unfold m k l z;linear_combination -v
  have e : (4*u^2*s*(a*b))^2 = m^2*heron (u*a) (u*b) t := by
    unfold heron
    change (4*u^2*s*(a*b))^2 = m^2*((2*(u*a)*(u*b))^2-k^2)
    change 16*s^2+z^2=(2*m)^2 at h
    unfold l at w
    linear_combination (u^2*(a*b))^2*h + (m*k+u^2*(a*b)*z)*w
  obtain ⟨x,hx⟩ : m ∣ 4*u^2*s*(a*b) := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_,e⟩
  rw [hx,mul_pow] at e
  exact ⟨x,hx,mul_left_cancel₀ (pow_ne_zero 2 (show m≠0 from p)) e⟩

theorem diagonal (a b c d s u t : ℤ) (p : a*b+c*d ≠ 0) (cp : IsCoprime t u)
    (h : 16*s^2+(a^2+b^2-c^2-d^2)^2=(2*(a*b+c*d))^2)
    (v : t^2*(a*b+c*d)=u^2*((a*c+b*d)*(a*d+b*c))) : 6 ∣ s := by
  obtain ⟨x,hx,tx⟩ := splitTriangle a b c d s u t p h v
  obtain ⟨y,hy,ty⟩ := splitTriangle c d a b s u t (by rw [add_comm];exact p)
    (by linear_combination h) (by linear_combination v)
  have sum : 4*u^2*s = x+y := by
    apply mul_left_cancel₀ p
    linear_combination hx+hy
  have k := triangle tx
  have j := triangle ty
  have dx : 2 ∣ x := by omega
  have dy : 3 ∣ x := by omega
  have u2 := denominator Int.prime_two cp tx dx
  have u3 := denominator Int.prime_three cp tx dy
  have g : 6 ∣ u^2*s := by
    rw [mul_assoc] at sum
    omega
  have r : 2 ∣ s := (Int.prime_two.dvd_mul.mp (show 2 ∣ u^2*s by omega)).resolve_left
    (fun e => u2 (Int.prime_two.dvd_of_dvd_pow e))
  have t' : 3 ∣ s := (Int.prime_three.dvd_mul.mp (show 3 ∣ u^2*s by omega)).resolve_left
    (fun e => u3 (Int.prime_three.dvd_of_dvd_pow e))
  omega

/-- Brahmagupta's area and the rational circumradius identity, with no
    primitivity or parity hypothesis on any side. -/
theorem lau (a b c d s : ℤ) (r : ℚ) (p : a*b+c*d ≠ 0)
    (area : 16*s^2=(-a+b+c+d)*(a-b+c+d)*(a+b-c+d)*(a+b+c-d))
    (rad : (4*(s:ℚ)*r)^2 = (((a*b+c*d)*((a*c+b*d)*(a*d+b*c)) : ℤ) : ℚ)) :
    6 ∣ s := by
  let m := a*b+c*d
  let y := (a*c+b*d)*(a*d+b*c)
  let q := 4*(s:ℚ)*r/(m:ℚ)
  have n : (m:ℚ)≠0 := by exact_mod_cast p
  have k : q^2*(m:ℚ) = (y:ℚ) := by
    change (4*(s:ℚ)*r)^2=((m*y:ℤ):ℚ) at rad
    rw [Int.cast_mul] at rad
    unfold q
    rw [div_pow,rad]
    field_simp
  apply diagonal a b c d s q.den q.num p q.isCoprime_num_den
  · linear_combination area
  · have z : (q.den:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
    have h : ((q.num:ℚ)/(q.den:ℚ))^2*(m:ℚ) = (y:ℚ) := by rw [q.num_div_den];exact k
    rw [div_pow,div_mul_eq_mul_div] at h
    have h' := (div_eq_iff (pow_ne_zero _ z)).mp h
    rw [mul_comm (y:ℚ)] at h'
    change q.num^2*m = (q.den:ℤ)^2*y
    exact_mod_cast h'

#print axioms denominator
#print axioms diagonal
#print axioms lau

end HeronSplit
end
