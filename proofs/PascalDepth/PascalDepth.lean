/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A272934. A least-prime argument strengthens the depth congruence:
  every admissible depth above two is six modulo twelve.
-/
module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PascalDepth

def Admits (m : ℕ) := m^2+m ∣ 2^(m+1)-2

theorem descent {n : ℕ} (big : 1<n) (odd : ¬2 ∣ n) (r : ℕ)
    (h : n ∣ 2^(r*n)-1) : n.minFac ∣ 2^r-1 := by
  have p := Nat.minFac_prime (show n≠1 by omega)
  have q := Nat.minFac_dvd n
  have c : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr odd
  have f := Nat.ModEq.pow_card_sub_one_eq_one p (c.of_dvd_right q)
  have a : n.minFac ∣ 2^(r*(n.minFac-1))-1 := by
    rw [mul_comm r,pow_mul]
    have v := (f.pow r).symm
    rw [one_pow] at v
    exact v.dvd'
  have b : Nat.Coprime n (n.minFac-1) := by
    apply Nat.coprime_of_dvd
    intro d hd dn dm
    have lo := Nat.minFac_le_of_dvd hd.two_le dn
    have low := p.two_le
    have up := Nat.le_of_dvd (by omega) dm
    omega
  have z := Nat.dvd_gcd (q.trans h) a
  rwa [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_left,b.gcd_eq_one,mul_one] at z

theorem necessary {m : ℕ} (h : Admits m) : m ∣ 2*(2^m-1) := by
  have b : 1 ≤ 2^m := Nat.one_le_two_pow
  unfold Admits at h
  rw [show m^2+m=m*(m+1) by ring,pow_succ,
    show 2^m*2-2=2*(2^m-1) by omega] at h
  exact (dvd_mul_right m _).trans h

theorem original {m : ℕ} (hm : 1<m) (h : Admits m) : m%4=2 := by
  have d := necessary h
  have e : 2 ∣ m := by
    by_contra no
    have c := (Nat.prime_two.coprime_iff_not_dvd.mpr no).symm
    have u := descent hm no 1 (by rw [one_mul];exact c.dvd_of_dvd_mul_left d)
    exact (Nat.minFac_prime (show m≠1 by omega)).not_dvd_one u
  have a : ¬4 ∣ m := by
    intro t
    have k := t.trans d
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    rw [pow_succ] at k
    have z : 1 ≤ 2^j := Nat.one_le_two_pow
    omega
  omega

theorem stronger {m : ℕ} (hm : 2<m) (h : Admits m) : m%12=6 := by
  have z := original (by omega) h
  obtain ⟨n,eq⟩ : 2 ∣ m := by omega
  have big : 1<n := by omega
  have odd : ¬2 ∣ n := by omega
  have d := necessary h
  rw [eq] at d
  have p := descent big odd 2 (Nat.dvd_of_mul_dvd_mul_left (by omega : 0<2) d)
  have k : n.minFac = 3 := by
    have v := (Nat.dvd_prime Nat.prime_three).mp p
    have w := (Nat.minFac_prime (show n≠1 by omega)).two_le
    omega
  have v := Nat.minFac_dvd n
  rw [k] at v
  omega

#print axioms descent
#print axioms original
#print axioms stronger

end PascalDepth
end
