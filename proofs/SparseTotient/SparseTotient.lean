/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A230032. Even the weaker condition σ(φ(n)) ≤ C n has natural density zero.
-/
module
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace SparseTotient
open ArithmeticFunction ArithmeticFunction.vonMangoldt Finset Filter
open scoped ArithmeticFunction.sigma Topology

noncomputable section

/-- The reciprocal prime sum on a single progression. -/
def weight (q n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod q) = 1 then 1 / (n : ℝ) else 0

private theorem weight_nonneg (q n : ℕ) : 0 ≤ weight q n := by
  unfold weight
  split <;> positivity

private theorem scaled_bound (q n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc 1 2) :
    ‖(x-1) * (residueClass (1 : ZMod q) n / (n : ℝ)^x)‖ ≤
    weight q n + (if n.Prime then 0 else residueClass (1 : ZMod q) n) / (n : ℝ) := by
  have hx' := sub_pos.mpr hx.1
  have hr := residueClass_nonneg (1 : ZMod q) n
  rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [weight]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases hp : n.Prime
  · rw [ite_eq_left hp, zero_div, add_zero]
    by_cases ha : (n : ZMod q) = 1
    · have h : (x-1) * Real.log n ≤ (n : ℝ)^(x-1) := by
        rw [← Real.log_rpow hn']
        exact (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
      simp only [residueClass, Set.indicator, Set.mem_ofPred_eq, ha, ↓reduceIte,
        vonMangoldt_apply_prime hp, weight, and_self, hp]
      rw [div_le_div_iff₀ (by positivity) hn', one_mul]
      refine (mul_le_mul_of_nonneg_right h hn'.le).trans_eq ?_
      rw [← Real.rpow_add_one hn'.ne', sub_add_cancel]
    · simp [residueClass, Set.indicator, ha, weight]
  · rw [ite_eq_right hp, weight, ite_eq_right (fun h => hp h.1), zero_add]
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    refine (div_le_div_of_nonneg_right (mul_le_of_le_one_left hr
      (show x-1 ≤ 1 by linarith [hx.2])) (by positivity)).trans ?_
    apply div_le_div_of_nonneg_left hr hn'
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 hx.1.le

/-- Removing the logarithmic weight from the pole estimate in Mathlib. -/
theorem diverges (q : ℕ) [NeZero q] : ¬Summable (weight q) := by
  intro hs
  have hdom := hs.add (summable_residueClass_non_primes_div (1 : ZMod q))
  have he : ∀ᶠ x : ℝ in 𝓝[>] 1, x ∈ Set.Ioc 1 2 := Ioc_mem_nhdsGT one_lt_two
  let f (x : ℝ) (n : ℕ) := (x-1) * (residueClass (1 : ZMod q) n / (n : ℝ)^x)
  have hz : Tendsto (fun x => ∑' n : ℕ, f x n) (𝓝[>] 1) (𝓝 0) := by
    have hl (n : ℕ) : Tendsto (f · n) (𝓝[>] 1) (𝓝 ((fun _ : ℕ => (0 : ℝ)) n)) := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [f]
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      have hc : ContinuousAt (f · n) 1 := by unfold f; fun_prop (disch := positivity)
      simpa [f] using hc.continuousWithinAt (s := Set.Ioi 1) |>.tendsto
    simpa using tendsto_tsum_of_dominated_convergence hdom hl
      (he.mono fun _ hx n => scaled_bound q n hx)
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound (isUnit_one : IsUnit (1 : ZMod q))
  have ht : Tendsto (fun x : ℝ => (q.totient : ℝ)⁻¹ - (x-1)*C) (𝓝[>] 1)
      (𝓝 (q.totient : ℝ)⁻¹) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := (q.totient : ℝ)⁻¹)).sub
      ((h.sub_const 1).mul_const C)
  have hbad : (q.totient : ℝ)⁻¹ ≤ 0 := by
    refine le_of_tendsto_of_tendsto ht hz (he.mono fun x hx => ?_)
    dsimp only [f]
    rw [tsum_mul_left]
    have h := mul_le_mul_of_nonneg_left (hC hx) (sub_pos.mpr hx.1).le
    rwa [mul_sub, mul_div_cancel₀ _ (sub_pos.mpr hx.1).ne'] at h
  exact (not_lt.mpr hbad) (inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero))

#print axioms diverges

/-- A finite block can have arbitrarily large reciprocal sum. -/
theorem packet (q : ℕ) [NeZero q] (c : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ (p : ZMod q) = 1) ∧
      c < ∑ p ∈ s, 1 / (p : ℝ) := by
  by_contra! h
  apply diverges q
  apply summable_of_sum_le (fun n => weight_nonneg q n) (c := c)
  intro s
  let t := s.filter fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = 1
  have ht : ∀ p ∈ t, Nat.Prime p ∧ (p : ZMod q) = 1 :=
    fun _ h => (mem_filter.mp h).2
  simpa only [t, sum_filter, weight] using h t ht

private theorem product_bound (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    ((∏ p ∈ s, p).totient : ℝ) * (1 + ∑ p ∈ s, 1 / (p : ℝ)) ≤ ↑(∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    have h₁ : p.Prime := hp p (mem_insert_self ..)
    have h₂ (v) (hv : v ∈ s) := hp v (mem_insert_of_mem hv)
    have hc : p.Coprime (∏ v ∈ s, v) := Nat.coprime_prod_right_iff.mpr
      fun v hv => (Nat.coprime_primes h₁ (h₂ v hv)).mpr (by rintro rfl; contradiction)
    rw [prod_insert h, sum_insert h, Nat.totient_mul hc, Nat.totient_prime h₁]
    rw [Nat.cast_mul, Nat.cast_sub h₁.one_le, Nat.cast_one, Nat.cast_mul]
    have h₃ : 1 ≤ (p : ℝ) := by exact_mod_cast h₁.one_le
    have h₄ : ((p : ℝ)-1) * (1 / p) ≤ 1 := by
      rw [← mul_div_assoc, mul_one]
      exact (div_le_one (by linarith)).mpr (by linarith)
    have h₅ := Nat.totient_le (∏ v ∈ s, v)
    have h₆ := mul_le_mul_of_nonneg_left (ih h₂) (sub_nonneg.mpr h₃)
    have h₇ := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) (∏ v ∈ s, v).totient)
    linarith only [h₆, h₇, Nat.cast_le (α := ℝ) |>.mpr h₅]

theorem sieve_modulus (q k : ℕ) [NeZero q] :
    ∃ B : ℕ, 0 < B ∧ k * B.totient ≤ B ∧ ∀ n : ℕ, ¬q ∣ n.totient → B.Coprime n := by
  obtain ⟨s, hp, hsum⟩ := packet q k
  let B := ∏ p ∈ s, p
  have hb : 0 < B := Finset.prod_pos fun p h => (hp p h).1.pos
  refine ⟨B, hb, ?_, ?_⟩
  · have h := product_bound s fun p h => (hp p h).1
    have h' : (B.totient : ℝ) * k ≤ B := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
      linarith only [hsum]
    rw [mul_comm]
    exact_mod_cast h'
  · intro n hn
    refine Nat.coprime_prod_left_iff.mpr fun p h => (hp p h).1.coprime_iff_not_dvd.mpr ?_
    intro hd
    apply hn
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_prime (hp p h).1, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (hp p h).1.one_le,
      (hp p h).2, Nat.cast_one, sub_self]

/-- Count survivors by quotient and residue. Only the last block can be incomplete. -/
private theorem block_count {B : ℕ} (hb : 0 < B) (N : ℕ) (s : Finset ℕ)
    (h : ∀ n ∈ s, n ≤ N ∧ B.Coprime n) :
    #s ≤ (N / B + 1) * B.totient := by
  rw [Nat.totient_eq_card_coprime, ← Finset.card_range (N/B+1), ← card_product]
  apply card_le_card_of_injOn (fun n => (n/B, n%B))
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := h n hn
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn₁)),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hb), ?_⟩⟩
    unfold Nat.Coprime at *
    rwa [Nat.gcd_comm, ← Nat.gcd_rec]
  · intro n _ m _ hnm
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hnm
    calc
      n = B*(n/B)+n%B := (Nat.div_add_mod n B).symm
      _ = m := by rw [h₁, h₂, Nat.div_add_mod]

/-- Obtain a large divisor-sum ratio uniformly on the positive multiples of q. -/
theorem divisor_modulus (u : ℕ) :
    ∃ q : ℕ, 0 < q ∧ ∀ m : ℕ, 0 < m → q ∣ m → u * m ≤ σ 1 m := by
  obtain ⟨s, hp, hu⟩ := packet 1 u
  refine ⟨∏ p ∈ s, p, prod_pos fun p h => (hp p h).1.pos, ?_⟩
  intro m hm hd
  have hsub : s ⊆ m.divisors := fun p h =>
    Nat.mem_divisors.mpr ⟨(dvd_prod_of_mem (fun x => x) h).trans hd, hm.ne'⟩
  rw [sigma_eq_sum_div]
  simp only [pow_one]
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => m/d) hsub
    (fun _ _ _ => Nat.zero_le _)
  refine le_trans ?_ h₁
  have h₂ : (u : ℝ) * m ≤ (↑(∑ p ∈ s, m/p) : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg m)).trans_eq ?_
    rw [sum_mul, Nat.cast_sum]
    apply sum_congr rfl
    intro p h
    have hn : 0 < (p : ℝ) := by exact_mod_cast (hp p h).1.pos
    rw [Nat.cast_div (Nat.mem_divisors.mp (hsub h)).1 hn.ne', div_mul_eq_mul_div, one_mul]
  exact_mod_cast h₂

private theorem prime_power_bound (p e : ℕ) (hp : Nat.Prime p) :
    (p^e)^3 ≤ (p^e).totient * σ 1 (p^e)^2 := by
  cases e with
  | zero => simp
  | succ e =>
    have h : p^e * (p+1) ≤ σ 1 (p^(e+1)) := by
      rw [sigma_one_apply_prime_pow hp, sum_range_succ, mul_add, mul_one, pow_succ, add_comm]
      exact Nat.add_le_add_right (single_le_sum (f := fun j => p^j)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self e))) _
    have hp' : p^3 ≤ (p-1)*(p+1)^2 := by
      have h₁ : 2 ≤ p := hp.two_le
      have h₂ : p^3 + (p+1)^2 ≤ p*(p+1)^2 := by nlinarith
      rw [Nat.sub_mul, one_mul]
      exact Nat.le_sub_of_add_le h₂
    rw [Nat.totient_prime_pow_succ hp]
    calc
      _ = (p^e)^3 * p^3 := by rw [pow_succ p e, mul_pow]
      _ ≤ (p^e)^3 * ((p-1)*(p+1)^2) := Nat.mul_le_mul_left _ hp'
      _ = p^e * (p-1) * (p^e * (p+1))^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)

/-- A multiplicative bridge from small totients to large divisor sums. -/
theorem bridge (n : ℕ) : n^3 ≤ n.totient * σ 1 n ^ 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp => exact prime_power_bound p n hp
  | coprime a b _ _ hc ha hb =>
    rw [Nat.totient_mul hc, isMultiplicative_sigma.map_mul_of_coprime hc.gcd_eq_one,
      mul_pow, mul_pow]
    exact (Nat.mul_le_mul ha hb).trans_eq (by ring)

/-- Exchange the order of summation over multiples and divisors. -/
theorem sigma_total (N : ℕ) : ∑ n ∈ Ioc 0 N, σ 1 n ≤ N*N := by
  have h := sum_Ioc_mul_zeta_eq_sum (ArithmeticFunction.pow 1) N
  rw [← zeta_mul_pow_eq_sigma, mul_comm zeta]
  refine le_trans (le_of_eq h) ?_
  calc
    _ ≤ ∑ _n ∈ Ioc 0 N, N := by
      apply sum_le_sum
      intro n _
      simpa [ArithmeticFunction.pow_apply] using Nat.mul_div_le N n
    _ = _ := by simp

#print axioms sieve_modulus
#print axioms divisor_modulus
#print axioms bridge
#print axioms sigma_total

private theorem transfer {n k C : ℕ} (hn : 0 < n) (hc : 0 < C)
    (h₁ : C*k^4*n.totient ≤ σ 1 n.totient) (h₂ : σ 1 n.totient ≤ C*n) :
    k^2*n ≤ σ 1 n := by
  have h₃ : k^4 * n.totient ≤ n := by
    rw [mul_assoc] at h₁
    exact Nat.le_of_mul_le_mul_left (h₁.trans h₂) hc
  apply (Nat.pow_le_pow_iff_left (n := 2) (by norm_num)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.totient_pos.mpr hn)
  calc
    n.totient * (k^2*n)^2 = k^4*n.totient*n^2 := by ring
    _ ≤ n * n^2 := Nat.mul_le_mul_right _ h₃
    _ = n^3 := by ring
    _ ≤ _ := bridge n

private theorem big_sigma {k N : ℕ} (hN : 0 < N) :
    k * #{n ∈ Ioc 0 N | k*N ≤ σ 1 n} ≤ N := by
  let s := (Ioc 0 N).filter fun n => k*N ≤ σ 1 n
  apply Nat.le_of_mul_le_mul_right _ hN
  calc
    k * #s * N = ∑ _n ∈ s, k*N := by rw [sum_const, smul_eq_mul]; ring
    _ ≤ ∑ n ∈ s, σ 1 n := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ n ∈ Ioc 0 N, σ 1 n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => Nat.zero_le _
    _ ≤ _ := sigma_total N

/-- A finite bound valid for every N, with the contribution from one
incomplete residue block left explicit. -/
theorem finite_bound (k C q B N : ℕ) (hk : 0 < k) (hc : 0 < C) (hb : 0 < B)
    (hs : k * B.totient ≤ B) (hcop : ∀ n : ℕ, ¬q ∣ n.totient → B.Coprime n)
    (hm : ∀ m : ℕ, 0 < m → q ∣ m → C*k^4*m ≤ σ 1 m) :
    k * #{n ∈ Ioc 0 N | σ 1 n.totient ≤ C*n} ≤ 3*N + B := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  let miss := (Ioc 0 N).filter fun n => ¬q ∣ n.totient
  let big := (Ioc 0 N).filter fun n => k*N ≤ σ 1 n
  have h₁ : k * #miss ≤ N + B := by
    have h₀ := block_count hb N miss fun n hn => by
      obtain ⟨ha, hd⟩ := mem_filter.mp hn
      exact ⟨(mem_Ioc.mp ha).2, hcop n hd⟩
    calc
      k * #miss ≤ k * ((N / B + 1) * B.totient) := Nat.mul_le_mul_left _ h₀
      _ = k * B.totient * (N/B + 1) := by ring
      _ ≤ B * (N/B + 1) := Nat.mul_le_mul_right _ hs
      _ ≤ N + B := by rw [mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le N B) _
  have h₂ : k * #(Ioc 0 (N/k)) ≤ N := by
    rw [Nat.card_Ioc, Nat.sub_zero]
    exact Nat.mul_div_le N k
  have h₃ : k * #big ≤ N := big_sigma hN
  have ht : {n ∈ Ioc 0 N | σ 1 n.totient ≤ C*n} ⊆ miss ∪ Ioc 0 (N/k) ∪ big := by
    intro n h
    obtain ⟨hn, he⟩ := mem_filter.mp h
    have hn₀ := (mem_Ioc.mp hn).1
    by_cases hd : q ∣ n.totient
    · by_cases hs : n ≤ N/k
      · exact mem_union_left _ (mem_union_right _ (mem_Ioc.mpr ⟨hn₀, hs⟩))
      have hNn : N < n*k := lt_of_not_ge fun h => hs ((Nat.le_div_iff_mul_le hk).mpr h)
      refine mem_union_right _ (mem_filter.mpr ⟨hn, ?_⟩)
      have hσ := transfer hn₀ hc (hm _ (Nat.totient_pos.mpr hn₀) hd) he
      exact (Nat.mul_le_mul_left k hNn.le).trans ((by ring : k*(n*k) = k^2*n).le.trans hσ)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn, hd⟩))
  have hsize := (card_le_card ht).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  refine (Nat.mul_le_mul_left k hsize).trans ?_
  rw [mul_add, mul_add]
  omega

/-- A fixed positive threshold admits bounds with any prescribed slope. -/
theorem counting_bound (C k : ℕ) (hc : 0 < C) (hk : 0 < k) :
    ∃ B : ℕ, ∀ N : ℕ, k * #{n ∈ Ioc 0 N | σ 1 n.totient ≤ C*n} ≤ 3*N + B := by
  obtain ⟨q, hq, hm⟩ := divisor_modulus (C*k^4)
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨B, hb, hs, hcop⟩ := sieve_modulus q k
  exact ⟨B, fun N => finite_bound k C q B N hk hc hb hs hcop hm⟩

def proportion (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
  (#{n ∈ Ioc 0 N | P n} : ℝ) / N

/-- For every fixed positive integer C, σ(φ(n)) ≤ C n has density zero. -/
theorem threshold_zero (C : ℕ) (hc : 0 < C) :
    Tendsto (proportion fun n => σ 1 n.totient ≤ C*n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun x hx => Eventually.of_forall fun N => hx.trans_le (by unfold proportion; positivity)
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
  have hk' : 0 < (k : ℝ) := lt_trans (by positivity) hk
  obtain ⟨B, hB⟩ := counting_bound C k hc (by exact_mod_cast hk')
  filter_upwards [eventually_ge_atTop B, eventually_gt_atTop (0 : ℕ)] with N hN hn
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  let a := #{n ∈ Ioc 0 N | σ 1 n.totient ≤ C*n}
  have h : k*a ≤ 4*N := by have := hB N; unfold a; omega
  have h' : (k : ℝ) * a ≤ 4 * N := by exact_mod_cast h
  change (a : ℝ) / N < ε
  rw [div_lt_iff₀ hn', ← mul_lt_mul_iff_right₀ hk', ← mul_assoc]
  exact h'.trans_lt (mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hk) hn')

def term (n : ℕ) : Prop := (σ 1 n).totient + σ 1 n.totient < n

instance (n : ℕ) : Decidable (term n) := by unfold term; infer_instance

theorem density_zero : Tendsto (proportion term) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => by unfold proportion; positivity) (fun N => ?_) (threshold_zero 1 (by norm_num))
  unfold proportion
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro n hn
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hn
  unfold term at h₂
  exact mem_filter.mpr ⟨h₁, by dsimp only; rw [one_mul]; omega⟩

theorem refutation :
    ¬Tendsto (proportion term) atTop (𝓝 (1/100000 : ℝ)) := by
  intro h
  have := tendsto_nhds_unique density_zero h
  norm_num at this

#print axioms finite_bound
#print axioms counting_bound
#print axioms threshold_zero
#print axioms density_zero
#print axioms refutation

end
end SparseTotient
end
