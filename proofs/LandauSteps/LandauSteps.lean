/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The two Landau iterations of Antti Karttunen (OEIS A225633 and A225643).
  Use the largest primes to count compulsory steps and total multiplicity
  of prime factors to bound every strictly increasing divisibility chain.
-/
module
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Nat.Prime.Int

@[expose] public section

namespace LandauSteps

open Finset Filter Asymptotics
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Omega Topology

def combine (m : ℕ) : List ℕ → ℕ
  | [] => m
  | a :: xs => Nat.lcm a (combine m xs)

def Parts (n : ℕ) (xs : List ℕ) : Prop :=
  xs.sum = n ∧ ∀ x ∈ xs, 0 < x

def attainable (n m : ℕ) : Set ℕ := {b | ∃ xs, Parts n xs ∧ combine m xs = b}

noncomputable def advance (n m : ℕ) := sSup (attainable n m)

variable {m n k x p : ℕ} {xs : List ℕ}

private theorem combine_dvd (hm : m ∣ k) (hs : ∀ x ∈ xs, x ∣ k) :
    combine m xs ∣ k := by
  induction xs with
  | nil => exact hm
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at hs
    exact Nat.lcm_dvd hs.1 (ih hs.2)

private theorem dvd_combine (m : ℕ) (xs : List ℕ) : m ∣ combine m xs := by
  induction xs with
  | nil => exact dvd_refl m
  | cons a xs ih => exact ih.trans (Nat.dvd_lcm_right _ _)

private theorem by_ones (m r : ℕ) : combine m (List.replicate r 1) = m := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, combine, ih]

private theorem wait_mem (n m : ℕ) : m ∈ attainable n m :=
  ⟨List.replicate n 1, by simp [Parts], by_ones m n⟩

private theorem use_part (m : ℕ) (hx : 1 ≤ x) (hle : x ≤ n) :
    Nat.lcm x m ∈ attainable n m := by
  refine ⟨x :: List.replicate (n-x) 1, ?_, by simp [combine, by_ones]⟩
  simp [Parts, show 0 < x from hx, Nat.add_sub_of_le hle]

private theorem le_top (hx : 1 ≤ x) (hne : x ≤ n) : x ∣ n.lcmUpto :=
  Finset.dvd_lcm (s := Icc 1 n) (f := id) (mem_Icc.mpr ⟨hx, hne⟩)

private theorem inside {b : ℕ} (hm : m ∣ n.lcmUpto) (hb : b ∈ attainable n m) :
    b ∣ n.lcmUpto := by
  obtain ⟨xs, ⟨hx,hs⟩, rfl⟩ := hb
  exact combine_dvd hm fun a ha => le_top (hs a ha) ((List.le_sum_of_mem ha).trans_eq hx)

private theorem bounded (hm : m ∣ n.lcmUpto) : BddAbove (attainable n m) :=
  ⟨n.lcmUpto, fun _ hb => Nat.le_of_dvd (Nat.lcmUpto_pos _) (inside hm hb)⟩

theorem optimal (hm : m ∣ n.lcmUpto) : IsGreatest (attainable n m) (advance n m) :=
  ⟨Nat.sSup_mem ⟨_,wait_mem n m⟩ (bounded hm), fun _ h => le_csSup (bounded hm) h⟩

private theorem progress (hm : m ∣ n.lcmUpto) : m ∣ advance n m := by
  obtain ⟨xs,_,h⟩ := (optimal hm).1
  exact h ▸ dvd_combine m xs

theorem stationary (hm : m ∣ n.lcmUpto) : advance n m = m ↔ m = n.lcmUpto := by
  constructor
  · intro h
    apply Nat.dvd_antisymm hm
    refine Finset.lcm_dvd fun x hx => ?_
    obtain ⟨hx,hxn⟩ := mem_Icc.mp hx
    have he : Nat.lcm x m = m := le_antisymm
      (((optimal hm).2 (use_part m hx hxn)).trans_eq h)
      (Nat.le_of_dvd (Nat.lcm_pos hx (Nat.pos_of_dvd_of_pos hm (Nat.lcmUpto_pos n)))
        (Nat.dvd_lcm_right _ _))
    exact he ▸ (Nat.dvd_lcm_left x m)
  · rintro rfl
    exact Nat.dvd_antisymm (inside hm (optimal hm).1) (progress hm)

private theorem more {a b : ℕ} (hab : a ∣ b) (hb : 0 < b) (h : b ≠ a) :
    Ω a < Ω b := by
  obtain ⟨r,rfl⟩ := hab
  have ha : 0 < a := Nat.pos_of_mul_pos_right hb
  have hr : 0 < r := Nat.pos_of_mul_pos_left hb
  rw [cardFactors_mul ha.ne' hr.ne']
  have : r ≠ 1 := fun he => h (by rw [he,mul_one])
  have := cardFactors_pos_iff_one_lt.mpr (show 1 < r by omega)
  omega

private theorem finish (hm : m ∣ n.lcmUpto) (hk : Ω n.lcmUpto ≤ Ω m + k) :
    (advance n)^[k] m = n.lcmUpto := by
  induction k generalizing m with
  | zero =>
    by_contra h
    have := more hm (Nat.lcmUpto_pos _) (Ne.symm h)
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases he : m = n.lcmUpto
    · rw [(stationary hm).mpr he]
      exact Function.iterate_fixed ((stationary hm).mpr he) k |>.trans he
    have hs := inside hm (optimal hm).1
    have := more (progress hm) (Nat.pos_of_dvd_of_pos hs (Nat.lcmUpto_pos _))
      (mt (stationary hm).mp he)
    exact ih hs (by omega)

theorem terminates (hm : m ∣ n.lcmUpto) :
    ∃ k : ℕ, (advance n)^[k] m = n.lcmUpto :=
  ⟨Ω n.lcmUpto, finish hm (by omega)⟩

noncomputable def time (n m : ℕ) : ℕ := by
  classical
  exact if h : m ∣ n.lcmUpto then Nat.find (terminates h) else 0

theorem hits (hm : m ∣ n.lcmUpto) : (advance n)^[time n m] m = n.lcmUpto := by
  classical
  unfold time
  rw [dite_eq_left hm]
  exact Nat.find_spec (terminates hm)

theorem first (hm : m ∣ n.lcmUpto) (hk : (advance n)^[k] m = n.lcmUpto) :
    time n m ≤ k := by
  classical
  unfold time
  rw [dite_eq_left hm]
  exact Nat.find_min' (terminates hm) hk

theorem budget (hm : m ∣ n.lcmUpto) : time n m ≤ Ω n.lcmUpto - Ω m :=
  first hm (finish hm (by omega))

#print axioms optimal
#print axioms stationary
#print axioms hits
#print axioms first
#print axioms budget

/-! ## Each upper-half prime needs a part of its own. -/

private theorem origin (hp : p.Prime) (h : p ∣ combine m xs) :
    p ∣ m ∨ ∃ a ∈ xs, p ∣ a := by
  induction xs with
  | nil => exact Or.inl h
  | cons a xs ih =>
    rcases hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul a (combine m xs))) with ha|hs
    · exact Or.inr ⟨a,by simp,ha⟩
    rcases ih hs with hm|⟨b,hb,hb'⟩
    · exact Or.inl hm
    · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,hb'⟩

private theorem big_part (h : Parts n xs) (hp : p.Prime) (hbig : n/2 < p)
    (hd : p ∣ combine m xs) (hm : ¬p ∣ m) : p ∈ xs := by
  obtain ⟨a,ha,u⟩ := (origin hp hd).resolve_left hm
  have hap := h.2 a ha
  have han : a ≤ n := (List.le_sum_of_mem ha).trans_eq h.1
  obtain ⟨r,rfl⟩ := u
  have : r = 1 := by
    by_contra hr
    have : 2 ≤ r := by
      have := Nat.pos_of_mul_pos_left hap
      omega
    have := Nat.mul_le_mul_left p this
    omega
  simpa [this] using ha

private theorem unique_big {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs)
    (h : xs.sum < a + b) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.sum_cons] at h
    rcases List.mem_cons.mp ha with rfl|ha'
    · rcases List.mem_cons.mp hb with rfl|hb'
      · rfl
      have := List.le_sum_of_mem hb'
      omega
    rcases List.mem_cons.mp hb with rfl|hb'
    · have := List.le_sum_of_mem ha'
      omega
    exact ih ha' hb' (by omega)

/-- Count all primes up to the halfway point, plus the larger ones already present. -/
def covered (n m : ℕ) := n.primesLE.filter (fun p => p ≤ n/2 ∨ p ∣ m)

theorem one_more (h : Parts n xs) (m : ℕ) :
    #(covered n (combine m xs)) ≤ #(covered n m) + 1 := by
  have big {p : ℕ} (hp : p ∈ covered n (combine m xs)) (hm : p ∉ covered n m) :
      p ∈ xs ∧ n / 2 < p := by
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    have he : ¬(p ≤ n / 2 ∨ p ∣ m) := fun he => hm (mem_filter.mpr ⟨hp,he⟩)
    rw [not_or] at he
    exact ⟨big_part h (Nat.prime_of_mem_primesLE hp) (lt_of_not_ge he.1)
      (hp'.resolve_left he.1) he.2, lt_of_not_ge he.1⟩
  by_cases hs : covered n (combine m xs) ⊆ covered n m
  · exact (card_le_card hs).trans (by omega)
  obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp hs
  obtain ⟨hpx,hpb⟩ := big hp hp'
  refine (card_le_card (t := insert p (covered n m)) ?_).trans (card_insert_le ..)
  intro q hq
  by_cases hqm : q ∈ covered n m
  · exact mem_insert_of_mem hqm
  obtain ⟨hqx,hqb⟩ := big hq hqm
  exact mem_insert.mpr (Or.inl (unique_big hqx hpx (by rw [h.1]; omega)))

theorem necessary (hm : m ∣ n.lcmUpto) :
    n.primeCounting ≤ #(covered n m) + time n m := by
  have aux (k : ℕ) : (advance n)^[k] m ∣ n.lcmUpto ∧
      #(covered n ((advance n)^[k] m)) ≤ #(covered n m) + k := by
    induction k with
    | zero => exact ⟨hm,le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := (optimal ih.1).1
      refine ⟨inside ih.1 h, ?_⟩
      obtain ⟨xs, hx, he⟩ := h
      rw [← he]
      exact (one_more hx _).trans (Nat.succ_le_succ ih.2)
  have hc : covered n n.lcmUpto = n.primesLE := by
    refine filter_true_of_mem fun p hp => Or.inr ?_
    exact le_top (Nat.prime_of_mem_primesLE hp).one_le (Nat.le_of_mem_primesLE hp)
  have ht := (aux (time n m)).2
  rwa [hits hm, hc, Nat.primesLE_card_eq_primeCounting] at ht

#print axioms one_more
#print axioms necessary

/-- The start for A225643 is the singleton partition, or the empty one at zero. -/
def singletonStart (n : ℕ) := max n 1

private theorem initial_dvd (h : m = 1 ∨ m = singletonStart n) :
    m ∣ n.lcmUpto := by
  rcases h with rfl|rfl
  · exact one_dvd _
  by_cases hn : 1 ≤ n
  · rw [singletonStart, max_eq_left hn]
    exact le_top hn le_rfl
  · rw [singletonStart, max_eq_right (by omega)]
    exact one_dvd _

theorem lower_aux (h : m = 1 ∨ m = singletonStart n) :
    #(covered n m) ≤ (n/2).primeCounting + 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine (card_le_card (t := insert m (n/2).primesLE) ?_).trans (card_insert_le ..)
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hpn, hpr⟩ := Nat.mem_primesLE.mp hp
  by_cases hb : p ≤ n/2
  · exact mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨hb,hpr⟩)
  obtain ⟨q,hq⟩ := hp'.resolve_left hb
  have hn := hpr.two_le
  have he : m ≤ n := by unfold singletonStart at h; omega
  have : q = 1 := by
    by_contra hh
    have hq0 : 0 < q := Nat.pos_of_mul_pos_left (show 0 < p*q by
      rw [← hq]; unfold singletonStart at h; omega)
    have := Nat.mul_le_mul_left p (show 2 ≤ q by omega)
    omega
  rw [this,mul_one] at hq
  exact mem_insert.mpr (.inl hq.symm)

theorem bounds (h : m = 1 ∨ m = singletonStart n) :
    n.primeCounting ≤ (n/2).primeCounting + 1 + time n m ∧
    time n m ≤ Ω n.lcmUpto - Ω m :=
  ⟨(necessary (initial_dvd h)).trans (Nat.add_le_add_right (lower_aux h) _),
    budget (initial_dvd h)⟩

#print axioms bounds

/-! ## Only the higher prime powers cost anything beyond the prime count. -/

private theorem power_count (n t : ℕ) :
    ∑ p ∈ n.primesLE, Nat.log p t ≤ t := by
  by_cases ht : t = 0
  · simp [ht]
  let s := n.primesLE.sigma (fun p => range (Nat.log p t))
  have hc : #s = ∑ p ∈ n.primesLE, Nat.log p t := by simp [s]
  rw [← hc]
  suffices #s ≤ #(Icc 1 t) by simpa using this
  refine card_le_card_of_injOn (fun v => v.1 ^ (v.2 + 1)) ?_ ?_
  · rintro ⟨p,k⟩ h
    obtain ⟨hp,hk⟩ := mem_sigma.mp h
    have hpp := (Nat.prime_of_mem_primesLE hp).pos
    exact mem_Icc.mpr ⟨Nat.one_le_pow _ _ hpp, Nat.pow_le_of_le_log ht (mem_range.mp hk)⟩
  · rintro ⟨p,k⟩ hp ⟨q,l⟩ hq he
    have hp' : p.Prime := Nat.prime_of_mem_primesLE (mem_sigma.mp hp).1
    have hq' : q.Prime := Nat.prime_of_mem_primesLE (mem_sigma.mp hq).1
    obtain ⟨rfl,rfl⟩ := hp'.pow_inj (m := k) (n := l) hq' he
    rfl

private theorem halve (hp : p.Prime) (n : ℕ) :
    Nat.log p n ≤ 1 + 2 * Nat.log p n.sqrt := by
  by_cases hn : n = 0
  · simp [hn]
  have h : Nat.log p n / 2 ≤ Nat.log p n.sqrt := by
    apply Nat.le_log_of_pow_le hp.one_lt
    rw [Nat.le_sqrt, ← pow_add]
    exact Nat.pow_le_of_le_log hn (by omega)
  omega

theorem multiplicity (n : ℕ) : Ω n.lcmUpto ≤ n.primeCounting + 2 * n.sqrt := by
  rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Nat.primeFactors_lcmUpto]
  calc
    _ ≤ ∑ p ∈ n.primesLE, (1 + 2 * Nat.log p n.sqrt) := by
      refine sum_le_sum fun p hp => ?_
      rw [Nat.factorization_lcmUpto n (Nat.prime_of_mem_primesLE hp)]
      exact halve (Nat.prime_of_mem_primesLE hp) _
    _ = n.primeCounting + 2 * ∑ p ∈ n.primesLE, Nat.log p n.sqrt := by
      simp [sum_add_distrib, mul_sum, Nat.primesLE_card_eq_primeCounting]
    _ ≤ _ := by gcongr; exact power_count n n.sqrt

#print axioms multiplicity

/-! ## Greediness saves at least half the steps for the smaller primes. -/

def missing (n m : ℕ) := (n/2).primesLE.filter fun p => ¬p ∣ m

private theorem card_primes (r : ℕ) : #r.primeFactors ≤ Ω r := by
  rw [cardFactors_apply, ← Nat.toFinset_factors]
  exact List.toFinset_card_le _

private theorem missing_mul (m n : ℕ) {r : ℕ} (hr : 0 < r) :
    #(missing n m) ≤ #(missing n (m*r)) + Ω r := by
  refine (card_le_card (t := missing n (m*r) ∪ r.primeFactors) ?_).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_primes r) _))
  intro p h
  obtain ⟨hp,hp'⟩ := mem_filter.mp h
  have hpr := Nat.prime_of_mem_primesLE hp
  by_cases he : p ∣ m*r
  · exact mem_union_right _ (hpr.mem_primeFactors ((hpr.dvd_mul.mp he).resolve_left hp') hr.ne')
  · exact mem_union_left _ (mem_filter.mpr ⟨hp, he⟩)

private theorem two_parts {q : ℕ} (hp : 0 < p) (hq : 0 < q) (h : p+q ≤ n) (m : ℕ) :
    Nat.lcm q (Nat.lcm p m) ∈ attainable n m := by
  refine ⟨q :: p :: List.replicate (n-(p+q)) 1, ?_, by simp [combine, by_ones]⟩
  simp only [Parts,List.sum_cons,List.sum_replicate_nat,mul_one,List.forall_mem_cons]
  exact ⟨by omega,hq,hp,by simp⟩

/-- If a single new small prime is the entire gain, no other small prime
can still be missing. Adding it to the same partition would improve the maximum. -/
private theorem last_small (hm : m ∣ n.lcmUpto) (hp : p ∈ missing n m)
    (he : advance n m = m*p) : #(missing n (advance n m)) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hpn,hpp⟩ := Nat.mem_primesLE.mp hp
  obtain ⟨hqn,hqp⟩ := Nat.mem_primesLE.mp hq
  have hb := two_parts hpp.pos hqp.pos (by omega : p+q ≤ n) m
  rw [(hpp.coprime_iff_not_dvd.mpr hp').lcm_eq_mul, mul_comm p m, ← he] at hb
  have hb' := (optimal hm).2 hb
  have hpos := Nat.pos_of_dvd_of_pos (inside hm hb) (Nat.lcmUpto_pos n)
  have hu := le_antisymm hb' (Nat.le_of_dvd hpos (Nat.dvd_lcm_right q _))
  exact hq' (hu ▸ (Nat.dvd_lcm_left q (advance n m)))

private theorem double_step (hm : m ∣ n.lcmUpto) (h : m ≠ n.lcmUpto) :
    (#(missing n m) - 1) + 2 + 2 * Ω m ≤
      (#(missing n (advance n m)) - 1) + 2 * Ω (advance n m) := by
  have h₀ : 0 < m := Nat.pos_of_dvd_of_pos hm (Nat.lcmUpto_pos n)
  have h₁ := Nat.pos_of_dvd_of_pos (inside hm (optimal hm).1) (Nat.lcmUpto_pos n)
  have ha := more (progress hm) h₁ (mt (stationary hm).mp h)
  obtain ⟨r, hr⟩ := progress hm
  have hr₀ : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ h₁ : 0 < m*r)
  have hk := missing_mul m n hr₀
  rw [← hr] at hk
  have hu : Ω (advance n m) = Ω m + Ω r := by
    rw [hr,cardFactors_mul h₀.ne' hr₀.ne']
  by_cases he : Ω r = 1
  · by_cases hsub : missing n m ⊆ missing n (advance n m)
    · have := card_le_card hsub
      omega
    obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp hsub
    have hv := hp
    obtain ⟨hu',hp₀⟩ := mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primesLE hu'
    have hd : p ∣ m*r := by
      by_contra hd
      rw [hr] at hp'
      exact hp' (mem_filter.mpr ⟨hu',hd⟩)
    have hh : p = r := (Nat.prime_dvd_prime_iff_eq hpp (cardFactors_eq_one_iff_prime.mp he)).mp
      ((hpp.dvd_mul.mp hd).resolve_left hp₀)
    have := last_small hm hv (by rw [hh]; exact hr)
    omega
  omega

private theorem amortized (hm : m ∣ n.lcmUpto)
    (hk : (advance n)^[k] m = n.lcmUpto) :
    2 * time n m + (#(missing n m) - 1) + 2 * Ω m ≤ 2 * Ω n.lcmUpto := by
  induction k generalizing m with
  | zero =>
    change m = n.lcmUpto at hk
    have ht := first (k := 0) hm hk
    have hz : #(missing n m) = 0 := by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      obtain ⟨hpn,hpp⟩ := Nat.mem_primesLE.mp hp
      exact hd (hk.symm ▸ le_top hpp.one_le (by omega : p ≤ n))
    rw [hk] at ht hz ⊢
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hi := ih (inside hm (optimal hm).1) hk
    by_cases h : m = n.lcmUpto
    · rwa [(stationary hm).mpr h] at hi
    have ht : time n m ≤ time n (advance n m) + 1 := by
      apply first hm
      rw [Function.iterate_succ_apply]
      exact hits (inside hm (optimal hm).1)
    have := double_step hm h
    omega

theorem greedy_bound (hm : m ∣ n.lcmUpto) :
    2 * time n m + (n/2).primeCounting + Ω m ≤ 2 * Ω n.lcmUpto + 1 := by
  have ht : (n/2).primeCounting ≤ #(missing n m) + Ω m := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    refine (card_le_card (t := missing n m ∪ m.primeFactors) ?_).trans
      ((card_union_le ..).trans (Nat.add_le_add_left (card_primes _) _))
    intro p hp
    by_cases hd : p ∣ m
    · exact mem_union_right _ ((Nat.prime_of_mem_primesLE hp).mem_primeFactors hd
        (Nat.pos_of_dvd_of_pos hm (Nat.lcmUpto_pos _)).ne')
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hd⟩)
  have := amortized hm (hits hm)
  omega

theorem sandwich (h : m = 1 ∨ m = singletonStart n) :
    n.primeCounting ≤ (n/2).primeCounting + 1 + time n m ∧
    2 * time n m + (n/2).primeCounting ≤ 2 * n.primeCounting + 4 * n.sqrt + 1 := by
  refine ⟨(bounds h).1, ?_⟩
  have := greedy_bound (initial_dvd h)
  have := multiplicity n
  omega

#print axioms greedy_bound
#print axioms sandwich

/-! ## The normalized times lie asymptotically between one half and three quarters. -/

open Real

private theorem pnt :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x / x) atTop (𝓝 1) := by
  have h := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (by linarith) (log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
  refine h.congr fun x => ?_
  simp only [Pi.div_apply,div_div_eq_mul_div]

private theorem all_limit :
    Tendsto (fun n : ℕ => (n.primeCounting : ℝ) * log n / n) atTop (𝓝 1) := by
  simpa only [Function.comp_def,Nat.floor_natCast] using pnt.comp tendsto_natCast_atTop_atTop

private theorem half_limit :
    Tendsto (fun n : ℕ => ((n/2).primeCounting : ℝ) * log n / n) atTop (𝓝 (1/2)) := by
  have htop : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have h := pnt.comp htop
  have hc := (tendsto_const_nhds (x := log 2)).div_atTop (tendsto_log_atTop.comp htop)
  have hs := (h.mul (hc.const_add 1)).div_const 2
  rw [add_zero, mul_one] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (2:ℕ)] with n hn
  have hu : (2:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hn' : (n:ℝ) ≠ 0 := by linarith
  have hr := (log_pos (by linarith : 1 < (n:ℝ)/2)).ne'
  simp only [Function.comp_def,Nat.floor_div_ofNat,Nat.floor_natCast]
  field_simp
  rw [log_div hn' (by norm_num)]
  ring

private theorem log_small :
    Tendsto (fun n : ℕ => (log n : ℝ) / n) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private theorem root_small :
    Tendsto (fun n : ℕ => (n.sqrt : ℝ) * log n / n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    positivity
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hs : (n.sqrt:ℝ) ≤ √(n:ℝ) := by
      rw [Real.le_sqrt (by positivity) hn'.le,pow_two]
      exact_mod_cast Nat.sqrt_le n
    have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    simp only [Function.comp_def, ← Real.sqrt_eq_rpow]
    calc
      _ ≤ √(n:ℝ) * log n / n := by gcongr
      _ = log n / √(n:ℝ) := by
        field_simp
        rw [Real.sq_sqrt hn'.le]
        ring

/-- A single threshold suffices for both starts. -/
theorem normalized {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m = 1 ∨ m = singletonStart n) →
      1/2 - ε < (time n m : ℝ) * log n / n ∧
      (time n m : ℝ) * log n / n < 3/4 + ε := by
  have lo := ((all_limit.sub half_limit).sub log_small).eventually_const_lt
    (show (1:ℝ)/2 - ε < 1 - 1/2 - 0 by linarith)
  have hi := ((((all_limit.const_mul 2).add (root_small.const_mul 4)).add log_small).sub
    half_limit).eventually_lt_const
    (show (2:ℝ)*1+4*0+0-1/2 < 2*(3/4 + ε) by linarith)
  filter_upwards [lo,hi,eventually_gt_atTop (1:ℕ)] with n hl hu hn
  intro m h
  obtain ⟨ha,hb⟩ := sandwich h
  have hs : 0 ≤ log n / (n:ℝ) :=
    div_nonneg (log_pos (by exact_mod_cast hn)).le (by positivity)
  have ha' : (n.primeCounting:ℝ) ≤ (n/2).primeCounting + 1 + (time n m:ℝ) := by
    exact_mod_cast ha
  have hb' : 2 * (time n m:ℝ) + (n/2).primeCounting ≤
      2 * (n.primeCounting:ℝ) + 4 * n.sqrt + 1 := by exact_mod_cast hb
  simp only [mul_div_assoc] at hl hu ⊢
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_right ha' hs]
  · linarith only [hu, mul_le_mul_of_nonneg_right hb' hs]

def Starts (f : ℕ → ℕ) : Prop := ∀ n, f n = 1 ∨ f n = singletonStart n

theorem escapes {f : ℕ → ℕ} (hf : Starts f) :
    Tendsto (fun n => time n (f n)) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  have hu := (log_small.const_mul (k:ℝ)).eventually_lt_const
    (show (k:ℝ) * 0 < (1:ℝ)/2 - 1/4 by norm_num)
  filter_upwards [normalized (show (0:ℝ) < 1/4 by norm_num),hu,eventually_gt_atTop (1:ℕ)]
    with n hn hk hn'
  by_contra! he
  have hl : 0 ≤ log n / (n:ℝ) :=
    div_nonneg (log_pos (by exact_mod_cast hn')).le (by positivity)
  have hk' : (time n (f n):ℝ) ≤ k := by exact_mod_cast he.le
  have hh := (hn (f n) (hf n)).1
  rw [mul_div_assoc] at hh
  exact not_lt.mpr (mul_le_mul_of_nonneg_right hk' hl) (hk.trans hh)

theorem finite_level {f : ℕ → ℕ} (hf : Starts f) (k : ℕ) :
    {n | time n (f n) ≤ k}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((escapes hf).eventually (eventually_gt_atTop k))
  refine (Set.finite_Iio N).subset fun n hn => ?_
  exact lt_of_not_ge fun h => not_le_of_gt (hN n h) hn

noncomputable def fromOnes (n : ℕ) := time n 1
noncomputable def fromSingle (n : ℕ) := time n (singletonStart n)

theorem karttunen (k : ℕ) :
    {n | fromOnes n = k}.Finite ∧ {n | fromSingle n = k}.Finite := by
  have h₁ : Starts (fun _ => 1) := fun _ => Or.inl rfl
  have h₂ : Starts singletonStart := fun _ => Or.inr rfl
  exact ⟨(finite_level h₁ k).subset fun _ h => le_of_eq h,
    (finite_level h₂ k).subset fun _ h => le_of_eq h⟩

#print axioms normalized
#print axioms escapes
#print axioms finite_level
#print axioms karttunen

end LandauSteps
end
