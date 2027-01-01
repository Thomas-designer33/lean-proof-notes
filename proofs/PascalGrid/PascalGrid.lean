/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Diagonal cellular automata, A320030 and A320100.
  At time n, index physical position (2i-n,2j-n) by (i,j).
  Pascal rows separate the two axes. All sums below are finite.
-/
module
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace PascalGrid
open Finset

def axis (n : ℕ) (i : ℤ) := if i < 0 then 0 else n.choose i.toNat

theorem axis_step (n : ℕ) (i : ℤ) :
    axis (n+1) i = axis n (i-1) + axis n i := by
  by_cases h : i < 0
  · simp [axis,h,show i-1 < 0 by omega]
  by_cases h₀ : i = 0
  · subst i; simp [axis]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i.toNat ≠ 0 by omega)
  simp only [axis,ite_eq_right h,ite_eq_right (show ¬i-1 < 0 by omega),
    show (i-1).toNat = k by omega,hk,Nat.choose_succ_succ]

theorem outside (n : ℕ) (i : ℤ) (h : i < 0 ∨ (n:ℤ) < i) : axis n i = 0 := by
  unfold axis
  split
  · rfl
  · exact Nat.choose_eq_zero_of_lt (by omega)

def cell (p n : ℕ) (i j : ℤ) := (axis n i * axis n j) % p

theorem seed (p : ℕ) (hp : 1 < p) (i j : ℤ) :
    cell p 0 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  have h (x : ℤ) : axis 0 x = if x = 0 then 1 else 0 := by
    split
    · next he => subst x; simp [axis]
    · exact outside _ _ (by omega)
  rw [cell,h,h]
  by_cases e : i = 0
  · simp [e,apply_ite (fun k : ℕ => k % p),Nat.mod_eq_of_lt hp]
  · simp [e]

theorem rule (p n : ℕ) (i j : ℤ) :
    cell p (n+1) i j =
    (cell p n (i-1) (j-1) + cell p n (i-1) j +
      cell p n i (j-1) + cell p n i j) % p := by
  unfold cell
  rw [axis_step,axis_step,add_mul,mul_add,mul_add,← add_assoc]
  exact ((((Nat.mod_modEq _ p).add (Nat.mod_modEq _ p)).add (Nat.mod_modEq _ p)).add
    (Nat.mod_modEq _ p)).symm

def row (n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range (n+1), f (n.choose i)
def total (n : ℕ) (f : ℕ → ℤ) :=
  row n (fun u => row n (fun v => f (u*v)))
def mass (p n : ℕ) : ℤ := ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (cell p n i j : ℤ)
def active (p n : ℕ) : ℤ := ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
  if cell p n i j = 0 then 0 else 1
def nz (p k : ℕ) : ℤ := if p ∣ k then 0 else 1

@[simp] theorem axis_nat (n i : ℕ) : axis n i = n.choose i := by
  rw [axis,ite_eq_right (by omega),Int.toNat_natCast]

theorem mass_total (p n : ℕ) : mass p n = total n (fun k => (k % p : ℕ)) := by
  simp [mass,total,row,cell]

theorem active_total (p n : ℕ) : active p n = total n (nz p) := by
  simp [active,total,row,cell,nz,Nat.dvd_iff_mod_eq_zero]

theorem blocks (a p : ℕ) (g : ℕ → ℤ) :
    ∑ i ∈ range (a*p), g i =
    ∑ i ∈ range a, ∑ j ∈ range p, g (i*p+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem pad (n m : ℕ) (hm : n < m) (f : ℕ → ℤ) (h0 : f 0 = 0) :
    row n f = ∑ i ∈ range m, f (n.choose i) := by
  apply sum_subset (range_mono (show n+1 ≤ m by omega))
  intro i _ hi
  rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hi; omega),h0]

def Periodic (p : ℕ) (f : ℕ → ℤ) : Prop :=
  f 0 = 0 ∧ ∀ a b, a ≡ b [MOD p] → f a = f b

/-- Strip the least significant digit of the row. -/
theorem digit (p : ℕ) [Fact p.Prime] (n : ℕ) (f : ℕ → ℤ) (hf : Periodic p f) :
    row n f = row (n/p) (fun u => row (n%p) (fun v => f (u*v))) := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have he : n < (n/p+1)*p := (Nat.lt_mul_div_succ n hp).trans_eq (Nat.mul_comm _ _)
  rw [pad n _ he f hf.1,blocks]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [pad _ p (Nat.mod_lt n hp) (fun v => f ((n/p).choose i*v)) (by rw [mul_zero,hf.1])]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  apply hf.2
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := n) (k := i*p+j) (p := p)
  rw [Nat.add_comm (i*p),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h,
      Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt h,zero_add,Nat.add_comm j (i*p),
      Nat.mul_comm ((n%p).choose j)] at hl
  exact hl


theorem row_scale (p : ℕ) [Fact p.Prime] (n : ℕ)
    (f : ℕ → ℤ) (hf : Periodic p f) : row (p*n) f = row n f := by
  have hp := (Fact.out : Nat.Prime p).pos
  rw [digit p _ f hf,Nat.mul_div_cancel_left _ hp,Nat.mul_mod_right]
  simp [row]

/-- This scaling law applies to every statistic of a cell which vanishes
on zero and depends only on the residue. -/
theorem total_scale (p : ℕ) [Fact p.Prime] (n : ℕ) (f : ℕ → ℤ)
    (hf : Periodic p f) : total (p*n) f = total n f := by
  have h (u : ℕ) : row (p*n) (fun v => f (u*v)) = row n (fun v => f (u*v)) :=
    row_scale p n _ ⟨by simp only [mul_zero,hf.1],fun _ _ e => hf.2 _ _ (e.mul_left u)⟩
  unfold total
  simp_rw [h]
  apply row_scale p
  constructor
  · simp [row,hf.1]
  intro a b hab
  apply sum_congr rfl
  intro i _
  exact hf.2 _ _ (hab.mul_right _)

theorem nz_per (p : ℕ) : Periodic p (nz p) := by
  refine ⟨by simp [nz],?_⟩
  intro a b h
  simp only [nz,Nat.dvd_iff_mod_eq_zero,show a%p = b%p from h]

theorem single_seed (p k : ℕ) [Fact p.Prime] : mass p (p^k) = 4 ∧ active p (p^k) = 4 := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  induction k with
  | zero =>
    rw [pow_zero,mass_total,active_total]
    simp [total,row,sum_range_succ,nz,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt hp]
    rw [Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp)]
    norm_num
  | succ k ih =>
    rw [pow_succ',mass_total,active_total,total_scale p _ (fun k => ((k%p:ℕ):ℤ)) ⟨rfl,fun a b e => congrArg (fun x : ℕ => (x:ℤ)) (show a%p = b%p from e)⟩,
      total_scale p _ _ (nz_per p),← mass_total,← active_total]
    exact ih

theorem row_mult (p : ℕ) [Fact p.Prime] (f : ℕ → ℤ)
    (hf : Periodic p f) (hm : ∀ a b, f (a*b) = f a * f b) (n : ℕ) :
    row n f = row (n%p) f * row (n/p) f := by
  rw [digit p n f hf,mul_comm]
  simp only [row,hm,sum_mul_sum]

theorem total_sq (f : ℕ → ℤ) (hm : ∀ a b, f (a*b) = f a * f b) (n : ℕ) :
    total n f = (row n f)^2 := by
  simp only [total,row,hm,pow_two,sum_mul_sum]

theorem nz_mul (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    nz p (a*b) = nz p a * nz p b := by
  have hp : Nat.Prime p := Fact.out
  simp only [nz,hp.dvd_mul]
  by_cases h : p ∣ a
  · simp [h]
  · simp [h]

theorem nz_digit (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d < p) :
    row d (nz p) = d+1 := by
  have hp : Nat.Prime p := Fact.out
  have h (i : ℕ) (hi : i ∈ range (d+1)) : nz p (d.choose i) = 1 := by
    apply ite_eq_right
    intro he
    have hle : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
    apply hd.not_ge
    apply hp.dvd_factorial.mp
    rw [← Nat.choose_mul_factorial_mul_factorial hle]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he _) _
  rw [row,sum_congr rfl h,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]

/-- The active count is the square of Fine's product for a Pascal row. -/
theorem support_formula (p : ℕ) [Fact p.Prime] (n : ℕ) :
    active p n = (((p.digits n).map (fun d : ℕ => (d:ℤ)+1)).prod)^2 := by
  have hp : Nat.Prime p := Fact.out
  rw [active_total,total_sq _ (nz_mul p)]
  apply congrArg (fun x : ℤ => x^2)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      simp [row,nz,hp.not_dvd_one]
    have hn : 0 < n := Nat.pos_of_ne_zero h
    rw [Nat.digits_def' hp.one_lt hn,List.map_cons,List.prod_cons,
      row_mult p _ (nz_per p) (nz_mul p),nz_digit _ _ (Nat.mod_lt _ hp.pos),
      ih _ (Nat.div_lt_self hn hp.one_lt)]

/-- The balanced lift of a residue modulo three. -/
def sign (a : ℕ) : ℤ := 3*nz 3 a - 2*((a%3:ℕ):ℤ)

theorem sign_per : Periodic 3 sign := by
  refine ⟨by norm_num [sign,nz],?_⟩
  intro a b h
  rw [sign,sign,(nz_per 3).2 _ _ h,show a%3=b%3 from h]

theorem balanced (a : ℕ) : |sign a| ≤ 1 ∧ sign a ≡ (a:ℤ) [ZMOD 3] := by
  simp only [abs_le,Int.ModEq,sign,nz,Nat.dvd_iff_mod_eq_zero]
  split <;> omega

theorem sign_mul (a b : ℕ) : sign (a*b) = sign a * sign b := by
  have h := (balanced a).2.mul (balanced b).2
  have ht := balanced (a*b)
  rw [Nat.cast_mul] at ht
  have e := ht.2.trans h.symm
  have hs : |sign a * sign b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (balanced a).1 (balanced b).1 (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  rw [Int.ModEq] at e
  rw [abs_le] at hs
  rw [abs_le] at ht
  omega

theorem recover (n : ℕ) : 2*mass 3 n + (row n sign)^2 = 3*active 3 n := by
  rw [mass_total,active_total,← total_sq _ sign_mul]
  unfold total row
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sign]
  ring

/-- For a single ternary digit the boundary coefficients are one.
An interior coefficient, if present, has balanced value minus one. -/
theorem sign_digit (d : ℕ) (hd : d < 3) :
    row d sign = if d = 1 then 2 else 1 := by
  have h1 : sign 1 = 1 := by norm_num [sign,nz]
  by_cases h : d = 0
  · subst d; simp [row,h1]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  have hm (i : ℕ) (hi : i ∈ range m) : sign ((m+1).choose (i+1)) = -1 := by
    rw [mem_range] at hi
    have he : i+1 = 1 := by omega
    rw [he,Nat.choose_one_right,show m+1 = 2 by omega]
    norm_num [sign,nz]
  rw [row,sum_range_succ,Nat.choose_self,h1,sum_range_succ',Nat.choose_zero_right,h1,
    sum_congr rfl hm,sum_const,card_range,nsmul_eq_mul]
  split <;> omega

def ones (n : ℕ) := (Nat.digits 3 n).count 1
def twos (n : ℕ) := (Nat.digits 3 n).count 2

theorem sign_formula (n : ℕ) : row n sign = 2^ones n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n; norm_num [row,sign,nz,ones]
    have hn := Nat.pos_of_ne_zero h
    rw [row_mult 3 _ sign_per sign_mul, sign_digit _ (Nat.mod_lt _ (by norm_num)),
      ih _ (Nat.div_lt_self hn (by norm_num))]
    unfold ones
    rw [Nat.digits_def' (by norm_num) hn,List.count_cons]
    simp only [beq_iff_eq]
    by_cases he : n%3 = 1
    · rw [ite_eq_left he,ite_eq_left he,pow_succ,mul_comm]
    · rw [ite_eq_right he,ite_eq_right he,add_zero,one_mul]

theorem nz_formula (n : ℕ) : row n (nz 3) = 2^ones n * 3^twos n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n; norm_num [row,nz,ones,twos]
    have hn := Nat.pos_of_ne_zero h
    rw [row_mult 3 _ (nz_per 3) (nz_mul 3),nz_digit 3 _ (Nat.mod_lt _ (by norm_num)),
      ih _ (Nat.div_lt_self hn (by norm_num))]
    unfold ones twos
    rw [Nat.digits_def' (by norm_num) hn,List.count_cons,List.count_cons]
    simp only [beq_iff_eq,pow_add]
    have hd : ((n%3:ℕ):ℤ)+1 =
        (if n%3 = 1 then (2:ℤ) else 1) * (if n%3 = 2 then 3 else 1) := by
      split_ifs <;> omega
    rw [hd]
    simp only [apply_ite (fun k : ℕ => (2:ℤ)^k),apply_ite (fun k : ℕ => (3:ℤ)^k),
      pow_zero,pow_one]
    ring

theorem A320030 (n : ℕ) :
    2*mass 3 n = 4^ones n * (3*9^twos n - 1) ∧
    active 3 n = 4^ones n * 9^twos n := by
  have ha : active 3 n = 4^ones n * 9^twos n := by
    rw [active_total,total_sq _ (nz_mul 3),nz_formula,mul_pow,← pow_mul,← pow_mul,
      mul_comm (ones n),mul_comm (twos n),pow_mul,pow_mul]
    norm_num
  have h := recover n
  rw [sign_formula,← pow_mul,mul_comm (ones n),pow_mul,ha] at h
  norm_num at h
  exact ⟨by linarith,ha⟩


theorem sum_cong {p : ℕ} {α : Type*} {s : Finset α} {f g : α → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD p]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD p] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

/-- A finite seed with value w z at site z, evolved by superposition. -/
abbrev Site := ℤ × ℤ

def pattern (p : ℕ) (s : Finset Site) (w : Site → ℕ) (n : ℕ) (i j : ℤ) :=
  (∑ z ∈ s, w z * (axis n (i-z.1) * axis n (j-z.2))) % p

def atSite (s : Finset Site) (w : Site → ℕ) (i j : ℤ) :=
  if (i,j) ∈ s then w (i,j) else 0

theorem pattern_rule (p : ℕ) (s : Finset Site) (w : Site → ℕ)
    (n : ℕ) (i j : ℤ) :
    pattern p s w (n+1) i j =
    (pattern p s w n (i-1) (j-1) + pattern p s w n (i-1) j +
     pattern p s w n i (j-1) + pattern p s w n i j) % p := by
  unfold pattern
  refine Nat.ModEq.trans ?_ ((((Nat.mod_modEq _ p).add (Nat.mod_modEq _ p)).add
    (Nat.mod_modEq _ p)).add (Nat.mod_modEq _ p)).symm
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_cong
  intro z _
  rw [axis_step,axis_step,sub_right_comm i z.1,sub_right_comm j z.2]
  unfold Nat.ModEq
  exact congrArg (fun a : ℕ => a % p) (by ring)

def point (i : ℤ) : ℕ := if i=0 then 1 else 0

theorem pick (s : Finset Site) (w : Site → ℕ) (i j : ℤ) :
    ∑ z ∈ s, w z * (point (i-z.1) * point (j-z.2)) = atSite s w i j := by
  unfold atSite
  rw [← sum_ite_eq' s (i,j) w]
  apply sum_congr rfl
  intro z _
  simp only [Prod.ext_iff,point,sub_eq_zero]
  by_cases h : i = z.1
  · by_cases hj : j = z.2
    · rw [h,hj];simp
    · simp [h,hj,Ne.symm hj]
  · simp [h,Ne.symm h]

theorem pattern_base (p : ℕ) (s : Finset Site) (w : Site → ℕ) (i j : ℤ) :
    pattern p s w 0 i j = atSite s w i j % p := by
  have h (x : ℤ) : axis 0 x = point x := by
    unfold point
    split
    · next he => subst x; simp [axis]
    · exact outside _ _ (by omega)
  simp only [pattern,h,pick]

theorem corners (p k : ℕ) [Fact p.Prime] (i : ℤ) :
    axis (p^k) i ≡ point i + point (i-↑(p^k:ℕ)) [MOD p] := by
  have hp : Nat.Prime p := Fact.out
  have h : 0 < p^k := pow_pos hp.pos _
  by_cases h₀ : i = 0
  · subst i
    simp [axis,point,hp.ne_zero]
    rfl
  by_cases he : i = ↑(p^k:ℕ)
  · subst i
    rw [axis_nat,Nat.choose_self]
    simp [point,hp.ne_zero]
    rfl
  rw [point,point,ite_eq_right h₀,ite_eq_right (by omega),zero_add,Nat.modEq_zero_iff_dvd]
  unfold axis
  split
  · exact dvd_zero p
  · exact hp.dvd_choose_pow (by omega) (by omega)

/-- At every prime-power time there are four translates, added modulo p
wherever they overlap. This holds with no restriction on the seed size. -/
theorem four_copies (p k : ℕ) [Fact p.Prime] (s : Finset Site)
    (w : Site → ℕ) (i j : ℤ) :
    let t := ((p^k:ℕ):ℤ)
    pattern p s w (p^k) i j =
      (atSite s w i j + atSite s w i (j-t) +
       atSite s w (i-t) j + atSite s w (i-t) (j-t)) % p := by
  dsimp only
  unfold pattern
  simp only [← pick,← sum_add_distrib]
  apply sum_cong
  intro z _
  refine (Nat.ModEq.mul_left (w z) ((corners p k (i-z.1)).mul (corners p k (j-z.2)))).trans ?_
  rw [sub_right_comm i z.1, sub_right_comm j z.2]
  unfold Nat.ModEq
  exact congrArg (fun a : ℕ => a % p) (by ring)

/-- A320030 includes the initial state as entry one. -/
theorem repdigits (k : ℕ) : Nat.digits 3 (3^k-1) = List.replicate k 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : 0 < 3^k := by positivity
    rw [pow_succ,Nat.digits_def' (by norm_num) (by omega),List.replicate_succ,
        show (3^k*3-1)%3=2 by omega,show (3^k*3-1)/3=3^k-1 by omega,ih]

theorem A096053 (k : ℕ) : 2 * mass 3 (3^k-1) = 3*9^k-1 := by
  rw [(A320030 _).1]
  simp [ones,twos,repdigits,List.count_replicate]

/-- A pair of unit seeds two spatial units apart along the first axis. -/
def pair (p n : ℕ) (i j : ℤ) :=
  (cell p n i j + cell p n (i-1) j) % p

theorem pair_formula (p n : ℕ) (i j : ℤ) :
    pair p n i j = (axis (n+1) i * axis n j) % p := by
  rw [pair,cell,cell,axis_step,add_mul,add_comm (axis n (i-1)*axis n j)]
  exact (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)

def pairCount (p n : ℕ) : ℤ :=
  ∑ i ∈ range (n+2), ∑ j ∈ range (n+1),
    if pair p n i j = 0 then 0 else 1

theorem pair_count (p : ℕ) [Fact p.Prime] (n : ℕ) :
    pairCount p n = row (n+1) (nz p) * row n (nz p) := by
  unfold pairCount row
  rw [sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [pair_formula,axis_nat,axis_nat,← nz_mul p]
  simp only [nz,Nat.dvd_iff_mod_eq_zero]

theorem power_row (p : ℕ) [Fact p.Prime] (k : ℕ) : row (p^k) (nz p) = 2 := by
  induction k with
  | zero =>
    rw [pow_zero,nz_digit p 1 (Fact.out : Nat.Prime p).one_lt]
    norm_num
  | succ k ih =>
    rw [pow_succ',row_scale p _ _ (nz_per p),ih]

/-- The strong reading that every initial pattern has the same active
count at every prime-power time fails, even for a pair of seeds. -/
theorem overlap (k : ℕ) :
    pairCount 3 1 = 6 ∧ pairCount 3 (3^(k+1)) = 8 := by
  constructor
  · rw [pair_count,nz_digit 3 _ (by norm_num),nz_digit 3 _ (by norm_num)]
    norm_num
  · rw [pair_count,power_row,row_mult 3 _ (nz_per 3) (nz_mul 3),
      pow_succ,show (3^k*3+1)%3=1 by omega,show (3^k*3+1)/3=3^k by omega,
      nz_digit 3 1 (by norm_num),power_row]
    norm_num

#print axioms seed
#print axioms outside
#print axioms rule
#print axioms total_scale
#print axioms single_seed
#print axioms support_formula
#print axioms A320030
#print axioms A096053
#print axioms pattern_base
#print axioms pattern_rule
#print axioms four_copies
#print axioms pair_formula
#print axioms overlap

theorem pair_as_pattern (p n : ℕ) (i j : ℤ) :
    pair p n i j = pattern p {(0,0),(1,0)} (fun _ => 1) n i j := by
  rw [pair_formula,axis_step,add_mul,add_comm (axis n (i-1)*axis n j)]
  simp [pattern]

theorem pair_outside (p n : ℕ) (i j : ℤ)
    (h : (i < 0 ∨ ↑(n+1:ℕ) < i) ∨ j < 0 ∨ (n:ℤ) < j) :
    pair p n i j = 0 := by
  rw [pair_formula]
  rcases h with hi|hj
  · rw [outside _ _ hi,zero_mul,Nat.zero_mod]
  · rw [outside _ _ hj,mul_zero,Nat.zero_mod]

#print axioms pair_as_pattern
#print axioms pair_outside

end PascalGrid
end
