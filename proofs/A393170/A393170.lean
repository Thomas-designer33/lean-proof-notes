/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A393170, A393173 · A sharp parameter criterion modulo four
  https://oeis.org/A393170 and https://oeis.org/A393173
  The two particular mod-four results are due to S. Shimizu,
  https://doi.org/10.5281/zenodo.23455285. The variable-parameter
  classification below uses a direct sparse-series formula.
  Lean 4.37.1. Only the Lean distribution is needed.

  A series is its integer coefficient function. The product below is the
  ordinary Cauchy product, expanded one summand at a time. There are no
  analytic convergence assumptions and no truncation bound.
-/
import Std

namespace Hanna

abbrev Series := Nat → Int
def tl (a : Series) : Series := fun n => a (n+1)
def cons (z : Int) (a : Series) : Series
  | 0 => z
  | n+1 => a n

def E : Series := cons 1 (fun _ => 0)
def sh (a : Series) : Series := cons 0 a
def X : Series := sh E
def plus (a b : Series) : Series := fun n => a n + b n
def scale (r : Int) (a : Series) : Series := fun n => r * a n
def mul (a b : Series) : Series
  | 0 => a 0 * b 0
  | n+1 => a 0 * b (n+1) + mul (tl a) b n

infixl:65 " ⊞ " => plus
infixl:70 " ⋆ " => mul
infixr:73 " •ₛ " => scale

@[simp] theorem cons_zero (z : Int) (a : Series) : cons z a 0 = z := rfl
@[simp] theorem cons_next (z : Int) (a : Series) (n : Nat) : cons z a (n+1) = a n := rfl
@[simp] theorem E_zero : E 0 = 1 := rfl
@[simp] theorem E_next (n : Nat) : E (n+1) = 0 := rfl
@[simp] theorem sh_zero (a : Series) : sh a 0 = 0 := rfl
@[simp] theorem sh_next (a : Series) (n : Nat) : sh a (n+1) = a n := rfl
@[simp] theorem plus_app (a b : Series) (n : Nat) : (a ⊞ b) n = a n + b n := rfl
@[simp] theorem scale_app (r : Int) (a : Series) (n : Nat) : (r •ₛ a) n = r * a n := rfl
@[simp] theorem mul_zero (a b : Series) : (a ⋆ b) 0 = a 0 * b 0 := rfl
theorem mul_next (a b : Series) (n : Nat) :
    (a ⋆ b) (n+1) = a 0 * b (n+1) + (tl a ⋆ b) n := rfl

theorem mul_next_r (a b : Series) (n : Nat) :
    (a ⋆ b) (n+1) = a (n+1) * b 0 + (a ⋆ tl b) n := by
  induction n generalizing a with
  | zero => simp [mul_next, tl, Int.add_comm]
  | succ n ih =>
    rw [mul_next, ih (tl a), mul_next a (tl b)]
    unfold tl
    omega

theorem comm (a b : Series) : a ⋆ b = b ⋆ a := by
  funext n
  induction n generalizing a with
  | zero => exact Int.mul_comm _ _
  | succ n ih => rw [mul_next, mul_next_r b a, ih, Int.mul_comm]

@[simp] theorem mul_E (a : Series) : a ⋆ E = a := by
  funext n
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [mul_next, E_next, Int.mul_zero, Int.zero_add, ih]; rfl

@[simp] theorem E_mul (a : Series) : E ⋆ a = a := by rw [comm, mul_E]

theorem plus_mul (a b c : Series) : (a ⊞ b) ⋆ c = (a ⋆ c) ⊞ (b ⋆ c) := by
  funext n
  induction n generalizing a b with
  | zero => exact Int.add_mul _ _ _
  | succ n ih =>
    rw [plus_app, mul_next, mul_next a, mul_next b, plus_app, Int.add_mul]
    change _ + ((tl a ⊞ tl b) ⋆ c) n = _
    rw [ih]
    simp only [plus_app]
    omega

theorem mul_plus (a b c : Series) : a ⋆ (b ⊞ c) = (a ⋆ b) ⊞ (a ⋆ c) := by
  rw [comm, plus_mul, comm b a, comm c a]

theorem scale_mul (r : Int) (a b : Series) : (r •ₛ a) ⋆ b = r •ₛ (a ⋆ b) := by
  funext n
  induction n generalizing a with
  | zero => exact Int.mul_assoc _ _ _
  | succ n ih =>
    rw [scale_app, mul_next, mul_next a, scale_app, Int.mul_assoc, Int.mul_add]
    change _ + ((r •ₛ tl a) ⋆ b) n = _
    rw [ih]
    rfl

theorem mul_scale (r : Int) (a b : Series) : a ⋆ (r •ₛ b) = r •ₛ (a ⋆ b) := by
  rw [comm, scale_mul, comm b a]

@[simp] theorem sh_mul (a b : Series) : sh a ⋆ b = sh (a ⋆ b) := by
  funext n
  cases n with
  | zero => simp
  | succ n => rw [mul_next, sh_zero, Int.zero_mul, Int.zero_add]; rfl

@[simp] theorem mul_sh (a b : Series) : a ⋆ sh b = sh (a ⋆ b) := by
  rw [comm, sh_mul, comm b a]

theorem tl_mul (a b : Series) : tl (a ⋆ b) = (a 0 •ₛ tl b) ⊞ (tl a ⋆ b) := by
  funext n; rfl

theorem assoc (a b c : Series) : (a ⋆ b) ⋆ c = a ⋆ (b ⋆ c) := by
  funext n
  induction n generalizing a with
  | zero => exact Int.mul_assoc _ _ _
  | succ n ih =>
    rw [mul_next, mul_zero, tl_mul, plus_mul, scale_mul, plus_app, scale_app, ih,
        mul_next a, mul_next b, Int.mul_assoc, Int.mul_add, Int.add_assoc]

/- Congruence on a prefix. The modulus 0 expresses exact equality. -/

def Agree (m : Int) (n : Nat) (a b : Series) : Prop :=
  ∀ i, i < n → a i % m = b i % m

def Eq4 (a b : Series) : Prop := ∀ i, a i % 4 = b i % 4
infix:50 " ≡₄ " => Eq4

theorem mul_mod {m a b c d : Int} (ha : a%m = b%m) (hc : c%m = d%m) :
    a*c % m = b*d % m := by
  rw [Int.mul_emod a, Int.mul_emod b, ha, hc]

theorem add_mod {m a b c d : Int} (ha : a%m = b%m) (hc : c%m = d%m) :
    (a+c) % m = (b+d) % m := by
  rw [Int.add_emod a, Int.add_emod b, ha, hc]

theorem agree_mul {m : Int} {a b c d : Series} {n : Nat}
    (ha : Agree m (n+1) a b) (hc : Agree m (n+1) c d) :
    (a ⋆ c) n % m = (b ⋆ d) n % m := by
  induction n generalizing a b with
  | zero => exact mul_mod (ha 0 (by omega)) (hc 0 (by omega))
  | succ n ih =>
    rw [mul_next, mul_next b]
    exact add_mod (mul_mod (ha 0 (by omega)) (hc _ (by omega)))
      (ih (a := tl a) (b := tl b) (fun i hi => ha (i+1) (by omega))
        (fun i hi => hc i (by omega)))

theorem Eq4.mul_right {a b : Series} (h : a ≡₄ b) (c : Series) :
    (a ⋆ c) ≡₄ (b ⋆ c) :=
  fun _ => agree_mul (fun i _ => h i) (fun _ _ => rfl)

/- Only the n-th terms survive when two inverse equations agree below n. -/

def Reciprocal (m : Int) (a b : Series) : Prop :=
  b 0 = 1 ∧ ∀ i, (a ⋆ b) i % m = E i % m

theorem cancel_mod {m a b c d : Int}
    (h : (a+c)%m = (b+d)%m) (e : c%m = d%m) : a%m = b%m := by
  calc
    a%m = ((a+c)-c)%m := by rw [Int.add_sub_cancel]
    _ = ((b+d)-d)%m := by rw [Int.sub_emod, Int.sub_emod (b+d), h, e]
    _ = b%m := by rw [Int.add_sub_cancel]

theorem endpoints {a b : Series} (ha : a 0 = 1) (hb : b 0 = 1) (n : Nat) :
    (a ⋆ b) (n+1) = a (n+1) + b (n+1) + sh (tl a ⋆ tl b) n := by
  cases n with
  | zero => rw [mul_next, ha, mul_zero, hb, sh_zero]; simp [tl, Int.add_comm]
  | succ n =>
    rw [mul_next, ha, Int.one_mul, mul_next_r, hb, Int.mul_one, sh_next]
    unfold tl
    omega

theorem leading {m : Int} {a b c d : Series} (ha : a 0 = 1) (hc : c 0 = 1)
    (hb : Reciprocal m a b) (hd : Reciprocal m c d) {n : Nat}
    (ac : Agree m n a c) (bd : Agree m n b d) :
    (a n + b n)%m = (c n + d n)%m := by
  cases n with
  | zero => rw [ha, hc, hb.1, hd.1]
  | succ n =>
    have h := (hb.2 (n+1)).trans (hd.2 (n+1)).symm
    rw [endpoints ha hb.1, endpoints hc hd.1] at h
    apply cancel_mod h
    cases n with
    | zero => rfl
    | succ k =>
      rw [sh_next, sh_next]
      exact agree_mul (fun i hi => ac (i+1) (by omega)) (fun i hi => bd (i+1) (by omega))

theorem agree_inv {m : Int} {a b c d : Series} (ha : a 0 = 1) (hc : c 0 = 1)
    (hb : Reciprocal m a b) (hd : Reciprocal m c d) {n : Nat}
    (ac : Agree m n a c) : Agree m n b d := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have ac' : Agree m n a c := fun i hi => ac i (by omega)
    have bd := ih ac'
    intro i hi
    by_cases h : i = n
    · subst i
      have s := leading ha hc hb hd ac' bd
      rw [Int.add_comm (a n), Int.add_comm (c n)] at s
      exact cancel_mod s (ac _ (by omega))
    · exact bd i (by omega)

/- A triangular prescription only uses coefficients strictly below its output. -/

def Triangular (F : Series → Series) : Prop :=
  ∀ n a b, Agree 0 n a b → F a n = F b n

def build (F : Series → Series) (n : Nat) : Int :=
  F (fun i => if _h : i < n then build F i else 0) n
termination_by n

theorem build_eq {F : Series → Series} (hF : Triangular F) :
    build F = F (build F) := by
  funext n
  rw [build]
  apply hF
  intro i hi
  simp only [dite_eq_left hi]

theorem build_unique {F : Series → Series} (hF : Triangular F) {a : Series}
    (h : a = F a) : a = build F := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    calc
      a n = F a n := congrFun h n
      _ = F (build F) n := hF n _ _ (fun i hi => by rw [ih i hi])
      _ = build F n := congrFun (build_eq hF).symm n

def invStep (a b : Series) : Series := cons 1 ((-1) •ₛ (tl a ⋆ b))
def inverse (a : Series) : Series := build (invStep a)

theorem inv_tri (a : Series) : Triangular (invStep a) := by
  intro n b d h
  cases n with
  | zero => rfl
  | succ n =>
    have e := agree_mul (a := tl a) (b := tl a) (fun _ _ => rfl) h
    simp only [Int.emod_zero] at e
    simp only [invStep, cons_next, scale_app, e]

theorem inverse_ok {a : Series} (ha : a 0 = 1) :
    (inverse a) 0 = 1 ∧ a ⋆ inverse a = E := by
  have f : inverse a = invStep a (inverse a) := build_eq (inv_tri a)
  have h : inverse a 0 = 1 := congrFun f 0
  refine ⟨h, ?_⟩
  funext n
  cases n with
  | zero => simp [ha, h]
  | succ n =>
    rw [mul_next, ha, Int.one_mul, E_next]
    have ex := congrFun f (n+1)
    simp only [invStep, cons_next, scale_app, Int.neg_one_mul] at ex
    omega

/-- The denominator of the n-th row, with constant term normalized to one. -/
def row (a : Series) (n : Int) : Series :=
  cons 1 (tl a) ⊞ (-n) •ₛ X

@[simp] theorem row_zero (a : Series) (n : Int) : row a n 0 = 1 := by simp [row, X]
theorem row_eq {a : Series} (ha : a 0 = 1) (n : Int) :
    row a n = a ⊞ (-n) •ₛ X := by
  have e : cons 1 (tl a) = a := by
    funext i
    cases i with
    | zero => exact ha.symm
    | succ i => rfl
  rw [row, e]

theorem row_agree {m r : Int} {n : Nat} {a c : Series} (h : Agree m n a c) :
    Agree m n (row a r) (row c r) := by
  intro i hi
  cases i with
  | zero => rw [row_zero, row_zero]
  | succ i => exact add_mod (h _ hi) (show (-r * X (i+1))%m = (-r * X (i+1))%m from rfl)

theorem correction {m r : Int} {n : Nat} (hn : 0 < n) {a b c d : Series}
    (hb : Reciprocal m (row a r) b) (hd : Reciprocal m (row c r) d)
    (h : Agree m n a c) : (a n + b n)%m = (c n + d n)%m := by
  have ac := row_agree (r := r) h
  have s := leading (row_zero a r) (row_zero c r) hb hd ac
    (agree_inv (row_zero a r) (row_zero c r) hb hd ac)
  cases n with
  | zero => omega
  | succ k =>
    simp only [row, plus_app, cons_next, tl] at s
    rw [Int.add_right_comm (a _), Int.add_right_comm (c _)] at s
    exact cancel_mod s rfl

def diagonal (w a : Series) (n : Nat) : Int :=
  if n = 0 then 1 else a n + inverse (row a (w n)) n

theorem inv_row (a : Series) (n : Int) (m : Int) :
    Reciprocal m (row a n) (inverse (row a n)) := by
  obtain ⟨h, e⟩ := inverse_ok (row_zero a n)
  exact ⟨h, fun i => by rw [e]⟩

theorem diagonal_tri (w : Series) : Triangular (diagonal w) := by
  intro n a c h
  by_cases hz : n = 0
  · simp [diagonal, hz]
  have s := correction (by omega : 0 < n) (inv_row a (w n) 0) (inv_row c (w n) 0) h
  simpa only [diagonal, ite_eq_right hz, Int.emod_zero] using s

/-- Literal source condition. The b in row n is the reciprocal of A − w(n) X. -/
def SourceFor (w a : Series) : Prop :=
  a 0 = 1 ∧ ∀ n : Nat, 0 < n →
    ∃ b : Series, (a ⊞ (-(w n)) •ₛ X) ⋆ b = E ∧ b n = 0

theorem source_iff (w a : Series) : SourceFor w a ↔ a = diagonal w a := by
  constructor
  · rintro ⟨ha, h⟩
    funext n
    by_cases hz : n = 0
    · simp [diagonal, hz, ha]
    obtain ⟨b, hb, hn⟩ := h n (by omega)
    rw [← row_eq ha] at hb
    have e : inverse (row a (w n)) = b := by
      calc
        _ = inverse (row a (w n)) ⋆ (row a (w n) ⋆ b) := by rw [hb, mul_E]
        _ = b := by rw [← assoc, comm (inverse _), (inverse_ok (row_zero a (w n))).2, E_mul]
    simp only [diagonal, ite_eq_right hz, e, hn, Int.add_zero]
  · intro h
    have ha : a 0 = 1 := congrFun h 0
    refine ⟨ha, ?_⟩
    intro n hn
    refine ⟨inverse (row a (w n)), ?_, ?_⟩
    · rw [← row_eq ha]
      exact (inverse_ok (row_zero a (w n))).2
    · have e := congrFun h n
      rw [diagonal, ite_eq_right (by omega : n ≠ 0)] at e
      omega

/-- Existence and uniqueness over the integers, without a precomputed sequence. -/
theorem existence_unique (w : Series) : ∃ a, SourceFor w a ∧ ∀ b, SourceFor w b → b = a :=
  ⟨build (diagonal w), (source_iff w _).2 (build_eq (diagonal_tri w)),
    fun _ hb => build_unique (diagonal_tri w) ((source_iff w _).1 hb)⟩

theorem transfer {w a c : Series} (ha : SourceFor w a) (hc : c 0 = 1)
    (model : ∀ n, 0 < n → ∃ d, Reciprocal 4 (row c (w n)) d ∧ d n % 4 = 0) :
    a ≡₄ c := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz, ha.1, hc]
    have hn : 0 < n := by omega
    obtain ⟨d, hd, hd0⟩ := model n hn
    have e := correction hn (inv_row a (w n) 4) hd ih
    have s := congrFun ((source_iff w a).1 ha) n
    rw [diagonal, ite_eq_right hz] at s
    omega

/- Substitution x ↦ x². -/

def up (a : Series) : Series :=
  fun n => if n % 2 = 0 then a (n/2) else 0

@[simp] theorem up_even (a : Series) (k : Nat) : up a (2*k) = a k := by
  simp [up, show 2*k/2 = k by omega]
@[simp] theorem up_odd (a : Series) (k : Nat) : up a (2*k+1) = 0 := by
  simp only [up, ite_eq_right (by omega : (2*k+1)%2 ≠ 0)]

theorem parity (n : Nat) : (∃ k, n = 2*k) ∨ (∃ k, n = 2*k+1) := by
  by_cases h : n%2 = 0
  · exact .inl ⟨n/2, by omega⟩
  · exact .inr ⟨n/2, by omega⟩

theorem up_tl (a : Series) (n : Nat) : up a (n+2) = up (tl a) n := by
  simp only [up, tl, show (n+2)%2 = n%2 by omega, show (n+2)/2 = n/2+1 by omega]

theorem tl_up (a : Series) : tl (up a) = sh (up (tl a)) := by
  funext n
  cases n with
  | zero => rfl
  | succ k => exact up_tl a k

theorem up_plus (a b : Series) : up (a ⊞ b) = up a ⊞ up b := by
  funext n
  rcases parity n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp

theorem up_scale (r : Int) (a : Series) : up (r •ₛ a) = r •ₛ up a := by
  funext n
  rcases parity n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp

theorem up_mul (a b : Series) : up a ⋆ up b = up (a ⋆ b) := by
  funext n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 =>
      rw [mul_next, tl_up, sh_mul]
      change _ * 0 + 0 = 0
      simp
    | k+2 =>
      rw [mul_next, tl_up, sh_mul, sh_next, ih k (by omega), up_tl, up_tl,
          tl_mul, up_plus, up_scale]
      rfl

theorem sq_odd (a : Series) (k : Nat) : (a ⋆ a) (2*k+1) % 2 = 0 := by
  induction k generalizing a with
  | zero =>
    change (a 0 * a 1 + a 1 * a 0) % 2 = 0
    rw [Int.mul_comm (a 1), ← Int.two_mul, Int.mul_emod_right]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, mul_next, mul_next_r (tl a)]
    change (a 0 * a (2*k+1+2) + (a (2*k+1+2) * a 0 + _)) % 2 = 0
    rw [Int.mul_comm _ (a 0)]
    have h := ih (tl a)
    omega

theorem square_lift {a b : Series} (h : ∀ i, a i % 2 = b i % 2) :
    (a ⋆ a) ≡₄ (b ⋆ b) := by
  let v : Series := fun i => (a i - b i) / 2
  have e : a = b ⊞ 2 •ₛ v := by
    funext i
    simp only [plus_app, scale_app, v]
    have := h i
    omega
  intro i
  rw [e, plus_mul, mul_plus, mul_plus, mul_scale, scale_mul, scale_mul, mul_scale,
      comm v b]
  simp only [plus_app, scale_app]
  omega

/- Binary support, proved by removing the lowest bit. -/

def Power (n : Nat) : Prop := ∃ i : Nat, n = 2^i
def Pair (n : Nat) : Prop := ∃ i j : Nat, i < j ∧ n = 2^i + 2^j

theorem power_even (k : Nat) : Power (2*k) ↔ Power k := by
  constructor
  · rintro ⟨i, h⟩
    cases i with
    | zero => simp at h; omega
    | succ i => rw [Nat.pow_succ] at h; exact ⟨i, by omega⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i+1, by rw [Nat.pow_succ, Nat.mul_comm]⟩

theorem power_odd (k : Nat) : Power (2*k+1) ↔ k = 0 := by
  constructor
  · rintro ⟨i, h⟩
    cases i with
    | zero => simp at h; omega
    | succ i => rw [Nat.pow_succ] at h; omega
  · intro e; exact ⟨0, by simp [e]⟩

theorem pair_even (k : Nat) : Pair (2*k) ↔ Pair k := by
  constructor
  · rintro ⟨i, j, hij, h⟩
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.pow_succ _ j] at h
      cases i with
      | zero => rw [Nat.pow_zero] at h; omega
      | succ i =>
        rw [Nat.pow_succ _ i] at h
        exact ⟨i, j, by omega, by omega⟩
  · rintro ⟨i, j, hij, h⟩
    exact ⟨i+1, j+1, by omega, by rw [Nat.pow_succ, Nat.pow_succ _ j]; omega⟩

theorem pair_odd (k : Nat) : Pair (2*k+1) ↔ Power k := by
  constructor
  · rintro ⟨i, j, hij, h⟩
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.pow_succ _ j] at h
      cases i with
      | zero => rw [Nat.pow_zero] at h; exact ⟨j, by omega⟩
      | succ i => rw [Nat.pow_succ _ i] at h; omega
  · rintro ⟨i, h⟩
    exact ⟨0, i+1, by omega, by rw [Nat.pow_zero, Nat.pow_succ]; omega⟩

theorem not_power_zero : ¬ Power 0 := by
  rintro ⟨i, h⟩
  have : 0 < (2:Nat)^i := Nat.pow_pos (by omega)
  omega

theorem not_pair_zero : ¬ Pair 0 := by
  rintro ⟨i, j, _, h⟩
  have hj : 0 < (2:Nat)^j := Nat.pow_pos (by omega)
  have : 0 < (2:Nat)^i := Nat.pow_pos (by omega)
  omega

/-- Coefficients of x + x² + x⁴ + x⁸ + ⋯. -/
def P (n : Nat) : Int :=
  if n = 0 then 0 else if n = 1 then 1 else if n%2 = 0 then P (n/2) else 0
termination_by n

@[simp] theorem P0 : P 0 = 0 := by rw [P]; rfl
@[simp] theorem P1 : P 1 = 1 := by rw [P]; rfl
theorem P_even (k : Nat) : P (2*k) = P k := by
  by_cases h : k = 0
  · rw [h]
  rw [P, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show 2*k/2 = k by omega]

theorem P_odd (k : Nat) : P (2*k+1) = E k := by
  cases k with
  | zero => exact P1
  | succ k =>
    rw [P, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), E_next]

theorem P_spec (n : Nat) : (P n = 0 ∨ P n = 1) ∧ (P n = 1 ↔ Power n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · simp [hz, not_power_zero]
    rcases parity n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [P_even, power_even]
      exact ih k (by omega)
    · rw [P_odd, power_odd]
      cases k <;> simp

theorem X_even (k : Nat) : X (2*k) = 0 := by
  cases k with
  | zero => rfl
  | succ k => rw [show 2*(k+1) = 2*k+2 by omega]; rfl

@[simp] theorem E_even (k : Nat) : E (2*k) = E k := by
  cases k with
  | zero => rfl
  | succ k => rw [show 2*(k+1) = 2*k+2 by omega]; rfl

theorem P_split : P = X ⊞ up P := by
  funext n
  rcases parity n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [P_even, X_even]
  · simp [P_odd, X]

/-- The coefficient formula that will control the answer. -/
def H : Series := X ⊞ (-1) •ₛ (P ⋆ P)

theorem P_squared : P ⋆ P = sh X ⊞ sh (up P) ⊞ (sh (up P) ⊞ up (P ⋆ P)) := by
  calc
    P ⋆ P = (X ⊞ up P) ⋆ (X ⊞ up P) := congrArg (fun f => f ⋆ f) P_split
    _ = _ := by rw [plus_mul, mul_plus, mul_plus, up_mul]; simp [X]

@[simp] theorem H0 : H 0 = 0 := by simp [H, X]
@[simp] theorem H1 : H 1 = 1 := by simp [H, X, mul_next, tl]

theorem H_even (k : Nat) : H (2*k) = H k - 2 * X k := by
  have h : (P ⋆ P) (2*k) = X k + (P ⋆ P) k := by
    calc
      _ = (sh X ⊞ sh (up P) ⊞ (sh (up P) ⊞ up (P ⋆ P))) (2*k) := congrFun P_squared _
      _ = _ := by
        simp only [plus_app, up_even]
        cases k with
        | zero => simp [X]
        | succ k =>
          rw [show 2*(k+1) = 2*k+2 by omega]
          simp [X]
  simp only [H, plus_app, scale_app, X_even, h]
  omega

theorem H_odd (k : Nat) : H (2*k+1) = E k - 2 * P k := by
  have h := congrFun P_squared (2*k+1)
  simp only [plus_app, sh_next, X_even, up_odd, up_even] at h
  have x : X (2*k+1) = E k := by
    change E (2*k) = E k
    cases k with
    | zero => rfl
    | succ k => rw [show 2*(k+1) = 2*k+2 by omega]; rfl
  simp only [H, plus_app, scale_app, x]
  omega

theorem H_spec (n : Nat) : H n % 2 = P n ∧ (H n % 4 = 2 ↔ Pair n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · simp [hz, not_pair_zero]
    rcases parity n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [H_even, P_even, pair_even]
      have h := ih k (by omega)
      by_cases hk : k = 1
      · subst k
        have hn : ¬ Pair 1 := by
          intro hp
          have he := h.2.mpr hp
          rw [H1] at he
          omega
        rw [H1, P1, show X 1 = 1 from rfl]
        simp [hn]
      have hx : X k = 0 := by
        match k with
        | 0 => rfl
        | 1 => contradiction
        | _+2 => rfl
      simpa only [hx, Int.mul_zero, Int.sub_zero] using h
    · rw [H_odd, P_odd, pair_odd]
      obtain ⟨h, e⟩ := P_spec k
      cases k with
      | zero => simp [not_power_zero]
      | succ k => rw [E_next, ← e]; omega

/- A two-term calculation in (ℤ/4ℤ)[[x]].
   H = x − P² is congruent to P modulo two, so H + H² ≡ x modulo four.
   Thus T = 1 + H(x²) and R = H(x²)/x² satisfy T R ≡ 1. -/

def T : Series := E ⊞ up H
def R : Series := up (tl H)
def candidate : Series := T ⊞ X

theorem H_quad : (H ⊞ (H ⋆ H)) ≡₄ X := by
  have h : (H ⋆ H) ≡₄ (P ⋆ P) :=
    square_lift (fun i => by have h := (H_spec i).1; omega)
  intro i
  rw [plus_app]
  have e : H i = X i - (P ⋆ P) i := by simp [H, Int.sub_eq_add_neg]
  have g := h i
  omega

theorem up_H : up H = sh (sh R) := by
  funext i
  match i with
  | 0 => exact H0
  | 1 => rfl
  | i+2 => exact up_tl H i

theorem up_X : up X = sh (sh E) := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | i+2 =>
    rw [up_tl, sh_next, sh_next]
    change up E i = E i
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 => rw [up_tl]; simp [up, tl]

theorem TR : (T ⋆ R) ≡₄ E := by
  have h : (T ⋆ up H) ≡₄ up X := by
    rw [T, plus_mul, E_mul, up_mul, ← up_plus]
    intro i
    rcases parity i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [up_even, up_even]; exact H_quad k
    · rw [up_odd, up_odd]
  rw [up_H, mul_sh, mul_sh, up_X] at h
  exact fun i => h (i+2)

theorem TRR : (T ⋆ (R ⋆ R)) ≡₄ R := by
  rw [← assoc]
  have h := TR.mul_right R
  rw [E_mul] at h
  exact h

theorem Eq4.shift {a b : Series} (h : a ≡₄ b) : sh a ≡₄ sh b := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

theorem four_dvd_mul (a b : Int) (ha : a%2 = 0) (hb : b%2 = 0) : (a*b)%4 = 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, a = 2*u := ⟨a/2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = 2*v := ⟨b/2, by omega⟩
  rw [show (2*u)*(2*v) = 4*(u*v) by
    rw [Int.mul_assoc, ← Int.mul_assoc u, Int.mul_comm u 2, Int.mul_assoc 2 u,
        ← Int.mul_assoc 2 2]; rfl]
  omega

theorem odd_sq (s : Int) (hs : s%2 = 1) : s*s%4 = 1 := by
  have h := four_dvd_mul (s-1) (s+1) (by omega) (by omega)
  rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one] at h
  omega

/-- A shared inverse formula for the even and odd rows. -/
theorem certify (s e : Int) (u v : Series) (he : s*s%4 = e%4)
    (hu : (T ⋆ u) ≡₄ (E ⊞ e •ₛ sh (sh v))) (hv : (T ⋆ v) ≡₄ u) :
    ((T ⊞ s •ₛ X) ⋆ (u ⊞ (-s) •ₛ sh v)) ≡₄ E := by
  rw [plus_mul, mul_plus, mul_plus, mul_scale, mul_sh, scale_mul, scale_mul,
      mul_scale, X, sh_mul, sh_mul, E_mul, E_mul]
  intro i
  have h1 := mul_mod (show s%4 = s%4 from rfl) (hv.shift i)
  have h2 := mul_mod he (show sh (sh v) i % 4 = sh (sh v) i % 4 from rfl)
  have h3 := hu i
  simp only [plus_app, scale_app, Int.neg_mul, Int.mul_neg, ← Int.mul_assoc] at h3 ⊢
  omega

theorem candidate_zero : candidate 0 = 1 := by
  change 1 + H 0 + 0 = (1:Int)
  rw [H0]; rfl

theorem row_candidate (n : Int) : row candidate n = T ⊞ (1-n) •ₛ X := by
  rw [row_eq candidate_zero, candidate]
  funext i
  simp only [plus_app, scale_app, Int.sub_mul, Int.one_mul, Int.neg_mul]
  omega

/- Which row parameters actually matter? -/

theorem odd_unit (s b : Int) (hs : s%2 = 1) : (s*b)%4 = 0 ↔ b%4 = 0 := by
  constructor
  · intro h
    have e := mul_mod (show s*s%4 = (1:Int)%4 from odd_sq s hs) (show b%4 = b%4 from rfl)
    have z := mul_mod (show s%4 = s%4 from rfl) (show (s*b)%4 = (0:Int)%4 from h)
    rw [← Int.mul_assoc, Int.mul_zero] at z
    change (s*s*b)%4 = (1*b)%4 at e
    rw [Int.one_mul] at e
    omega
  · intro h
    rw [Int.mul_emod, h, Int.mul_zero]; rfl

theorem square_even (a : Series) (k : Nat) : (a ⋆ a) (2*k) % 2 = a k % 2 := by
  induction k generalizing a with
  | zero =>
    change a 0 * a 0 % 2 = a 0 % 2
    by_cases h : a 0 % 2 = 0
    · have e := four_dvd_mul _ _ h h; omega
    · have e := odd_sq (a 0) (by omega); omega
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, mul_next, mul_next_r (tl a)]
    change (a 0 * a (2*k+2) + (a (2*k+2) * a 0 + _)) % 2 = tl a k % 2
    rw [Int.mul_comm _ (a 0)]
    have h := ih (tl a)
    omega

def Marked (k : Nat) : Prop := Power (k+1) ∨ Pair (k+1)
def Sensitive (k : Nat) : Prop := ∃ j, k = 2*j ∧ Power (j+1)

theorem H_nonzero (k : Nat) : H (k+1) % 4 ≠ 0 ↔ Marked k := by
  have ⟨h, e⟩ := H_spec (k+1)
  have ⟨p, q⟩ := P_spec (k+1)
  rw [Marked, ← q, ← e]
  omega

theorem sensitive_iff (k : Nat) : (R ⋆ R) (2*k) % 2 = 1 ↔ Sensitive k := by
  rw [R, up_mul, up_even]
  rcases parity k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [square_even, tl, (H_spec _).1, (P_spec _).2]
    constructor
    · exact fun h => ⟨j, rfl, h⟩
    · rintro ⟨i, hi, h⟩
      have : i = j := by omega
      rwa [this] at h
  · rw [sq_odd]
    constructor
    · intro h; omega
    · rintro ⟨i, hi, _⟩; omega

/-- The reciprocal of the proposed series minus r x, modulo four. -/
def testInv (r : Int) : Series :=
  if r%2 = 0 then E ⊞ (r-1) •ₛ sh R else R ⊞ (r-1) •ₛ sh (R ⋆ R)

theorem testInv_ok (r : Int) : Reciprocal 4 (row candidate r) (testInv r) := by
  rw [row_candidate, testInv, show r-1 = -(1-r) by omega]
  by_cases h : r%2 = 0
  · rw [ite_eq_left h]
    refine ⟨by simp, ?_⟩
    apply certify (1-r) 1 E R (odd_sq _ (by omega)) _ TR
    rw [mul_E, T, up_H]
    intro i; simp
  · rw [ite_eq_right h]
    have r0 : R 0 = 1 := H1
    refine ⟨by simp [r0], ?_⟩
    have ev : (1-r)%2 = 0 := by omega
    apply certify (1-r) 0 R (R ⋆ R) (four_dvd_mul _ _ ev ev) _ TRR
    intro i
    simpa using TR i

theorem even_test (r : Int) (k : Nat) (hk : 0 < k) :
    testInv r (2*k) % 4 = 0 ↔ (Marked k → r%2 = 0) := by
  have h₁ : sh R (2*k) = 0 := by
    rw [show 2*k = 2*(k-1)+1+1 by omega, sh_next, R, up_odd]
  have h₂ : sh (R ⋆ R) (2*k) = 0 := by
    rw [show 2*k = 2*(k-1)+1+1 by omega, sh_next, R, up_mul, up_odd]
  have h₃ : E (2*k) = 0 := by rw [show 2*k = 2*(k-1)+1+1 by omega, E_next]
  by_cases h : r%2 = 0
  · simp [testInv, h, h₁, h₃]
  · rw [testInv, ite_eq_right h, plus_app, scale_app, h₂, Int.mul_zero, Int.add_zero,
        R, up_even, tl, ← H_nonzero]
    omega

theorem odd_test (r : Int) (k : Nat) :
    testInv r (2*k+1) % 4 = 0 ↔
      (Marked k → r%2 = 1) ∧ (Sensitive k → r%4 ≠ 3) := by
  rw [← H_nonzero, ← sensitive_iff]
  by_cases h : r%2 = 0
  · rw [testInv, ite_eq_left h, plus_app, scale_app, sh_next, E_next, Int.zero_add,
        R, up_even, tl, odd_unit _ _ (by omega)]
    omega
  · rw [testInv, ite_eq_right h, plus_app, scale_app, sh_next,
        show R (2*k+1) = 0 from up_odd _ _, Int.zero_add]
    by_cases q : (R ⋆ R) (2*k) % 2 = 1
    · rw [Int.mul_comm, odd_unit _ _ q]
      omega
    · have z := four_dvd_mul (r-1) ((R ⋆ R) (2*k)) (by omega) (by omega)
      omega

/-- Only indices k+1 of binary weight one or two force a parity.
    A separate restriction excludes 3 mod 4 at 4j+1 when j+1 is a power of two. -/
def Admissible (w : Series) : Prop :=
  (∀ k, 0 < k → Marked k → w (2*k) % 2 = 0) ∧
  (∀ k, Marked k → w (2*k+1) % 2 = 1) ∧
  (∀ j, Power (j+1) → w (4*j+1) % 4 ≠ 3)

theorem tests_iff (w : Series) :
    (∀ n, 0 < n → testInv (w n) n % 4 = 0) ↔ Admissible w := by
  constructor
  · intro h
    refine ⟨fun k hk => (even_test _ k hk).1 (h _ (by omega)), ?_, ?_⟩
    · intro k
      exact ((odd_test _ k).1 (h _ (by omega))).1
    · intro j hj
      rw [show 4*j+1 = 2*(2*j)+1 by omega]
      exact ((odd_test _ (2*j)).1 (h _ (by omega))).2 ⟨j, rfl, hj⟩
  · rintro ⟨he, ho, hs⟩ n hn
    rcases parity n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact (even_test _ k (by omega)).2 (he k (by omega))
    · refine (odd_test _ k).2 ⟨ho k, ?_⟩
      rintro ⟨j, rfl, hj⟩
      rw [show 2*(2*j)+1 = 4*j+1 by omega]
      exact hs j hj

/-- Exact classification for arbitrary integer parameters, in both directions. -/
theorem parameter_criterion {w a : Series} (ha : SourceFor w a) :
    a ≡₄ candidate ↔ Admissible w := by
  rw [← tests_iff]
  constructor
  · intro h n hn
    have e := correction hn (inv_row a (w n) 4) (testInv_ok (w n)) (fun i _ => h i)
    have s := congrFun ((source_iff w a).1 ha) n
    rw [diagonal, ite_eq_right (by omega : n ≠ 0)] at s
    have z := h n
    omega
  · intro h
    exact transfer ha candidate_zero (fun n hn => ⟨_, testInv_ok _, h n hn⟩)

def linear : Series := fun n => (n:Int)
def quadratic : Series := fun n => (n:Int) * (n:Int)

theorem linear_ok : Admissible linear := by
  unfold Admissible linear
  exact ⟨by intros; omega, by intros; omega, by intros; omega⟩

theorem quadratic_ok : Admissible quadratic := by
  unfold Admissible quadratic
  refine ⟨?_, ?_, ?_⟩
  · intro k _ _
    have h := four_dvd_mul (↑(2*k) : Int) (↑(2*k) : Int) (by omega) (by omega)
    omega
  · intro k _
    have h := odd_sq (↑(2*k+1) : Int) (by omega)
    omega
  · intro j _
    have h := odd_sq (↑(4*j+1) : Int) (by omega)
    omega

theorem same_as_hanna {w a b : Series} (ha : SourceFor w a) (hb : SourceFor linear b) :
    a ≡₄ b ↔ Admissible w := by
  have e := (parameter_criterion hb).2 linear_ok
  rw [← parameter_criterion ha]
  exact ⟨fun h i => (h i).trans (e i), fun h i => (h i).trans (e i).symm⟩

theorem even_formula {a : Series} (ha : a ≡₄ candidate) (k : Nat) (hk : 0 < k) :
    a (2*k) % 4 = H k % 4 := by
  rw [ha _, candidate, T, plus_app, plus_app, up_even, X_even]
  have he : E (2*k) = 0 := by
    rw [show 2*k = (2*k-1)+1 by omega, E_next]
  rw [he, Int.zero_add, Int.add_zero]

theorem odd_formula {a : Series} (ha : a ≡₄ candidate) (k : Nat) :
    a (2*k+1) % 4 = E k := by
  rw [ha _, candidate, T, plus_app, plus_app, up_odd, E_next, X, sh_next]
  cases k with
  | zero => rfl
  | succ k => rw [show 2*(k+1) = 2*k+2 by omega, E_next, E_next]; rfl

/-- The residue-two criterion. No natural-number division is used in the statement. -/
theorem residue_two {a : Series} (ha : a ≡₄ candidate) (n : Nat) :
    a n % 4 = 2 ↔ ∃ i j : Nat, i < j ∧ n = 2*(2^i + 2^j) := by
  rcases parity n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have e : a (2*k) % 4 = 2 ↔ Pair k := by
      by_cases hz : k = 0
      · subst k; rw [ha _, candidate_zero]; simp [not_pair_zero]
      rw [even_formula ha k (by omega)]
      exact (H_spec k).2
    rw [e]
    constructor
    · rintro ⟨i, j, hij, h⟩
      exact ⟨i, j, hij, by omega⟩
    · rintro ⟨i, j, hij, h⟩
      exact ⟨i, j, hij, by omega⟩
  · rw [odd_formula ha]
    constructor
    · intro h
      cases k <;> simp at h
    · rintro ⟨i, j, _, h⟩
      omega

theorem odd_iff_power {a : Series} (ha : a ≡₄ candidate) (n : Nat) (hn : 0 < n) :
    a n % 2 = 1 ↔ ∃ i : Nat, n = 2^i := by
  change _ ↔ Power n
  rcases parity n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [power_even, ← (P_spec k).2, ← (H_spec k).1]
    have h := even_formula ha k (by omega)
    omega
  · rw [power_odd]
    have h := odd_formula ha k
    cases k with
    | zero => rw [E_zero] at h; omega
    | succ k => rw [E_next] at h; omega

/-- A393170, the mod-four conjecture. -/
theorem hanna_mod_four (a : Series) (ha : SourceFor linear a) (n : Nat) :
    a n % 4 = 2 ↔ ∃ i j : Nat, i < j ∧ n = 2*(2^i + 2^j) :=
  residue_two ((parameter_criterion ha).2 linear_ok) n

/-- A393173, the mod-four conjecture. -/
theorem hanna_square_mod_four (a : Series) (ha : SourceFor quadratic a) (n : Nat) :
    a n % 4 = 2 ↔ ∃ i j : Nat, i < j ∧ n = 2*(2^i + 2^j) :=
  residue_two ((parameter_criterion ha).2 quadratic_ok) n

#print axioms existence_unique
#print axioms parameter_criterion
#print axioms same_as_hanna
#print axioms odd_iff_power
#print axioms hanna_mod_four
#print axioms hanna_square_mod_four

end Hanna

