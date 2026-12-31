/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A258377--A258381. A binomial transform conjugates a nonlinear
  functional equation to one whose coefficients gain powers of two.
-/
module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace BinomialOrbit
noncomputable section
open PowerSeries Finset
abbrev R := PowerSeries ℤ

def drop (f : R) : R := mk (fun n => coeff (n+1) f)

@[simp] lemma cd (f : R) (n : ℕ) : coeff n (drop f)=coeff (n+1) f := coeff_mk _ _

lemma splitF (f : R) : f=C (coeff 0 f)+X*drop f := by
  ext n
  cases n with
  | zero => rw [map_add,coeff_zero_C,coeff_zero_X_mul,add_zero]
  | succ n => rw [map_add,coeff_succ_C,zero_add,coeff_succ_X_mul,cd]

lemma dz : drop (0:R)=0 := by ext;simp
lemma du : drop (1:R)=0 := by ext;simp [coeff_one]

lemma da (f g : R) : drop (f+g)=drop f+drop g := by ext;simp
lemma dc (c : ℤ) (f : R) : drop (C c*f)=C c*drop f := by ext;simp
lemma dm (f g : R) : drop (f*g)=drop f*g+C (coeff 0 f)*drop g := by
  ext n
  rw [cd]
  conv_lhs => rw [splitF f,add_mul,mul_assoc]
  rw [map_add,coeff_C_mul,coeff_succ_X_mul,map_add,coeff_C_mul,cd,add_comm]

lemma c0 (f g : R) : coeff 0 (f*g)=coeff 0 f*coeff 0 g := by
  simp only [coeff_zero_eq_constantCoeff_apply,map_mul]

/-- Pascal rule for 1/(1-cX) times f(X/(1-cX)). -/
def value (c : ℤ) : ℕ → R → ℤ
  | 0,f => coeff 0 f
  | n+1,f => c*value c n f+value c n (drop f)

def T (c : ℤ) (f : R) : R := mk (fun n => value c n f)

@[simp] lemma base (c : ℤ) (f : R) : coeff 0 (T c f)=coeff 0 f := by rw [T,coeff_mk,value]
lemma recT (c : ℤ) (f : R) (n : ℕ) :
    coeff (n+1) (T c f)=c*coeff n (T c f)+coeff n (T c (drop f)) := by
  simp only [T,coeff_mk,value]

lemma dT (c : ℤ) (f : R) : drop (T c f)=C c*T c f+T c (drop f) := by
  ext n
  rw [cd,recT,map_add,coeff_C_mul]

lemma addT (c : ℤ) (f g : R) : T c (f+g)=T c f+T c g := by
  ext n
  rw [map_add]
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [recT,recT,recT,da,ih,ih]
    ring

lemma mulT (c b : ℤ) (f : R) : T c (C b*f)=C b*T c f := by
  ext n
  rw [coeff_C_mul]
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [recT,recT,dc,ih,ih]
    ring

lemma compose (a b : ℤ) (f : R) : T a (T b f)=T (a+b) f := by
  ext n
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [recT,recT,dT,addT,mulT,map_add,coeff_C_mul,ih,ih]
    ring

lemma zeroT (f : R) : T 0 f=f := by
  ext n
  induction n generalizing f with
  | zero => simp
  | succ n ih => rw [recT,zero_mul,zero_add,ih,cd]

lemma leftT (f : R) : T (-1) (T 1 f)=f := by rw [compose,neg_add_cancel,zeroT]
lemma rightT (f : R) : T 1 (T (-1) f)=f := by rw [compose,add_neg_cancel,zeroT]

def D (f : R) := (1-X)*T 1 f
@[simp] lemma baseD (f : R) : coeff 0 (D f)=coeff 0 f := by
  rw [D,c0,map_sub,coeff_zero_one,coeff_zero_X,sub_zero,one_mul,base]
lemma dD (f : R) : drop (D f)=T 1 (drop f) := by
  ext n
  rw [cd,D,sub_mul,one_mul,map_sub,coeff_succ_X_mul,recT]
  ring

lemma unitD : D 1=1 := by
  have v : T 1 0=0 := by
    have t := mulT 1 0 1
    simpa using t
  ext n
  cases n with
  | zero => exact baseD 1
  | succ n => rw [← cd,dD,du,v,map_zero,coeff_one,ite_eq_right (by omega)]

lemma product (f g : R) : T 1 (f*g)=T 1 f*D g := by
  ext n
  induction n generalizing f with
  | zero => rw [base,c0,c0,base,baseD]
  | succ n ih =>
    rw [recT,ih,dm,addT,mulT,map_add,coeff_C_mul,ih]
    conv_rhs => rw [← cd,dm,dT,dD,base,add_mul,mul_assoc,map_one,one_mul,
                    map_add,map_add,coeff_C_mul]
    ring

lemma powerD (f : R) (r : ℕ) : D (f^r)=D f^r := by
  induction r with
  | zero => rw [pow_zero,pow_zero,unitD]
  | succ r ih =>
    rw [pow_succ,pow_succ,D,product,← mul_assoc,← D,ih]

def law (N : ℕ) (f : R) : Prop :=
  coeff 0 f=1 ∧ f^(N+1)=T 1 1*(T 1 (T 1 f))^N

theorem conjugate {N : ℕ} {f : R} (h : law N f) :
    (T (-1) f)^(N+1)=(T 2 (T (-1) f))^N := by
  let H := T (-1) f
  have e : T 1 H=f := rightT _
  have u : T 2 H=T 1 f := by change T 2 (T (-1) f)=_; rw [compose]; norm_num
  have v : D (H^(N+1))=D ((T 2 H)^N) := by
    rw [powerD,powerD,D,D,e,u,mul_pow,h.2,pow_succ,mul_pow]
    calc
      _ = ((1-X)*T 1 (1:R))*((1-X)^N*(T 1 (T 1 f))^N) := by ring
      _ = _ := by rw [← D,unitD,one_mul]
  have z (g : R) : T 1 1*D g=T 1 g := by rw [← product,one_mul]
  have w := congrArg (fun y => T (-1) (T 1 1*y)) v
  rwa [z,z,leftT,leftT] at w

/-- The ordinary (unweighted) binomial transform. -/
theorem chooseT (f : R) (n : ℕ) :
    coeff n (T 1 f) = ∑ i ∈ range (n+1), (n.choose i : ℤ)*coeff i f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [recT,one_mul,ih,ih]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,Nat.choose_zero_right,
        Nat.cast_one,one_mul,sum_add_distrib,cd]
    rw [sum_range_succ' _ n, sum_range_succ (fun i => (n.choose (i+1) : ℤ)*coeff (i+1) f) n]
    simp only [Nat.choose_zero_right,Nat.choose_succ_self,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul]
    ring

def fits (f : R) (n : ℕ) := ∀ i, i<n → (2:ℤ)^i ∣ coeff i f

lemma fitsMul {f g : R} {n : ℕ} (hf : fits f n) (hg : fits g n) : fits (f*g) n := by
  intro i t
  rw [coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨j,k⟩ e
  have h : j+k=i := mem_antidiagonal.mp e
  rw [← h,pow_add]
  exact mul_dvd_mul (hf j (by omega)) (hg k (by omega))

lemma fitsPow {f : R} {n : ℕ} (hf : fits f n) (r : ℕ) : fits (f^r) n := by
  induction r with
  | zero =>
    intro i _
    rw [pow_zero,coeff_one]
    split
    · subst i;simp
    · simp
  | succ r ih => rw [pow_succ]; exact fitsMul ih hf

lemma edge {f g : R} {n : ℕ} (hf : fits f (n+1)) (hg : fits g (n+1))
    (u : coeff 0 f=1) (v : coeff 0 g=1) :
    (2:ℤ)^(n+1) ∣ coeff (n+1) (f*g)-coeff (n+1) f-coeff (n+1) g := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g),sum_range_succ,sum_range_succ' _ n,
    Nat.sub_self,Nat.sub_zero,u,v,one_mul,mul_one,add_sub_cancel_right,add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  have := mem_range.mp hi
  have p := mul_dvd_mul (hf (i+1) (by omega)) (hg (n+1-(i+1)) (by omega))
  rwa [← pow_add,show i+1+(n+1-(i+1))=n+1 by omega] at p

lemma constantPow {f : R} (u : coeff 0 f=1) (r : ℕ) : coeff 0 (f^r)=1 := by
  rw [coeff_zero_eq_constantCoeff_apply,map_pow,← coeff_zero_eq_constantCoeff_apply,u,one_pow]

lemma linear {f : R} {n : ℕ} (hf : fits f (n+1)) (u : coeff 0 f=1) (r : ℕ) :
    (2:ℤ)^(n+1) ∣ coeff (n+1) (f^r)-r*coeff (n+1) f := by
  induction r with
  | zero => simp [coeff_one]
  | succ r ih =>
    have e := edge (fitsPow hf r) hf (constantPow u r) u
    rw [pow_succ f,Nat.cast_succ]
    convert dvd_add e ih using 1
    ring

lemma gain (n s : ℕ) (f : R) (h : ∀ i, i<n → (2:ℤ)^(s+i) ∣ coeff i f) :
    (2:ℤ)^(s+n) ∣ coeff n (T 2 f)-coeff n f := by
  induction n generalizing s f with
  | zero => simp
  | succ n ih =>
    have p := ih s f (fun i t => h i (by omega))
    have r : (2:ℤ)^(s+n)∣coeff n (T 2 f) := by
      simpa using dvd_add p (h n (by omega))
    have q := ih (s+1) (drop f) (by
      intro i t
      rw [cd,show s+1+i=s+(i+1) by omega]
      exact h _ (by omega))
    rw [cd,show s+1+n=s+(n+1) by omega] at q
    have e : (2:ℤ)^(s+(n+1))∣2*coeff n (T 2 f) := by
      rw [← add_assoc,pow_succ']
      exact mul_dvd_mul_left _ r
    rw [recT,add_sub_assoc]
    exact dvd_add e q

theorem differences {N : ℕ} {f : R} (h : law N f) (i : ℕ) :
    (2:ℤ)^i ∣ coeff i (T (-1) f) := by
  let H := T (-1) f
  have u : coeff 0 H=1 := (base _ _).trans h.1
  have v : coeff 0 (T 2 H)=1 := (base _ _).trans u
  change (2:ℤ)^i ∣ coeff i H
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ n =>
      have b : fits H (n+1) := ih
      have g (j : ℕ) (t : j≤n+1) : (2:ℤ)^j∣coeff j (T 2 H)-coeff j H := by
        simpa only [zero_add] using gain j 0 H (by
          intro k r
          rw [zero_add]
          exact ih k (by omega))
      have d : fits (T 2 H) (n+1) := by
        intro j t
        simpa using dvd_add (g j t.le) (ih _ t)
      have l := linear b u (N+1)
      have r := linear d v N
      have eq : H^(N+1)=(T 2 H)^N := conjugate h
      rw [eq,Nat.cast_succ] at l
      have m := dvd_add (dvd_sub r l) (dvd_mul_of_dvd_right (g (n+1) le_rfl) (N:ℤ))
      convert m using 1
      ring

def table (f : R) (i n : ℕ) := coeff n (T 1 (mk fun j => coeff (i+j) (T (-1) f)))

def Pascal (g : ℕ → ℕ → ℤ) := ∀ i n, g i (n+1)=g i n+g (i+1) n
def Heavy (g : ℕ → ℕ → ℤ) (s : ℕ) := ∀ i n, (2:ℤ)^(s+i)∣g i n

lemma rowZero (f : R) (n : ℕ) : table f 0 n=coeff n f := by
  have t : (mk fun j => coeff (0+j) (T (-1) f))=T (-1) f := by ext;simp
  rw [table,t,rightT]

lemma colZero (f : R) (i : ℕ) : table f i 0=coeff i (T (-1) f) := by
  rw [table,base,coeff_mk,Nat.add_zero]

lemma pascal (f : R) : Pascal (table f) := by
  intro i n
  have t : drop (mk fun j => coeff (i+j) (T (-1) f)) =
      mk fun j => coeff (i+1+j) (T (-1) f) := by
    ext j
    rw [cd,coeff_mk,coeff_mk,show i+(j+1)=i+1+j by omega]
  rw [table,recT,one_mul,t]
  rfl

lemma heavy {N : ℕ} {f : R} (h : law N f) : Heavy (table f) 0 := by
  intro i n
  rw [zero_add]
  induction n generalizing i with
  | zero => rw [colZero]; exact differences h _
  | succ n ih =>
    rw [pascal]
    exact dvd_add (ih i) (dvd_trans (pow_dvd_pow _ (by omega : i≤ i+1)) (ih _))

lemma along (f : ℕ → ℤ) (m : ℤ) (h : ∀ n, m∣f (n+1)-f n) (n t : ℕ) :
    m∣f (n+t)-f n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc]
    convert dvd_add (h (n+t)) ih using 1
    ring

def jump (g : ℕ → ℕ → ℤ) (k i n : ℕ) := g i (n+2^k)-g i n

lemma pascalJump {g : ℕ → ℕ → ℤ} (h : Pascal g) (k : ℕ) : Pascal (jump g k) := by
  intro i n
  unfold jump
  rw [show n+1+2^k=n+2^k+1 by omega,h,h]
  ring

lemma doubleJump (g : ℕ → ℕ → ℤ) (k i n : ℕ) :
    jump g (k+1) i n = 2*jump g k i n+jump (jump g k) k i n := by
  unfold jump
  rw [show n+2^(k+1)=n+2^k+2^k by rw [pow_succ];omega]
  ring

theorem liftJump {g : ℕ → ℕ → ℤ} {s : ℕ} (h : Pascal g) (a : Heavy g s) (k : ℕ) :
    Heavy (jump g k) (s+k+1) := by
  induction k with
  | zero =>
    intro i n
    rw [jump,pow_zero,h,add_sub_cancel_left,show s+0+1+i=s+(i+1) by omega]
    exact a _ _
  | succ k ih =>
    intro i n
    rw [doubleJump]
    apply dvd_add
    · rw [show s+(k+1)+1+i=s+k+1+i+1 by omega,pow_succ']
      exact mul_dvd_mul_left _ (ih _ _)
    · rw [show s+(k+1)+1+i=s+k+1+(i+1) by omega]
      apply along (jump g k i)
      intro t
      rw [pascalJump h k,add_sub_cancel_left]
      exact ih _ _

def period (f : R) (k d : ℕ) := ∀ n, (2:ℤ)^(k+1)∣coeff (n+d) f-coeff n f

theorem periodic {N : ℕ} {f : R} (h : law N f) (k : ℕ) : period f k (2^k) := by
  intro n
  have t := liftJump (pascal f) (heavy h) k 0 n
  rwa [zero_add,add_zero,jump,rowZero,rowZero] at t

theorem odd {N : ℕ} {f : R} (h : law N f) (n : ℕ) : (2:ℤ)∣coeff n f-1 := by
  have t := along (fun i => coeff i f) 2 (periodic h 0) 0 n
  rwa [zero_add,h.1] at t

#print axioms chooseT
#print axioms conjugate
#print axioms differences
#print axioms liftJump
#print axioms periodic
#print axioms odd

lemma coefficientOne {f : R} (u : coeff 0 f=1) (r : ℕ) :
    coeff 1 (f^r)=r*coeff 1 f := by
  induction r with
  | zero => simp [coeff_one]
  | succ r ih =>
    rw [pow_succ,← cd,dm,map_add,c0,cd,coeff_C_mul,cd,u,constantPow u,ih,Nat.cast_succ]
    ring

lemma coefficientTwo {f : R} (u : coeff 0 f=1) (r : ℕ) :
    2*coeff 2 (f^r)=2*r*coeff 2 f+r*((r:ℤ)-1)*(coeff 1 f)^2 := by
  induction r with
  | zero => simp [coeff_one]
  | succ r ih =>
    rw [pow_succ,← cd,dm,map_add,coeff_C_mul,← cd (drop (f^r)*f),dm,map_add,c0,
        coeff_C_mul,cd,cd,cd,cd,cd,u,constantPow u,coefficientOne u,Nat.cast_succ]
    linear_combination ih

lemma startT {f : R} (u : coeff 0 f=1) (c : ℤ) :
    coeff 1 (T c f)=c+coeff 1 f ∧
    coeff 2 (T c f)=c^2+2*c*coeff 1 f+coeff 2 f := by
  have y : coeff 1 (T c f)=c+coeff 1 f := by rw [recT _ _ 0,base,base,cd,u,mul_one]
  refine ⟨y,?_⟩
  rw [recT _ _ 1,y,recT _ _ 0,base,base,cd,cd,cd]
  ring

theorem firstTwo {f : R} {N : ℕ} (h : law N f) :
    coeff 1 f=1+2*N ∧ coeff 2 f=1+6*N*((N:ℤ)+1) := by
  let H := T (-1) f
  have u : coeff 0 H=1 := by rw [base,h.1]
  have v : coeff 0 (T 2 H)=1 := by rw [base,u]
  have eq : H^(N+1)=(T 2 H)^N := conjugate h
  have x := coefficientOne u (N+1)
  rw [eq,coefficientOne v,(startT u _).1,Nat.cast_succ] at x
  have a : coeff 1 H=2*N := by linear_combination -x
  have y := coefficientTwo u (N+1)
  rw [eq,coefficientTwo v,(startT u _).1,(startT u _).2,a,Nat.cast_succ] at y
  have b : coeff 2 H=2*N*(3*(N:ℤ)+1) := by
    apply mul_left_cancel₀ (by norm_num : (2:ℤ)≠0)
    linear_combination -y
  have z : T 1 H=f := rightT f
  have p := startT u 1
  rw [z,a,b] at p
  exact ⟨by rw [p.1],by rw [p.2];ring⟩

lemma secondEight {N : ℕ} {f : R} (h : law N f) (u : 4∣N) (n : ℕ) :
    (8:ℤ)∣table f 2 n := by
  induction n with
  | zero =>
    obtain ⟨j,rfl⟩ := u
    have e := (startT h.1 (-1)).2
    rw [(firstTwo h).1,(firstTwo h).2] at e
    rw [colZero,e,Nat.cast_mul]
    refine ⟨(j:ℤ)*(12*j+1),?_⟩
    norm_num
    ring
  | succ n ih =>
    rw [pascal]
    exact dvd_add ih (heavy h 3 n)

theorem evenParameter {N : ℕ} {f : R} (h : law N f) (u : 2∣N) (n : ℕ) :
    (4:ℤ)∣coeff n f-1 := by
  have e (i : ℕ) : (4:ℤ)∣table f 1 i := by
    induction i with
    | zero =>
      obtain ⟨j,rfl⟩ := u
      rw [colZero,(startT h.1 _).1,(firstTwo h).1,Nat.cast_mul,Nat.cast_ofNat]
      exact ⟨j,by ring⟩
    | succ i ih => rw [pascal]; exact dvd_add ih (heavy h 2 i)
  have q := along (table f 0) 4 (by intro j; rw [pascal,add_sub_cancel_left]; exact e j) 0 n
  rwa [zero_add,rowZero,rowZero,h.1] at q

theorem multipleFour {N : ℕ} {f : R} (h : law N f) (u : 4∣N) (n : ℕ) :
    (8:ℤ)∣coeff n f-1 := by
  have e (i : ℕ) : (8:ℤ)∣table f 1 i := by
    induction i with
    | zero =>
      obtain ⟨j,rfl⟩ := u
      rw [colZero,(startT h.1 _).1,(firstTwo h).1,Nat.cast_mul,Nat.cast_ofNat]
      exact ⟨j,by ring⟩
    | succ i ih => rw [pascal]; exact dvd_add ih (secondEight h u i)
  have q := along (table f 0) 8 (by intro j; rw [pascal,add_sub_cancel_left]; exact e j) 0 n
  rwa [zero_add,rowZero,rowZero,h.1] at q

#print axioms firstTwo
#print axioms evenParameter
#print axioms multipleFour

lemma twice {N : ℕ} {f : R} (h : law N f) (k : ℕ) (t : 1≤k) :
    (2:ℤ)^(k+3) ∣ jump (jump (table f) k) k 0 0 := by
  have j := liftJump (pascal f) (heavy h) k
  have v := liftJump (pascalJump (pascal f) k) j k 0 0
  exact dvd_trans (pow_dvd_pow _ (by omega : k+3≤0+k+1+k+1+0)) v

lemma gap {N : ℕ} {f : R} (h : law N f) (e : ¬(8:ℤ)∣coeff 2 f-1)
    (k : ℕ) (t : 1≤k) : ¬(2:ℤ)^(k+2)∣jump (table f) k 0 0 := by
  induction k,t using Nat.le_induction with
  | base =>
    rw [jump,rowZero,rowZero,h.1,zero_add]
    exact e
  | succ k t ih =>
    rw [doubleJump]
    intro a
    have v := dvd_sub a (twice h k t)
    rw [add_sub_cancel_right,show k+1+2=k+2+1 by omega,pow_succ'] at v
    exact ih ((mul_dvd_mul_iff_left (by norm_num : (2:ℤ)≠0)).mp v)

lemma repeats {k d : ℕ} {f : R} (h : period f k d) (n j : ℕ) :
    (2:ℤ)^(k+1) ∣ coeff (n+d*j) f - coeff n f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [mul_add,mul_one,← add_assoc]
    convert dvd_add (h (n+d*j)) ih using 1
    ring

lemma minimal {k : ℕ} {f : R} (s : period f (k+1) (2^(k+1)))
    (e : ¬(2:ℤ)^(k+2)∣coeff (2^k) f-coeff 0 f) (t : ℕ) (h : period f (k+1) t) :
    2^(k+1) ∣ t := by
  suffices ∀ d, d≤k+1 → 2^d ∣ t from this _ le_rfl
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    intro u
    obtain ⟨w,hw⟩ := ih (by omega)
    have a : 2∣w := by
      by_contra z
      have j := repeats h 0 (2^(k-d))
      have v := repeats s (2^k) (w/2)
      have y : 0+t*2^(k-d)=2^k+2^(k+1)*(w/2) := by
        rw [zero_add,hw,mul_right_comm,← pow_add,Nat.add_sub_of_le (by omega),pow_succ]
        calc
          _ = 2^k*(1+2*(w/2)) := by rw [show 1+2*(w/2)=w by omega]
          _ = _ := by ring
      rw [y] at j
      apply e
      convert dvd_sub j v using 1
      ring
    rw [hw,pow_succ]
    exact mul_dvd_mul_left _ a

theorem exactLarge {N : ℕ} {f : R} (h : law N f) (u : N%4=1 ∨ N%4=2)
    (k : ℕ) (hk : 2≤k) (t : ℕ) : period f k t ↔ 2^k∣t := by
  have e : ¬(8:ℤ)∣coeff 2 f-1 := by
    rw [(firstTwo h).2,add_sub_cancel_left]
    have w : (N:ℤ)=4*(N/4:ℕ)+1 ∨ (N:ℤ)=4*(N/4:ℕ)+2 := by omega
    rcases w with w|w <;> rw [w] <;> ring_nf <;> omega
  constructor
  · intro v
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have p := gap h e j (by omega)
    rw [jump,rowZero,rowZero,zero_add] at p
    exact minimal (periodic h _) p t v
  · rintro ⟨j,rfl⟩ n
    exact repeats (periodic h k) n j

theorem exactPeriod {N : ℕ} {f : R} (h : law N f) (u : N%4=1)
    (k t : ℕ) : period f k t ↔ 2^k∣t := by
  by_cases a : 2≤k
  · exact exactLarge h (.inl u) _ a _
  constructor
  · intro v
    by_cases z : k=0
    · rw [z,pow_zero];exact one_dvd _
    have b : k=1 := by omega
    subst k
    apply minimal (periodic h 1) _ t v
    rw [pow_zero,(firstTwo h).1,h.1]
    norm_num
    omega
  · rintro ⟨j,rfl⟩ n
    exact repeats (periodic h k) n j

#print axioms exactLarge
#print axioms exactPeriod

/-- A coefficientwise contraction also constructs the series over the integers. -/
def agree (n : ℕ) (f g : R) := ∀ i, i<n → coeff i f=coeff i g

lemma transformDelta {n : ℕ} {f g : R} (h : agree n f g) :
    coeff n (T 1 f)-coeff n (T 1 g)=coeff n f-coeff n g := by
  rw [chooseT,chooseT,sum_range_succ,sum_range_succ (fun i => (n.choose i:ℤ)*coeff i g) n,Nat.choose_self,Nat.cast_one,one_mul,one_mul]
  have e : (∑ i ∈ range n, (n.choose i:ℤ)*coeff i f) =
      ∑ i ∈ range n, (n.choose i:ℤ)*coeff i g := by
    apply sum_congr rfl
    intro i hi
    rw [h _ (mem_range.mp hi)]
  rw [e]
  ring

lemma agreeT {n : ℕ} {f g : R} (h : agree n f g) : agree n (T 1 f) (T 1 g) := by
  intro j t
  exact sub_eq_zero.mp ((transformDelta (n := j) (fun i y => h i (by omega))).trans
    (sub_eq_zero.mpr (h j t)))

lemma agreeMul {n : ℕ} {f g p q : R} (h : agree n f g) (u : agree n p q) :
    agree n (f*p) (g*q) := by
  intro j t
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨a,b⟩ w
  have v : a+b=j := mem_antidiagonal.mp w
  dsimp only
  rw [h a (by omega),u b (by omega)]

lemma agreePow {n : ℕ} {f g : R} (h : agree n f g) (r : ℕ) : agree n (f^r) (g^r) := by
  induction r with
  | zero => rw [pow_zero,pow_zero];exact fun _ _ => rfl
  | succ r ih => rw [pow_succ,pow_succ];exact agreeMul ih h

lemma mulDelta {n : ℕ} {f g p q : R} (h : agree (n+1) f g) (u : agree (n+1) p q)
    (w : coeff 0 f=1) (v : coeff 0 p=1) :
    coeff (n+1) (f*p)-coeff (n+1) (g*q)=
      (coeff (n+1) f-coeff (n+1) g)+(coeff (n+1) p-coeff (n+1) q) := by
  have e : (∑ i ∈ range n, coeff (i+1) f*coeff (n+1-(i+1)) p)=
      ∑ i ∈ range n, coeff (i+1) g*coeff (n+1-(i+1)) q := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [h (i+1) (by omega),u _ (by omega)]
  have y (a b : R) (ha : coeff 0 a=1) (hb : coeff 0 b=1) :
      coeff (n+1) (a*b)=(∑ i ∈ range n, coeff (i+1) a*coeff (n+1-(i+1)) b)+
        coeff (n+1) b+coeff (n+1) a := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i a * coeff j b),sum_range_succ,sum_range_succ' _ n,
      Nat.sub_self,Nat.sub_zero,ha,hb,one_mul,mul_one]
  rw [y f p w v,y g q ((h 0 (by omega)).symm.trans w) ((u 0 (by omega)).symm.trans v),e]
  ring

lemma powDelta {n : ℕ} {f g : R} (h : agree (n+1) f g) (w : coeff 0 f=1) (r : ℕ) :
    coeff (n+1) (f^r)-coeff (n+1) (g^r)=r*(coeff (n+1) f-coeff (n+1) g) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ,mulDelta (agreePow h r) h (constantPow w r) w,ih,Nat.cast_succ]
    ring

def improve (N : ℕ) (f : R) := f+T 1 1*(T 1 (T 1 f))^N-f^(N+1)
lemma baseImprove (N : ℕ) {f : R} (h : coeff 0 f=1) : coeff 0 (improve N f)=1 := by
  rw [improve,map_sub,map_add,c0,base,coeff_zero_one,constantPow h,constantPow (by rwa [base,base]),h]
  norm_num

lemma tighten (N n : ℕ) {f g : R} (h : agree n f g) (u : coeff 0 f=1) (v : coeff 0 g=1) :
    coeff n (improve N f)=coeff n (improve N g) := by
  cases n with
  | zero => rw [baseImprove N u,baseImprove N v]
  | succ n =>
    have w : coeff 0 (T 1 1)=1 := by simp
    have y := mulDelta (n := n) (fun _ _ => rfl) (agreePow (agreeT (agreeT h)) N) w
      (constantPow (by rw [base,base,u]) _)
    rw [powDelta (agreeT (agreeT h)) (by rw [base,base,u]),transformDelta (agreeT h),
        transformDelta h] at y
    rw [improve,improve,map_sub,map_sub,map_add,map_add]
    have z := powDelta h u (N+1)
    rw [Nat.cast_succ] at z
    linear_combination y-z

def approx (N : ℕ) : ℕ → R
  | 0 => 1
  | s+1 => improve N (approx N s)

lemma baseApprox (N s : ℕ) : coeff 0 (approx N s)=1 := by
  induction s with
  | zero => rw [approx,coeff_zero_one]
  | succ s ih => rw [approx,baseImprove _ ih]

def solution (N : ℕ) : R := mk fun i => coeff i (approx N i)

lemma stable (N i r : ℕ) (h : i≤r) : coeff i (solution N)=coeff i (approx N r) := by
  induction i using Nat.strong_induction_on generalizing r with
  | ind i ih =>
    cases i with
    | zero => rw [solution,coeff_mk,baseApprox,baseApprox]
    | succ i =>
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
      rw [solution,coeff_mk,approx,approx]
      apply tighten _ _ _ (baseApprox _ _) (baseApprox _ _)
      intro j hj
      exact (ih j hj i (by omega)).symm.trans (ih j hj s (by omega))

lemma fixed (N : ℕ) {f : R} : improve N f=f ↔ f^(N+1)=T 1 1*(T 1 (T 1 f))^N := by
  rw [improve,sub_eq_iff_eq_add,add_right_inj,eq_comm]

theorem existence (N : ℕ) : ∃! f : R, law N f := by
  have u : coeff 0 (solution N)=1 := by rw [solution,coeff_mk,baseApprox]
  have e : improve N (solution N)=solution N := by
    ext i
    conv_rhs => rw [stable N i (i+1) (by omega),approx]
    exact tighten _ _ (fun j hj => stable N j i hj.le) u (baseApprox N i)
  refine ⟨solution N,⟨u,(fixed N).mp e⟩,?_⟩
  intro g h
  ext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have x := tighten N i (f := g) (g := solution N) ih h.1 u
    rwa [(fixed N).mpr h.2,e] at x

#print axioms existence

end
end BinomialOrbit
end
