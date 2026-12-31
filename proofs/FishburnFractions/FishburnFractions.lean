/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Two continued fractions for the dimension of a Fishburn matrix.
  Peter Bala, OEIS A289314 and A289315.
  The argument allows an arbitrary finite alphabet with a distinguished zero.
  https://oeis.org/A289314   https://oeis.org/A289315
-/
module
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace FishburnCF

section Boards
variable {A : Type} [Zero A] {n k : ℕ}
abbrev Row (A : Type) (k : ℕ) := Fin k → A
def put {β : Type} (z : β) (r : Row β k) : Row β (k+1) :=
  Fin.cons (α:=fun _ => β) z r
@[simp] theorem first {β : Type} (z : β) (r : Row β k) : put z r 0 = z := rfl
@[simp] theorem rest {β : Type} (z : β) (r : Row β k) (i : Fin k) :
    put z r i.succ = r i := Fin.cons_succ _ _ _
@[simp] theorem reconstruct {β : Type} (r : Row β (k+1)) :
    put (r 0) (fun j => r j.succ) = r := Fin.cons_self_tail r

theorem lit (r : Row A (k+1)) :
    r ≠ 0 ↔ r 0 ≠ 0 ∨ (fun j : Fin k => r j.succ) ≠ 0 := by
  constructor
  · intro h
    by_contra! he
    apply h
    funext i
    cases i using Fin.cases with
    | zero => exact he.1
    | succ i => exact congrFun he.2 i
  · rintro h rfl
    simp at h
    exact h rfl

/-- Store columns from shortest to longest. The last column consists of
    its bottom entry and the n entries above that entry. -/
def Core (A : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Core A n × A × Row A n

/-- Rows are numbered from the bottom. A row may already have a nonzero
    entry in an extra column, recorded by the predicate outside. -/
def good : (n : ℕ) → Core A n → (Fin n → Prop) → Prop
  | 0, _, _ => True
  | n+1, (c,z,t), outside =>
    (z ≠ 0 ∨ t ≠ 0) ∧ (z ≠ 0 ∨ outside 0) ∧
      good n c (fun i => t i ≠ 0 ∨ outside i.succ)

abbrev Raw (A : Type) (n k : ℕ) := Core A n × Row (Row A k) n
def valid (b : Raw A n k) : Prop := good n b.1 (fun i => b.2 i ≠ 0)
abbrev Board (A : Type) [Zero A] (n k : ℕ) := { b : Raw A n k // valid b }
abbrev Data (A : Type) (n k : ℕ) := Raw A n k × Row A k
def ok (d : Data A n k) : Prop := valid d.1 ∧ d.2 ≠ 0
def filled (d : Data A n (k+1)) : Prop := d.2 0 ≠ 0 ∨ (fun i => d.1.2 i 0) ≠ 0

/-- Peel off the shortest row, treating the rightmost column as optional. -/
def glue (A : Type) (n k : ℕ) : Data A n (k+1) ≃ Raw A (n+1) k where
  toFun d := ((d.1.1,d.2 0,fun i => d.1.2 i 0),
    put (fun j => d.2 j.succ) (fun i j => d.1.2 i j.succ))
  invFun b := ((b.1.1,fun i => put (b.1.2.2 i) (b.2 i.succ)),put b.1.2.1 (b.2 0))
  left_inv := by intro d; simp
  right_inv := by
    rintro ⟨⟨c,z,t⟩,u⟩
    simp
    change ((c,z,t),put (u 0) (fun i => u i.succ)) = ((c,z,t),u)
    rw [reconstruct]

theorem glued (d : Data A n (k+1)) :
    ok d ∧ filled d ↔ valid (glue A n k d) := by
  have e : (fun i => d.1.2 i ≠ 0) =
      (fun i => d.1.2 i 0 ≠ 0 ∨ (fun j : Fin k => d.1.2 i j.succ) ≠ 0) :=
    funext fun i => propext (lit _)
  unfold ok filled valid
  rw [e,lit d.2]
  simp only [glue,Equiv.coe_fn_mk,good,first,rest]
  tauto

def pad (d : Data A n k) : Data A n (k+1) :=
  ((d.1.1,fun i => put 0 (d.1.2 i)),put 0 d.2)

def trim (d : Data A n (k+1)) : Data A n k :=
  ((d.1.1,fun i j => d.1.2 i j.succ),fun j => d.2 j.succ)

theorem pad_ok (d : Data A n k) : ok (pad d) ↔ ok d := by
  have e (r : Row A k) : put 0 r ≠ 0 ↔ r ≠ 0 := by rw [lit]; simp
  simp only [ok,pad,valid,e]

theorem pad_trim (d : Data A n (k+1)) (h : ¬filled d) : pad (trim d) = d := by
  obtain ⟨hr,hc⟩ : d.2 0=0 ∧ (fun i => d.1.2 i 0)=0 := by
    simpa [filled] using h
  have r : put 0 (fun j => d.2 j.succ) = d.2 := by rw [←hr,reconstruct]
  have c (i : Fin n) : put 0 (fun j => d.1.2 i j.succ) = d.1.2 i := by
    have hh : d.1.2 i 0 = 0 := congrFun hc i
    rw [←hh,reconstruct]
  simp only [pad,trim,c,r]

def lost (A : Type) [Zero A] (n k : ℕ) :
    { d : Data A n k // ok d } ≃
    { d : Data A n (k+1) // ok d ∧ ¬filled d } where
  toFun d := ⟨pad d, (pad_ok _).mpr d.property,by simp [filled,pad]; rfl⟩
  invFun d := ⟨trim d,(pad_ok _).mp (by rw [pad_trim d.val d.property.2]; exact d.property.1)⟩
  left_inv := by intro d; apply Subtype.ext; simp [trim,pad]
  right_inv := by intro d; exact Subtype.ext (pad_trim d.val d.property.2)

def flatten {α : Type} (p q : α → Prop) :
    {y : {x // p x} // q y.val} ≃ {x : α // p x ∧ q x} where
  toFun y := ⟨y.val.val,y.val.property,y.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical in
def cut {α : Type} (p q : α → Prop) :
    {x // p x} ≃ {x : α // p x ∧ q x} ⊕ {x : α // p x ∧ ¬q x} :=
  (Equiv.sumCompl (fun x : {x // p x} => q x.val)).symm.trans
    (Equiv.sumCongr (flatten p q) (flatten p fun x => ¬q x))

abbrev NZ (A : Type) [Zero A] (k : ℕ) := { r : Row A k // r ≠ 0 }

def withRow (A : Type) [Zero A] (n k : ℕ) :
    {d : Data A n k // ok d} ≃ Board A n k × NZ A k :=
  Equiv.subtypeProdEquivProd (p:=fun b : Raw A n k => valid b) (q:=fun r : Row A k => r ≠ 0)

def splitBoards (A : Type) [Zero A] (n k : ℕ) :
    Board A n (k+1) × NZ A (k+1) ≃ Board A (n+1) k ⊕ Board A n k × NZ A k :=
  (withRow A n (k+1)).symm.trans ((cut ok filled).trans
    (Equiv.sumCongr ((glue A n k).subtypeEquiv glued)
      ((lost A n k).symm.trans (withRow A n k))))

variable (A) [Fintype A]

instance coreFin (n : ℕ) : Fintype (Core A n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    exact inferInstanceAs (Fintype (Core A n × A × Row A n))

open scoped Classical
def size (n k : ℕ) : ℚ := Fintype.card (Board A n k)

theorem emptySize (k : ℕ) : size A 0 k = 1 := by
  let e : Board A 0 k ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨((),0),trivial⟩
      left_inv := by
        rintro ⟨⟨c,u⟩,_⟩
        apply Subtype.ext
        exact Prod.ext (Subsingleton.elim (α:=Unit) _ _) (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  rw [size,Fintype.card_congr e]
  simp

def alphabet (A : Type) [Fintype A] : ℚ := Fintype.card A

theorem nzCard (k : ℕ) :
    (Fintype.card (NZ A k) : ℚ) = alphabet A ^ k - 1 := by
  have h : 1 ≤ Fintype.card A ^ k :=
    Nat.one_le_of_lt (pow_pos (Fintype.card_pos (α:=A)) k)
  have e : Fintype.card (NZ A k) = Fintype.card (Row A k) - 1 := by
    rw [←Fintype.card_subtype_eq (α:=Row A k) 0]
    exact Fintype.card_subtype_compl (fun x : Row A k => x=0)
  rw [e,Fintype.card_fun,Fintype.card_fin,Nat.cast_sub h,Nat.cast_one,Nat.cast_pow]
  rfl

theorem counting (n k : ℕ) : size A (n+1) k =
    (1-alphabet A^k)*size A n k + (alphabet A^(k+1)-1)*size A n (k+1) := by
  have h := Fintype.card_congr (splitBoards A n k)
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_prod] at h
  have g := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [Nat.cast_add,Nat.cast_mul,nzCard] at g
  unfold size
  linarith only [g]

end Boards


open PowerSeries
abbrev S := PowerSeries ℚ
abbrev Test := ℚ → ℚ

/-- One row step. The extra columns are encoded in t=q^k. -/
def M (q : ℚ) (f : Test) (t : ℚ) := (1-t)*f t + (q*t-1)*f (q*t)
def act (q : ℚ) (f : Test) : ℕ → Test
  | 0 => f
  | n+1 => M q (act q f n)
def L (q r : ℚ) (f : Test) : S := PowerSeries.mk fun n => act q f n r
def ones : Test := fun _ => 1

variable (q r : ℚ) (k : ℕ)
theorem size_eq (A : Type) [Zero A] [Fintype A] (n k : ℕ) :
    size A n k = act (alphabet A) ones n (alphabet A^k) := by
  induction n generalizing k with
  | zero => rw [emptySize]; rfl
  | succ n ih =>
    rw [counting,ih,ih,act,M,pow_succ' (alphabet A) k]

theorem combine (f g : Test) (a b : ℚ) :
    L q r (fun t => a*f t + b*g t) = C a*L q r f + C b*L q r g := by
  ext n
  rw [L,map_add,coeff_C_mul,coeff_C_mul,L,L,coeff_mk,coeff_mk,coeff_mk]
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [act,M,ih]
    ring

theorem action (f : Test) : L q r f = C (f r) + X*L q r (M q f) := by
  ext n
  cases n with
  | zero =>
    rw [L,map_add,coeff_zero_X_mul,coeff_mk,coeff_zero_eq_constantCoeff_apply,
      constantCoeff_C,add_zero]
    rfl
  | succ n =>
    have h : act q f (n+1) = act q (M q f) n := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (M q) ih
    rw [map_add,coeff_succ_C,zero_add,coeff_succ_X_mul,L,L,coeff_mk,coeff_mk,h]

def p (q r : ℚ) : ℕ → Test
  | 0 => ones
  | k+1 => fun t => (t-r*q^k)*p q r k t
def y (q r : ℚ) (k : ℕ) : Test := fun t => t*p q r k t

def d (q : ℚ) (k : ℕ) := q^k-1
def height (q r : ℚ) (k : ℕ) := r*q^k
def oddWeight (q r : ℚ) (k : ℕ) := height q r k * d q (k+1)
def evenWeight (q r : ℚ) (k : ℕ) := (height q r k - 1)*d q k

theorem pstep (t : ℚ) : p q r (k+1) t = (t-r*q^k)*p q r k t := rfl

theorem root : p q r (k+1) r = 0 := by
  induction k with
  | zero => simp [p]
  | succ k ih => rw [pstep,ih,mul_zero]

theorem shifted (t : ℚ) :
    p q r (k+1) (q*t) = q^k*(q*t-r)*p q r k t := by
  induction k with
  | zero => simp [p,ones]
  | succ k ih =>
    rw [pstep,ih,pstep,pow_succ]
    ring

theorem operator :
    M q (p q r (k+1)) =
    fun t => d q (k+2)*y q r (k+1) t + evenWeight q r (k+1)*y q r k t := by
  funext t
  rw [M,shifted]
  simp only [y,p,d,evenWeight,height,pow_succ]
  ring

def U (q r : ℚ) (k : ℕ) := L q r (p q r k)
def Y (q r : ℚ) (k : ℕ) := L q r (y q r k)
def base (q r : ℚ) (k : ℕ) := U q r k - X*(C (d q (k+1))*Y q r k)

theorem first_step : U q r 0 = 1 + X*(C (q-1)*Y q r 0) := by
  have h : M q (p q r 0) = fun t => (q-1)*y q r 0 t + 0*ones t := by
    funext t
    simp only [M,p,ones,y]
    ring
  rw [U,action,h,combine]
  simp [p,ones,Y]

theorem initial : base q r 0 = 1 := by
  rw [base,first_step]
  simp [d]

theorem upper : Y q r k = C (height q r k)*U q r k + U q r (k+1) := by
  have h : y q r k = fun t => height q r k * p q r k t + 1*p q r (k+1) t := by
    funext t
    simp only [y,pstep,height]
    ring
  rw [Y,h,combine,map_one,one_mul]
  rfl

theorem lower : base q r (k+1) = X*(C (evenWeight q r (k+1))*Y q r k) := by
  rw [base,U,action,root,operator,combine,map_zero,zero_add]
  unfold Y
  ring


def level (w : ℚ) (f : S) : S := (1-X*(C w*f))⁻¹

/-- Two layers per step. The remaining tail is one. -/
def fraction (q r : ℚ) : ℕ → ℕ → S
  | 0, _ => 1
  | n+1, k => level (oddWeight q r k)
      (level (evenWeight q r (k+1)) (fraction q r n (k+1)))

theorem transfer (w : ℚ) (f z a : S) (n : ℕ)
    (h : (X:S)^n ∣ (1-X*(C w*f))*z-a) :
    (X:S)^n ∣ z-level w f*a := by
  have t := dvd_mul_of_dvd_right h (level w f)
  have e : level w f * (1-X*(C w*f)) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp)
  rw [mul_sub,←mul_assoc,e,one_mul] at t
  exact t

theorem depth (n : ℕ) :
    (X:S)^(n+1) ∣ U q r k - fraction q r n k * base q r k := by
  induction n generalizing k with
  | zero =>
    rw [fraction,one_mul,base,sub_sub_cancel,pow_one]
    exact dvd_mul_right _ _
  | succ n ih =>
    let tail := fraction q r n (k+1)
    let middle := level (evenWeight q r (k+1)) tail
    have h : (X:S)^(n+1) ∣ Y q r k - middle * (C (height q r k)*U q r k) := by
      apply transfer
      have e : (1-X*(C (evenWeight q r (k+1))*tail))*Y q r k -
          C (height q r k)*U q r k =
          U q r (k+1) - tail * base q r (k+1) := by
        rw [lower]
        linear_combination upper q r k
      rw [e]
      exact ih (k+1)
    rw [fraction]
    apply transfer
    have e : (1-X*(C (oddWeight q r k)*middle))*U q r k-base q r k =
        X * (C (d q (k+1)) * (Y q r k-middle*(C (height q r k)*U q r k))) := by
      rw [base,oddWeight,map_mul]
      ring
    change (X:S)^(n+1+1) ∣ (1-X*(C (oddWeight q r k)*middle))*U q r k-base q r k
    rw [e,pow_succ' X (n+1)]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right h _)

theorem shift_row : U q 1 0 = 1 + X*(C (q-1)*U q q 0) := by
  ext n
  cases n with
  | zero => simp [U,L,p,act,ones]
  | succ n =>
    rw [map_add,coeff_one,coeff_succ_X_mul,coeff_C_mul,U,U,L,L,coeff_mk,coeff_mk]
    simp [act,M,p]

def sequence (A : Type) [Fintype A] [Zero A] : S :=
  PowerSeries.mk fun n => size A n 0

theorem series (A : Type) [Fintype A] [Zero A] :
    sequence A = U (alphabet A) 1 0 := by
  ext n
  rw [sequence,coeff_mk,size_eq,pow_zero,U,p,L,coeff_mk]

theorem bala (A : Type) [Fintype A] [Zero A] (n m : ℕ) (h : n ≤ m) :
    let q := alphabet A
    coeff n (sequence A) = coeff n (fraction q 1 m 0) ∧
    coeff n (sequence A) = coeff n (1+X*(C (q-1)*fraction q q m 0)) := by
  let a := alphabet A
  have e (r : ℚ) : (X:S)^(m+1) ∣ U a r 0 - fraction a r m 0 := by
    have t := depth a r 0 m
    rw [initial,mul_one] at t
    exact t
  rw [series]
  constructor
  · exact sub_eq_zero.mp (by rw [←map_sub]; exact X_pow_dvd_iff.mp (e 1) n (by omega))
  · rw [shift_row]
    have g := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (e a) (C (a-1))) X
    rw [mul_sub,mul_sub] at g
    apply sub_eq_zero.mp
    rw [←map_sub,add_sub_add_left_eq_sub]
    exact X_pow_dvd_iff.mp g n (by omega)

#print axioms splitBoards
#print axioms counting
#print axioms depth
#print axioms bala
end FishburnCF
end
