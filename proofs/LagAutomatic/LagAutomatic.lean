/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The error in the fixed-lag problem is 2-automatic.
  Keep prefix ranks modulo d+2 and a finite band of possible values.
-/
module
public import GapAutomatic
public import LagBalance
public import Mathlib.Data.Fintype.Option

@[expose] public section
namespace Gaps
open Finset Form
noncomputable section
namespace Lag

/-- Most significant bit first. Zero has output zero, also on the empty word. -/
def BinaryAutomatic (u : ℕ → ℕ) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (init : Q) (step : Q → Fin 2 → Q) (out : Q → ℕ),
    ∀ w : List (Fin 2),
      out (w.foldl step init) = u (w.foldl (fun n b => 2*n+b.val) 0)

variable {d p q x y t i j : ℕ} {a : Stream}

theorem base_two (hd : 1 ≤ d) : (rule d hd).base = 2 := by
  rw [Form.base,rule_sum]
  rfl

/-- Split a sum into its even and odd positions. -/
theorem evens_odds (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range (2*n), f i) =
      (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ]
    omega

theorem add_mod {m x' y' : ℕ} (l : x%m=x'%m) (r : y%m=y'%m) :
    (x+y)%m=(x'+y')%m := by
  rw [Nat.add_mod x y,Nat.add_mod x' y',l,r]

theorem same_remainder {m : ℕ} (e : p%m=q%m) (l : p < q+m) (r : q < p+m) :
    p=q := by
  have a := Nat.mod_add_div p m
  have b := Nat.mod_add_div q m
  rcases Nat.lt_trichotomy (p/m) (q/m) with lt | eq | gt
  · have t := Nat.mul_le_mul_left m (show p/m+1 ≤ q/m from lt)
    rw [Nat.mul_add,Nat.mul_one] at t
    omega
  · rw [eq] at a; omega
  · have t := Nat.mul_le_mul_left m (show q/m+1 ≤ p/m from gt)
    rw [Nat.mul_add,Nat.mul_one] at t
    omega

/- A lift of the membership machine. For any function on its finite
    states, the sum of that function before x is kept modulo d+2. -/
namespace Run

variable (h : Run d a)

abbrev Q := (rule d h.hd).State a
abbrev M (d : ℕ) := d+2
abbrev Weight := h.Q → Fin (M d)
abbrev Lift := h.Q × (h.Weight → Fin (M d))

def color (x : ℕ) : h.Q := (rule d h.hd).state a x

def arrow (b : Fin 2) (s : h.Q) : h.Q :=
  (rule d h.hd).step a s ⟨b.val,by rw [base_two]; exact b.isLt⟩

theorem color_next (x : ℕ) (b : Fin 2) :
    h.color (2*x+b.val) = h.arrow b (h.color x) := by
  unfold arrow color
  rw [h.good.transition]
  congr 1
  change 2*x+b.val = (rule d h.hd).base*x+b.val
  rw [base_two]

def count (x : ℕ) (f : h.Weight) : ℕ :=
  ∑ i ∈ range x, (f (h.color i)).val

def lift (x : ℕ) : h.Lift :=
  (h.color x, fun f => ⟨h.count x f % M d,Nat.mod_lt _ (by unfold M; omega)⟩)

theorem count_double (x : ℕ) (f : h.Weight) :
    h.count (2*x) f = h.count x (f ∘ h.arrow 0) + h.count x (f ∘ h.arrow 1) := by
  unfold count
  rw [evens_odds]
  have e (i : ℕ) : h.color (2*i) = h.arrow 0 (h.color i) := h.color_next i 0
  have o (i : ℕ) : h.color (2*i+1) = h.arrow 1 (h.color i) := h.color_next i 1
  simp only [e,o,Function.comp_apply]

theorem lift_next (eq : h.lift x = h.lift y) (b : Fin 2) :
    h.lift (2*x+b.val) = h.lift (2*y+b.val) := by
  have states : h.color x = h.color y := congrArg Prod.fst eq
  have cnt (f : h.Weight) : h.count x f % M d = h.count y f % M d :=
    congrArg Fin.val (congrFun (congrArg Prod.snd eq) f)
  apply Prod.ext
  · change h.color (2*x+b.val) = h.color (2*y+b.val)
    rw [h.color_next,h.color_next,states]
  · funext f
    apply Fin.ext
    change h.count (2*x+b.val) f % M d = h.count (2*y+b.val) f % M d
    have same : h.count (2*x) f % M d = h.count (2*y) f % M d := by
      rw [h.count_double,h.count_double]
      exact add_mod (cnt _) (cnt _)
    have tail (n : ℕ) : h.count (2*n+b.val) f =
        h.count (2*n) f + ∑ j ∈ range b.val, (f (h.color (2*n+j))).val := by
      rw [count,count,sum_range_add]
    rw [tail,tail]
    apply add_mod same
    congr 1
    apply sum_congr rfl
    intro j hj
    have small := mem_range.mp hj
    let t : Fin 2 := ⟨j,lt_trans small b.isLt⟩
    change (f (h.color (2*x+t.val))).val = (f (h.color (2*y+t.val))).val
    rw [h.color_next,h.color_next,states]

def indicator : h.Weight := fun s =>
  if (rule d h.hd).read a s then ⟨1,by unfold M; omega⟩ else ⟨0,by unfold M; omega⟩

theorem color_term (x : ℕ) :
    (rule d h.hd).read a (h.color x) = true ↔ ∃ i : ℕ, 1 ≤ i ∧ a i=x := by
  rw [color,Form.read_state]
  simp [Term]

theorem rank (n : ℕ) : h.count (a n+1) h.indicator = n := by
  classical
  have sub : (range (a n+1)).filter (fun x => (rule d h.hd).read a (h.color x) = true) =
      (Icc 1 n).image a := by
    ext x
    rw [mem_filter,mem_range,h.color_term,mem_image]
    constructor
    · rintro ⟨lo,i,ii,rfl⟩
      have le : i ≤ n := by
        by_contra fail
        have := h.inc (show n < i by omega)
        omega
      exact ⟨i,mem_Icc.mpr ⟨ii,le⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨ii,le⟩ := mem_Icc.mp hi
      have := h.inc.monotone le
      exact ⟨by omega,i,ii,rfl⟩
  have e (x : ℕ) : (h.indicator (h.color x)).val =
      if (rule d h.hd).read a (h.color x) = true then 1 else 0 := by
    unfold indicator
    split <;> rfl
  unfold count
  simp_rw [e]
  rw [← sum_filter,sub,sum_const,card_image_of_injective _ h.inc.injective,Nat.card_Icc]
  simp

theorem lift_term (eq : h.lift (a p) = h.lift y) (pos : 1 ≤ p) :
    ∃ j, 1 ≤ j ∧ a j=y ∧ j%M d=p%M d := by
  have states : h.color (a p) = h.color y := congrArg Prod.fst eq
  have t := (h.color_term (a p)).mpr ⟨p,pos,rfl⟩
  rw [states,h.color_term] at t
  obtain ⟨j,jp,rfl⟩ := t
  have e : h.count (a p) h.indicator % M d = h.count (a j) h.indicator % M d :=
    congrArg Fin.val (congrFun (congrArg Prod.snd eq) h.indicator)
  have ranks : h.count (a p+1) h.indicator % M d = h.count (a j+1) h.indicator % M d := by
    rw [count,count,sum_range_succ,sum_range_succ,states]
    exact add_mod e rfl
  rw [h.rank,h.rank] at ranks
  exact ⟨j,jp,rfl,ranks.symm⟩

/- Extend to negative inputs with a single blank state. -/
def extColor (z : ℤ) : Option h.Lift :=
  if z < 0 then none else some (h.lift z.toNat)

theorem ext_next {u v b : ℤ} (eq : h.extColor u = h.extColor v) (l : 0 ≤ b) (r : b < 2) :
    h.extColor (2*u+b) = h.extColor (2*v+b) := by
  unfold extColor at *
  by_cases up : u < 0
  · have vp : v < 0 := by
      by_contra bad
      rw [ite_eq_left up,ite_eq_right bad] at eq
      contradiction
    rw [ite_eq_left (by omega : 2*u+b < 0),ite_eq_left (by omega : 2*v+b < 0)]
  · have vp : ¬ v < 0 := by
      intro bad
      rw [ite_eq_right up,ite_eq_left bad] at eq
      contradiction
    rw [ite_eq_right up,ite_eq_right vp] at eq
    rw [ite_eq_right (by omega : ¬ 2*u+b < 0),ite_eq_right (by omega : ¬ 2*v+b < 0)]
    have step := h.lift_next (Option.some.inj eq) ⟨b.toNat,by omega⟩
    rw [show (2*u+b).toNat=2*u.toNat+b.toNat by omega,
        show (2*v+b).toNat=2*v.toNat+b.toNat by omega]
    exact congrArg some step

abbrev R (d : ℕ) := d+3
abbrev Slots (d : ℕ) := Fin (2*R d+1)

def atOffset (p : ℕ) (t : ℤ) := ((3:ℤ)*p + t)/2
def band (p : ℕ) (i : Slots d) : Option h.Lift :=
  h.extColor (atOffset p ((i.val:ℤ) - R d))

abbrev Code := Bool × Fin 2 × Fin (M d) × (Slots d → Option h.Lift)

def code (p : ℕ) : h.Code :=
  (decide (p=0),⟨p%2,by omega⟩,⟨p % M d,Nat.mod_lt _ (by unfold M; omega)⟩,h.band p)

theorem band_match (eq : h.code p = h.code q) {t : ℤ} (l : -(R d:ℤ) ≤ t) (r : t ≤ R d) :
    h.extColor (atOffset p t) = h.extColor (atOffset q t) := by
  have e : h.band p = h.band q := congrArg (fun s => s.2.2.2) eq
  have g := congrFun e (⟨(t+R d).toNat,by omega⟩ : Slots d)
  change h.extColor (atOffset p (((t+R d).toNat:ℤ) - R d)) =
    h.extColor (atOffset q (((t+R d).toNat:ℤ) - R d)) at g
  rwa [show ((t+R d).toNat:ℤ) - R d = t by omega] at g

/-- Halve the translated offset. The parity of the prefix supplies
    the one remaining bit to be read by the lifted machine. -/
theorem band_next (eq : h.code p = h.code q) (b : Fin 2) :
    h.band (2*p+b.val) = h.band (2*q+b.val) := by
  have parity : p%2=q%2 := congrArg (fun s => s.2.1.val) eq
  funext i
  let t : ℤ := (i.val:ℤ)-R d
  let u : ℤ := (3*b.val+t)/2
  let z : ℤ := (3*p+u)%2
  have ib := i.isLt
  have bb := b.isLt
  have lo : -(R d:ℤ) ≤ u := by unfold u t R; unfold R at ib; omega
  have hi : u ≤ (R d:ℤ) := by unfold u t R; unfold R at ib; omega
  have eq' := h.ext_next (b := z) (h.band_match eq lo hi)
    (by unfold z; omega) (by unfold z; omega)
  have pl : atOffset (2*p+b.val) t = 2*atOffset p u+z := by
    unfold atOffset z u
    omega
  have qr : atOffset (2*q+b.val) t = 2*atOffset q u+z := by
    unfold atOffset z u
    omega
  change h.extColor (atOffset (2*p+b.val) t) = h.extColor (atOffset (2*q+b.val) t)
  rwa [pl,qr]

theorem code_next (eq : h.code p = h.code q) (b : Fin 2) :
    h.code (2*p+b.val) = h.code (2*q+b.val) := by
  have z : decide (p=0) = decide (q=0) := congrArg Prod.fst eq
  have r : p%M d=q%M d := congrArg (fun s => s.2.2.1.val) eq
  refine Prod.ext ?_ (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (h.band_next eq b)))
  · change decide (2*p+b.val=0) = decide (2*q+b.val=0)
    simp [z]
  · change (2*p+b.val)%2=(2*q+b.val)%2
    omega
  · change (2*p+b.val)%M d=(2*q+b.val)%M d
    rw [two_mul,two_mul]
    exact add_mod (add_mod r r) rfl


include h in
/-- A selected value in the narrow candidate band is uniquely identified
    by its rank modulo d+2. -/
theorem pin (qp : 1 ≤ q) (r : j % M d = q % M d)
    {e : ℕ} (small : e ≤ d/2) (value : a j+e = (3*q-1)/2) : j=q := by
  obtain ⟨baseline,bound⟩ := h.error qp
  by_cases le : j ≤ q
  · have := h.good.spacing le
    exact same_remainder r (by unfold M; omega) (by unfold M; omega)
  · have := h.good.spacing (show q ≤ j by omega)
    exact same_remainder r (by unfold M; omega) (by unfold M; omega)

theorem code_output (eq : h.code p = h.code q) : delta a p = delta a q := by
  have z : decide (p=0) = decide (q=0) := congrArg Prod.fst eq
  have zero : p=0 ↔ q=0 := by simpa using z
  by_cases pz : p = 0
  · rw [zero.mp pz,pz]
  have pp : 1 ≤ p := by omega
  have qp : 1 ≤ q := by omega
  obtain ⟨ev,small⟩ := h.error pp
  let t : ℤ := -1-2*(delta a p:ℤ)
  have lo : -(R d:ℤ) ≤ t := by unfold t R; omega
  have hi : t ≤ (R d:ℤ) := by unfold t R; omega
  have match' := h.band_match eq lo hi
  have id : atOffset p t = (a p:ℤ) := by unfold atOffset t; omega
  rw [id,extColor,extColor,ite_eq_right (by omega : ¬ (a p:ℤ)<0),Int.toNat_natCast] at match'
  have pos : 0 ≤ atOffset q t := by
    by_contra fail
    rw [ite_eq_left (by omega : atOffset q t < 0)] at match'
    contradiction
  rw [ite_eq_right (by omega : ¬ atOffset q t < 0)] at match'
  obtain ⟨j,_,val,r⟩ := h.lift_term (Option.some.inj match') pp
  have rem : p % M d = q % M d := congrArg (fun s => s.2.2.1.val) eq
  have value : a j+delta a p = (3*q-1)/2 := by
    unfold atOffset t at pos val
    omega
  have je := h.pin qp (r.trans rem) small value
  have := (h.error qp).1
  rw [je] at value
  omega

open Classical in
def index (s : h.Code) : ℕ := if e : ∃ p, h.code p=s then choose e else 0

def advance (s : h.Code) (b : Fin 2) := h.code (2*h.index s + b.val)
def output (s : h.Code) := delta a (h.index s)

theorem index_spec (p : ℕ) : h.code (h.index (h.code p)) = h.code p := by
  have ex : ∃ q, h.code q=h.code p := ⟨p,rfl⟩
  rw [index,dite_eq_left ex]
  exact Classical.choose_spec ex

theorem advance_code (p : ℕ) (b : Fin 2) :
    h.advance (h.code p) b = h.code (2*p+b.val) :=
  h.code_next (h.index_spec p) b

theorem read_all (p : ℕ) (w : List (Fin 2)) :
    w.foldl h.advance (h.code p) =
      h.code (w.foldl (fun n b => 2*n+b.val) p) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => rw [List.foldl_cons,List.foldl_cons,h.advance_code,ih]

include h in
theorem automatic : BinaryAutomatic (delta a) := by
  classical
  refine ⟨h.Code,inferInstance,h.code 0,h.advance,h.output,?_⟩
  intro w
  rw [h.read_all,output]
  exact h.code_output (h.index_spec _)

end Run

/-- Full fixed-lag statement, with term indices starting at one.
    The automatic sequence uses the harmless extension delta(0) = 0. -/
theorem family (d : ℕ) (hd : 1 ≤ d) :
    let a := (rule d hd).generate
    BinaryAutomatic (delta a) ∧
    (∀ n, 1 ≤ n → a n + delta a n = (3*n-1)/2 ∧ delta a n ≤ d/2) ∧
    delta a (d+1) = d/2 :=
  ⟨(infinite d hd).automatic,(all_lags d hd).2⟩

end Lag

#print axioms Lag.Run.rank
#print axioms Lag.Run.lift_next
#print axioms Lag.Run.code_next
#print axioms Lag.Run.code_output
#print axioms Lag.Run.read_all
#print axioms Lag.Run.automatic
#print axioms Lag.family

end
end Gaps
