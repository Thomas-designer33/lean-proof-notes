/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Charlie Neder's state count, OEIS A306640.
  Use the decimation kernel of the periodic word, with output labels
  0,...,n-1 instead of 1,...,n. States are functions, so duplicates
  are identified extensionally. Also prove eventual periodicity in the base.
-/
module
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Function
namespace AffineKernel

def kernel (b n : ℕ) : Set (ℕ → ZMod n) :=
  {f | ∃ e r : ℕ, r<b^e ∧ ∀ t, f t = ((b^e*t+r : ℕ) : ZMod n)}

def states (b n : ℕ) := (kernel b n).ncard

variable {b n : ℕ}

def line (x y : ZMod n) (t : ℕ) := x*t+y

lemma lines {x y z w : ZMod n} (h : line x y=line z w) : x=z ∧ y=w := by
  have e := congrFun h 0
  simp [line] at e
  have t := congrFun h 1
  simp [line,e] at t
  exact ⟨t,e⟩

lemma realize [NeZero n] (e : ℕ) (h : n ≤ b^e) (y : ZMod n) :
    line ((b:ZMod n)^e) y ∈ kernel b n := by
  refine ⟨e,y.val,lt_of_lt_of_le (ZMod.val_lt y) h,?_⟩
  intro t
  simp [line]

lemma transfer [NeZero n] {c : ℕ} (hc : n≤c) (h : (b:ZMod n)=c) :
    kernel b n ⊆ kernel c n := by
  rintro f ⟨e,r,hr,u⟩
  by_cases z : e=0
  · subst e
    exact ⟨0,r,by simpa using hr,by simpa using u⟩
  have v : n≤c^e := le_trans hc (Nat.le_self_pow (by omega) c)
  have l : f=line ((c:ZMod n)^e) r := by
    funext t
    simp [u,line,h]
  rw [l]
  exact realize e v _

theorem periodic [NeZero n] (h : n≤b) : states (b+n) n=states b n := by
  have e : ((b+n:ℕ):ZMod n)=b := by simp
  unfold states
  rw [Set.Subset.antisymm (transfer h e) (transfer (by omega) e.symm)]

def plot (p : Bool × ZMod n) : ℕ → ZMod n :=
  line (if p.1 then -1 else 1) p.2

lemma separated (hn : 3≤n) : Injective (plot (n:=n)) := by
  have ne : (-1 : ZMod n) ≠ 1 := by
    intro e
    have y : ((2:ℕ):ZMod n)=0 := by
      rw [Nat.cast_ofNat,←one_add_one_eq_two]
      conv => lhs;lhs;rw [← e]
      simp
    have := Nat.le_of_dvd (by omega : 0<2) ((ZMod.natCast_eq_zero_iff ..).mp y)
    omega
  rintro ⟨s,x⟩ ⟨t,y⟩ h
  obtain ⟨e,f⟩ := lines h
  dsimp at e f
  subst y
  suffices s=t by rw [this]
  by_contra no
  by_cases u : s=true
  · rw [ite_eq_left u,ite_eq_right (fun w => no (u.trans w.symm))] at e
    exact ne e
  · have v : t=true := by simp_all
    rw [ite_eq_right u,ite_eq_left v] at e
    exact ne e.symm

theorem description (hn : 3≤n) (hb : 2≤b) (large : n≤b^2)
    (h : (b:ZMod n) = -1) : kernel b n = Set.range plot := by
  let _ : NeZero n := ⟨by omega⟩
  apply Set.Subset.antisymm
  · rintro f ⟨e,r,_,u⟩
    have signs (k : ℕ) : (-1:ZMod n)^k=1 ∨ (-1:ZMod n)^k= -1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        rcases ih with g|g <;> simp [g]
    rcases signs e with v|v
    · refine ⟨(false,r),?_⟩
      funext t
      simp [plot,line,u,h,v]
    · refine ⟨(true,r),?_⟩
      funext t
      simp [plot,line,u,h,v]
  · rintro _ ⟨⟨s,y⟩,rfl⟩
    cases s with
    | false => simpa [plot,h] using realize 2 large y
    | true =>
      have g : n≤b^3 := large.trans (Nat.pow_le_pow_right (by omega) (by omega))
      simpa [plot,h,show (-1:ZMod n)^3= -1 by ring] using realize 3 g y

theorem double (hn : 3≤n) (hb : 2≤b) (large : n≤b^2)
    (h : (b:ZMod n) = -1) : states b n=2*n := by
  let _ : NeZero n := ⟨by omega⟩
  rw [states,description hn hb large h,Set.ncard_range_of_injective (separated hn),
      Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool,ZMod.card]

theorem neder (hn : 3≤n) : states (n-1) n=2*n := by
  apply double hn (by omega)
  · have v : 2 ≤ n-1 := by omega
    have := Nat.mul_le_mul_left (n-1) v
    rw [sq]
    omega
  · rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_one,zero_sub]

theorem plus (hn : 2≤n) : states (n+1) n=n := by
  let _ : NeZero n := ⟨by omega⟩
  have e : kernel (n+1) n = Set.range (line (1:ZMod n)) := by
    apply Set.Subset.antisymm
    · rintro f ⟨k,r,_,u⟩
      refine ⟨r,?_⟩
      funext t
      simp [line,u]
    · rintro _ ⟨y,rfl⟩
      simpa using realize (b:=n+1) 1 (by simp) y
  have inj : Injective (line (1:ZMod n)) := fun _ _ h => (lines h).2
  rw [states,e,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,ZMod.card]

#print axioms periodic
#print axioms description
#print axioms double
#print axioms neder
#print axioms plus
end AffineKernel
end
