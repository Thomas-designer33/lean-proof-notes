/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A265826 versus A088353. Finite approximants of the continued
  fraction stabilize in each degree. A comparison of part weights
  locates the first strict inequality and makes it permanent.
-/
module
public import SineBound

@[expose] public section
namespace SineFraction
open SineBound Finset

/-- At level d the possible parts have series
    X^(3d+1) + X^(3d+2) + X^(3d+3) * t(X). -/
def ker (d : ℕ) (t : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i<3*d then 0 else if i<3*d+2 then 1 else t (i-(3*d+2))

def approx : ℕ → ℕ → ℕ → ℕ
  | 0,_ => fun _ => 1
  | r+1,d => seq (ker d (approx r (d+1)))

lemma stable (r s d n : ℕ) (h : n≤r) : approx (r+s) d n=approx r d n := by
  induction r generalizing d n with
  | zero =>
    have z : n=0 := by omega
    subst n
    cases s <;> simp [approx]
  | succ r ih =>
    rw [show r+1+s=r+s+1 by omega,approx,approx]
    apply early _ h
    intro i t
    unfold ker
    rw [ih (d+1) (i-(3*d+2)) (by omega)]

def level (d n : ℕ) := approx n d n

theorem equation (d : ℕ) : level d=seq (ker d (level (d+1))) := by
  funext n
  rw [level,← stable n 1 d n le_rfl,approx]
  apply early _ (le_refl n)
  intro i hi
  unfold ker
  have e (k : ℕ) (h : k≤n) : approx n (d+1) k=level (d+1) k := by
    simpa only [Nat.add_sub_of_le h,level] using stable k (n-k) (d+1) k le_rfl
  rw [e _ (by omega)]

lemma unit (d : ℕ) : level d 0=1 := by rw [equation,start]

lemma empty (d n : ℕ) (h : 0<n) (t : n≤3*d) : level d n=0 := by
  rw [equation,step _ h,conv]
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [ker,ite_eq_left (by omega : i<3*d),zero_mul]

lemma initial (d n : ℕ) (t : n≤2*(3*d)) :
    level d (n+1)=ker d (level (d+1)) n := by
  have h : level d (n+1)=conv (ker d (level (d+1))) (level d) (n+1) := by
    rw [equation d,step _ (by omega : 0<n+1)]
  rw [h,conv,sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,unit,mul_one]
  suffices (∑ i ∈ range n, ker d (level (d+1)) i * level d (n-i))=0 by rw [this,zero_add]
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  by_cases e : i<3*d
  · rw [ker,ite_eq_left e,zero_mul]
  · rw [empty d (n-i) (by omega) (by omega),mul_zero]

def c := ker 0 (level 1)

theorem prefixEq (i : ℕ) (h : i<10) : c i=band i := by
  by_cases u : i<2
  · simp [c,ker,band,u,show i%6<3 by omega]
  have e : c i=level 1 (i-2) := by simp [c,ker,u]
  rw [e]
  by_cases z : i=2
  · subst i
    rw [Nat.sub_self,unit]
    rfl
  obtain ⟨k,hk⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  subst i
  rw [show k+3-2=k+1 by omega,initial 1 k (by omega),ker,band]
  by_cases t : k<5
  · split_ifs <;> omega
  have p : level (1+1) (k-(3*1+2))=if k=5 then 1 else 0 := by
    split
    · rename_i v
      rw [show k-(3*1+2)=0 by omega,unit]
    · exact empty _ _ (by omega) (by omega)
  rw [p]
  split_ifs <;> omega

lemma transfer (n m : ℕ) (h : ker 1 (level 2) (m-1)=1) (p : 0<m) :
    level 1 n≤level 1 (n+m) := by
  have e : level 1 (n+m)=conv (ker 1 (level 2)) (level 1) (n+m) := by
    rw [equation 1,step _ (by omega : 0<n+m)]
  rw [e,conv]
  have u := single_le_sum (f := fun i => ker 1 (level 2) i*level 1 (n+m-1-i))
    (fun _ _ => Nat.zero_le _) (show m-1 ∈ range (n+m) by rw [mem_range];omega)
  rwa [h,one_mul,show n+m-1-(m-1)=n by omega] at u

theorem major (i : ℕ) : band i≤c i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i<10
    · exact (prefixEq i h).symm.le
    have a := ih (i-6) (by omega)
    rw [show band (i-6)=band i by unfold band; rw [show (i-6)%6=i%6 by omega]] at a
    apply a.trans
    have e (j : ℕ) (t : 2≤j) : c j=level 1 (j-2) := by simp [c,ker,show ¬j<2 by omega]
    rw [e _ (by omega),e i (by omega),show i-2=i-6-2+6 by omega]
    exact transfer _ 6 (by simpa [ker] using unit 2) (by omega)

lemma strictWeight : band 10<c 10 := by
  have t : level 1 4≤level 1 8 := transfer 4 4 (by rfl) (by omega)
  have e : level 1 4=1 := initial 1 3 (by omega)
  change 0<level 1 8
  omega

lemma positive (n : ℕ) : 0<B n := by
  induction n with
  | zero => rw [first.1];omega
  | succ n ih =>
    have e : B (n+1)=SineBound.conv band B (n+1) := step _ (by omega)
    rw [e,head,show band 0=1 by rfl,one_mul]
    omega

theorem compare (n : ℕ) : B n≤level 0 n ∧ (B n=level 0 n ↔ n≤10) := by
  rw [equation 0]
  change B n≤seq c n ∧ (B n=seq c n ↔ n≤10)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n≤10
    · have y : B n=seq c n := (early prefixEq h).symm
      exact ⟨y.le,iff_of_true y h⟩
    have t : B n<seq c n := by
      have v : 0<n := by omega
      have e : B n=SineBound.conv band B n := step _ v
      rw [e,step c v,SineBound.conv,SineBound.conv]
      apply sum_lt_sum
      · intro i hi
        have := mem_range.mp hi
        exact Nat.mul_le_mul (major i) (ih _ (by omega)).1
      · refine ⟨10,mem_range.mpr (by omega),?_⟩
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right strictWeight (positive _))
          (Nat.mul_le_mul_left _ (ih _ (by omega)).1)
    exact ⟨t.le,iff_of_false t.ne h⟩

theorem answer (n : ℕ) :
    seq sine n≤level 0 n ∧ (seq sine n=level 0 n ↔ n≤10) := by
  obtain ⟨h,u⟩ := bound n
  obtain ⟨k,v⟩ := compare n
  refine ⟨h.trans k,fun e => v.mp (by omega),fun t => ?_⟩
  exact (u.mpr (by omega)).trans (v.mpr t)

#print axioms stable
#print axioms equation
#print axioms prefixEq
#print axioms major
#print axioms compare
#print axioms answer

end SineFraction
end
