/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A268672. Complete the last binary block at each multiplicity,
  then characterize all indices of deficit two.
-/
module
public import BitDeficit
public import BitCycles
public import Mathlib.Algebra.CharP.Two

@[expose] public section
noncomputable section
namespace FullBlocks
open BitDeficit Polynomial Finset

abbrev D : R := X-C (1:K)

theorem encode (p : R) : ∃ n : ℕ, word n=p := by
  by_cases z : p=0
  · exact ⟨0,by simp [z]⟩
  obtain ⟨n,h⟩ := encode p.divX
  have b := (p.coeff 0).val_lt
  refine ⟨(p.coeff 0).val+2*n,?_⟩
  rw [digit,show ((p.coeff 0).val+2*n)/2=n by omega,h,
    Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,
    ZMod.natCast_self,zero_mul,add_zero,add_comm,X_mul_divX_add]
termination_by p.degree
decreasing_by exact degree_divX_lt z

theorem complete (k q : ℕ) : ∃ x : ℕ, x/2^k=q ∧ D^k ∣ word x := by
  let f := word (q*2^k)
  obtain ⟨x,h⟩ := encode (f-f %ₘ D^k)
  refine ⟨x,?_,by rw [h]; exact (dvd_sub_comm.mp (dvd_modByMonic_sub f (D^k)))⟩
  have r : (f %ₘ D^k).degree < (k : WithBot ℕ) := by
    have a := degree_modByMonic_lt f ((monic_X_sub_C (1:K)).pow k)
    rw [degree_pow,degree_X_sub_C] at a
    simpa [D] using a
  have u : x/2^k=(q*2^k)/2^k := by
    apply BitDeficit.injective
    ext i
    have z : (f %ₘ D^k).coeff (k+i) = 0 := coeff_eq_zero_of_degree_lt
      (r.trans_le (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)))
    rw [coeffWord,coeffWord,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
      ← pow_add,← coeffWord,← coeffWord,h,coeff_sub,z,sub_zero]
  exact u.trans (Nat.mul_div_cancel _ (by positivity))

def Fits (n k : ℕ) := ∃ x : ℕ, x≤n ∧ x/2^k=n/2^k ∧ D^k ∣ word x

lemma early {n k : ℕ} (h : n < 2^k) : Fits n k :=
  ⟨0,Nat.zero_le _,by rw [Nat.zero_div,Nat.div_eq_of_lt h],by simp⟩

theorem saturated (n k : ℕ) (p : 0<k) : #(level n k)=n/2^k ↔ Fits n k := by
  let s := (level n k).image (fun x => x/2^k)
  let t := Icc 1 (n/2^k)
  have cs : #s = #(level n k) := by
    apply card_image_of_injOn
    intro x hx y hy e
    exact uniqueBlock p (divides (mem_filter.mp hx).2) (divides (mem_filter.mp hy).2) e
  have ct : #t = n/2^k := by simp [t]
  have st : s ⊆ t := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨positiveBlock p b,Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp a))⟩
  rw [← cs,← ct]
  constructor
  · intro e
    by_cases b : n < 2^k
    · exact early b
    have l : 1 ≤ n/2^k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using le_of_not_gt b)
    have h : n/2^k ∈ s := (eq_of_subset_of_card_le st e.ge).symm ▸
      (show n/2^k ∈ t from mem_Icc.mpr ⟨l,le_rfl⟩)
    obtain ⟨x,hx,u⟩ := mem_image.mp h
    obtain ⟨a,c⟩ := mem_filter.mp hx
    exact ⟨x,Nat.le_of_lt_succ (mem_range.mp a),u,divides c⟩
  · intro fit
    suffices t ⊆ s from congrArg card (Subset.antisymm st this)
    intro q hq
    obtain ⟨lo,hi⟩ := mem_Icc.mp hq
    have a : ∃ x : ℕ, x≤n ∧ x/2^k=q ∧ D^k ∣ word x := by
      rcases hi.eq_or_lt with rfl|lt
      · exact fit
      obtain ⟨x,b,c⟩ := complete k q
      refine ⟨x,?_,b,c⟩
      exact le_of_not_gt fun ne => (show x/2^k < n/2^k by rwa [b]).not_ge (Nat.div_le_div_right ne.le)
    obtain ⟨x,b,c,d⟩ := a
    have nz : word x ≠ 0 := by
      intro e
      have z := BitDeficit.injective (e.trans empty.symm)
      rw [z,Nat.zero_div] at c
      omega
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,c⟩
    by_contra! u
    exact pow_rootMultiplicity_not_dvd nz 1 ((pow_dvd_pow D (show mult x+1 ≤ k by omega)).trans d)

theorem sharp (n : ℕ) : deficit n=weight n ↔ ∀ k, 0<k → Fits n k := by
  have h := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p:=2) n
  rw [show (2:ℕ)-1=1 by omega,one_mul] at h
  change _ = n-weight n at h
  have b := bound n
  have a : deficit n=weight n ↔ partialSum n=n-weight n := by unfold deficit;omega
  rw [a,layers,← h,sum_eq_sum_iff_of_le (fun i _ => count n (i+1) (Nat.succ_pos _))]
  constructor
  · intro h k hk
    by_cases l : k≤Nat.log 2 n+1
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
      exact (saturated n _ hk).mp (h i (mem_range.mpr (by omega)))
    · exact early ((Nat.lt_pow_succ_log_self (by omega : 1<2) n).trans_le
        (Nat.pow_le_pow_right (by omega) (by omega)))
  · exact fun i j _ => (saturated n (j+1) (Nat.succ_pos _)).mpr (i _ (Nat.succ_pos _))

#print axioms complete
#print axioms sharp

lemma high (a r : ℕ) (hr : r<2^a) : word (2^a+r)=X^a+word r := by
  induction a generalizing r with
  | zero =>
    rw [pow_zero] at hr
    simp only [show r=0 by omega,pow_zero,add_zero]
    rw [digit];simp
  | succ a ih =>
    rw [pow_succ'] at hr ⊢
    rw [digit,digit r,show (2*2^a+r)/2=2^a+r/2 by omega,
      ih _ (by omega),Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,mul_add]
    rw [add_left_comm,pow_succ' X a]

lemma single (a : ℕ) : word (2^a)=X^a := by
  simpa using high a 0 (by positivity)

lemma short {r a : ℕ} (h : r<2^a) : (word r).degree < a := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeffWord,Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by omega) hi)),Nat.cast_zero]

lemma leading {a r : ℕ} (h : r<2^a) (d : D^a ∣ X^a+word r) : X^a+word r=D^a := by
  apply eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C (1:K)).pow a)
    (monic_X_pow_add (short h)) d
  have z : (word r).degree < (X^a:R).degree := by rw [degree_X_pow];exact short h
  rw [natDegree_add_eq_left_of_degree_lt z,natDegree_X_pow,natDegree_pow,natDegree_X_sub_C,mul_one]

lemma frob (s : ℕ) : D^(2^s)=X^(2^s)+1 := by
  rw [D,CharTwo.sub_eq_add,C_1,add_pow_char_pow X 1 2 s,one_pow]

def Dyadic (a : ℕ) := ∃ j : ℕ, a=2^j

lemma topBit {a r b : ℕ} (p : 0<a) (lo : r≤2^b) (hb : 2*b≤a)
    (d : D^a ∣ X^a+word r) : Dyadic a := by
  let s := Nat.log 2 a
  let u := 2^s
  have h₁ : u ≤ a := Nat.pow_log_le_self 2 p.ne'
  have h₂ : a < u*2 := by
    simpa only [u,s,← pow_succ] using Nat.lt_pow_succ_log_self (by omega : 1<2) a
  refine ⟨s,?_⟩
  change a=u
  by_contra ne
  have hu : r < 2^u := lo.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have e := leading (hu.trans_le (Nat.pow_le_pow_right (by omega) h₁)) d
  have z : (D^a).coeff u = 0 := by
    rw [← e,coeff_add,coeff_X_pow,ite_eq_right (by omega),coeff_eq_zero_of_degree_lt (short hu),add_zero]
  have v : (D^(a-u)).coeff u=0 := by
    apply coeff_eq_zero_of_natDegree_lt
    rw [D,natDegree_pow,natDegree_X_sub_C,mul_one]
    omega
  have c : (D^(a-u)).coeff 0=1 := by
    rw [coeff_zero_eq_eval_zero,D,CharTwo.sub_eq_add,eval_pow,eval_add,eval_X,eval_C,zero_add,one_pow]
  have f : D^a=D^u*D^(a-u) := by rw [← pow_add,Nat.add_sub_of_le h₁]
  have fu : D^u=X^u+1 := frob s
  rw [f,fu,add_mul,one_mul,coeff_add,v,coeff_X_pow_mul',ite_eq_left le_rfl,
    Nat.sub_self,c,add_zero] at z
  exact one_ne_zero z

theorem gap {a b : ℕ} (e : b<a) (d : D^b ∣ X^a+X^b) : 2*b≤a := by
  have cop : IsCoprime D (X:R) := ⟨-1,1,by unfold D;rw [C_1];ring⟩
  have t : D^b ∣ X^(a-b)+C 1 := by
    apply (IsCoprime.pow (m:=b) (n:=b) cop).dvd_of_dvd_mul_left
    rwa [mul_add,C_1,mul_one,← pow_add,Nat.add_sub_of_le e.le]
  have u := natDegree_le_of_dvd t (monic_X_pow_add_C (1:K) (by omega : a-b≠0)).ne_zero
  rw [D,natDegree_pow,natDegree_X_sub_C,mul_one,natDegree_X_pow_add_C] at u
  omega

lemma topDiv (t u k : ℕ) (d : 2^k ∣ t) (r : u<2^k) : (t+u)/2^k=t/2^k := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.div_mul_cancel d];omega
  · rw [add_mul,Nat.div_mul_cancel d,one_mul];omega

lemma matchTop {a b : ℕ} (e : b<a) (h : Fits (2^a+2^b) a) :
    ∃ r : ℕ, r≤2^b ∧ D^a ∣ X^a+word r := by
  obtain ⟨x,hx,u,d⟩ := h
  have q : 2^b<(2:ℕ)^a := Nat.pow_lt_pow_right (by omega) e
  rw [topDiv _ _ _ dvd_rfl q,Nat.div_self (by positivity)] at u
  have l : 2^a ≤ x := by
    have j := Nat.div_mul_le_self x (2^a)
    rwa [u,one_mul] at j
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [high a r (by omega)] at d
  exact ⟨r,by omega,d⟩

lemma matchLow {a b : ℕ} (e : b<a) (h : Fits (2^a+2^b) b) : D^b ∣ X^a+X^b := by
  obtain ⟨x,hx,u,d⟩ := h
  have v : 2^b∣(2:ℕ)^a+2^b := dvd_add (pow_dvd_pow _ e.le) dvd_rfl
  have l := Nat.div_mul_le_self x (2^b)
  rw [u,Nat.div_mul_cancel v] at l
  rw [show x=2^a+2^b by omega,high a _ (Nat.pow_lt_pow_right (by omega) e),single] at d
  exact d

lemma oneWord : word 1=1 := by simpa using single 0

theorem pair {a b : ℕ} (e : b<a) : deficit (2^a+2^b)=2 ↔ Dyadic a ∧ (b=0 ∨ Dyadic b) := by
  have hab : 2^b<(2:ℕ)^a := Nat.pow_lt_pow_right (by omega) e
  have hb : 1 ≤ (2:ℕ)^b := Nat.one_le_two_pow
  have w : weight (2^a+2^b)=2 := by
    have one : BitCycles.ones 1=1 := by simp [BitCycles.ones]
    have k : BitCycles.ones (2^b)=1 := by
      simpa [BitCycles.ones] using BitCycles.addBlock b 0 1 (by positivity)
    have u := BitCycles.addBlock a (2^b) 1 hab
    rw [mul_one,add_comm,k,one] at u
    exact u
  have sh := sharp (2^a+2^b)
  rw [w] at sh
  rw [sh]
  constructor
  · intro h
    have db : D^b∣X^a+X^b := by
      by_cases z : b=0
      · simp [z]
      exact matchLow e (h b (by omega))
    obtain ⟨r,l,d⟩ := matchTop e (h a (by omega))
    have u := topBit (by omega : 0<a) l (gap e db) d
    refine ⟨u,?_⟩
    by_cases z : b=0
    · exact Or.inl z
    right
    obtain ⟨s,rfl⟩ := u
    have t := dvd_sub (pow_dvd_pow D e.le) db
    rw [frob,add_sub_add_left_eq_sub,CharTwo.sub_eq_add,add_comm 1] at t
    apply topBit (b:=0) (r:=1) (by omega : 0<b) (by simp) (by omega)
    rwa [oneWord]
  · rintro ⟨⟨s,rfl⟩,h⟩ k hk
    by_cases m : k≤b
    · refine ⟨_,le_rfl,rfl,?_⟩
      rcases h with rfl|⟨t,rfl⟩
      · omega
      have v := dvd_sub (pow_dvd_pow D (m.trans e.le)) (pow_dvd_pow D m)
      rw [frob,frob,add_sub_add_right_eq_sub,CharTwo.sub_eq_add] at v
      rwa [high _ _ hab,single]
    by_cases l : k≤2^s
    · have lo : 2^b<(2:ℕ)^k := Nat.pow_lt_pow_right (by omega) (by omega)
      have c : 2^k∣(2:ℕ)^(2^s) := pow_dvd_pow _ l
      refine ⟨2^(2^s)+1,by omega,?_,?_⟩
      · rw [topDiv _ _ _ c (by omega : 1<2^k),topDiv _ _ _ c lo]
      · rw [high _ 1 (by omega),oneWord,← frob]
        exact pow_dvd_pow D l
    · apply early
      have j : 2^(2^s+1)≤(2:ℕ)^k := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ] at j
      omega

#print axioms pair

lemma peel {n : ℕ} (p : 0<n) :
    ∃ a r : ℕ, n=2^a+r ∧ r<2^a ∧ weight n=weight r+1 := by
  let a := Nat.log 2 n
  have h : 2^a ≤ n := Nat.pow_log_le_self 2 p.ne'
  have t : n<2^a*2 := by simpa only [a,← pow_succ] using Nat.lt_pow_succ_log_self (by omega : 1<2) n
  let r := n-2^a
  have u : n=2^a+r := by unfold r;omega
  have b : r<2^a := by omega
  refine ⟨a,r,u,b,?_⟩
  have v := BitCycles.addBlock a r 1 b
  rw [mul_one,add_comm,← u,show BitCycles.ones 1=1 by simp [BitCycles.ones]] at v
  exact v

theorem powerBound (a : ℕ) : a+1 ≤ deficit (2^a) := by
  have h : 1≤(2:ℕ)^a := Nat.one_le_two_pow
  have v : mult (2^a)=0 := by
    apply rootMultiplicity_eq_zero
    simp [IsRoot,single]
  let r := 2^a-1
  have w : weight r=a := by
    have e := BitCycles.complement a r 0 (by unfold r;omega)
    simpa [weight,BitCycles.ones] using e
  have e : partialSum (2^a)=partialSum r := by
    unfold partialSum
    rw [sum_range_succ _ (2^a),v,add_zero,show r+1=2^a by unfold r;omega]
  have g := bound r
  unfold deficit
  unfold r at *
  omega

theorem exactlyTwo (n : ℕ) : deficit n=2 ↔
    n=2 ∨ ∃ a b : ℕ, b<a ∧ n=2^a+2^b ∧ Dyadic a ∧ (b=0 ∨ Dyadic b) := by
  constructor
  · intro h
    have b := bound n
    have l : 2≤n := by unfold deficit at h;omega
    have j : weight n≤2 := by unfold deficit at h;omega
    obtain ⟨a,r,e,t,w⟩ := peel (by omega : 0<n)
    by_cases z : r=0
    · rw [z,add_zero] at e
      have g := powerBound a
      rw [← e] at g
      have u : a=1 := by
        by_contra ne
        rw [show a=0 by omega,pow_zero] at e
        omega
      left
      rwa [u,pow_one] at e
    obtain ⟨c,s,d,_,v⟩ := peel (by omega : 0<r)
    have q : s=0 := by
      by_contra ne
      have y := weightPos (n:=s) (by omega)
      omega
    rw [q,add_zero] at d
    rw [d] at e t
    have k : c<a := by
      by_contra! g
      exact t.not_ge (Nat.pow_le_pow_right (by omega) g)
    rw [e] at h
    exact Or.inr ⟨a,c,k,e,(pair k).mp h⟩
  · rintro (rfl|⟨a,b,t,rfl,u,v⟩)
    · have p := positive (n:=2) (by omega)
      have e := (onlyOne 2).not.mpr (by omega)
      unfold deficit at *
      omega
    exact (pair t).mpr ⟨u,v⟩

#print axioms powerBound
#print axioms exactlyTwo

end FullBlocks
end
