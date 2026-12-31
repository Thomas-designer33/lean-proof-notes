/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A parity criterion for exact and eventual half-density blocks.
  Application to descending Chebyshev coefficients of degree 4k.
  Hoang Xuan Thanh, Volume I, version 2.1, Chapter 6, Questions 2 and 6.
-/
module
public import ResiduePivot
public import Mathlib.RingTheory.Polynomial.Chebyshev

@[expose] public section
namespace HalfBlock
open Finset
open Pivot (Form)
open Forward (Stream gap)
noncomputable section
variable {c : Form} {a b : Stream} {L n m i j k u d r q : ℕ}

def terms (L n : ℕ) := n+1+L*(n/L)
def moment (c : Form) : ℤ := ∑ i ∈ range c.W, c.w i*((i:ℤ)+1)
def tail (c : Form) (u : ℕ) : ℤ :=
  ∑ i ∈ range c.W, if u ≤ i then c.w i else 0
def Paired (c : Form) := ∀ i < c.W, (2:ℤ) ∣ c.w i

/-- Eventual agreement allows shifts of both the index and the value. -/
def Eventually (a : Stream) (L : ℕ) :=
  ∃ n x, ∀ i, a (n+i)=x+terms L i

structure Shape (c : Form) (L : ℕ) : Prop where
  last : c.t=1
  width : c.W ≤ L
  dist : moment c = (L:ℤ)

theorem Shape.pos (s : Shape c L) : 0 < L := c.W_pos.trans_le s.width

theorem inc (L : ℕ) : StrictMono (terms L) := by
  intro i j lt
  have : L*(i/L) ≤ L*(j/L) := Nat.mul_le_mul_left L (Nat.div_le_div_right lt.le)
  unfold terms
  omega

theorem line (L n : ℕ) : terms L n = 2*L*(n/L)+n%L+1 := by
  have := Nat.mod_add_div n L
  rw [terms,Nat.mul_assoc]
  omega

theorem at_row (pos : 0 < L) (q : ℕ) (lt : u < L) :
    terms L (L*q+u)=2*L*q+u+1 := by
  rw [terms,Nat.add_comm (L*q),Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt]
  ring

theorem adds (L n : ℕ) : terms L n + gap (terms L) n=terms L (n+1) :=
  Nat.add_sub_of_le (inc L (Nat.lt_succ_self n)).le

theorem locate (pos : 0 < L) (lo : L*q ≤ n) (hi : n < L*q+L) : n/L=q := by
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,Nat.mul_comm q L]
    exact hi
  · rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
    exact lo

theorem divided (pos : 0 < L) (within : i < L) (past : i < n) :
    (n-(i+1))/L+ (if n%L ≤ i then 1 else 0) = n/L := by
  have h := Nat.mod_add_div n L
  have ru := Nat.mod_lt n pos
  split
  next le =>
    have one : 1 ≤ n/L := by
      apply Nat.div_pos _ pos
      by_contra! no
      rw [Nat.mod_eq_of_lt no] at le
      omega
    have shift : L*(n/L-1)+L=L*(n/L) := by
      rw [← Nat.mul_add_one,Nat.sub_add_cancel one]
    have div : (n-(i+1))/L=n/L-1 := by
      exact locate pos (by omega) (by omega)
    omega
  next gt =>
    rw [Nat.add_zero]
    exact locate pos (by omega) (by omega)

theorem behind (pos : 0 < L) (within : i < L) (past : i < n) :
    (terms L (n-(i+1)):ℤ) - terms L n =
      -((i:ℤ)+1) - L*(if n%L ≤ i then 1 else 0 : ℤ) := by
  have eq := congrArg (fun x => L*x) (divided pos within past)
  rw [Nat.mul_add] at eq
  unfold terms
  by_cases le : n%L ≤ i
  · rw [ite_eq_left le,Nat.mul_one] at eq
    rw [ite_eq_left le,mul_one]
    omega
  · rw [ite_eq_right le,Nat.mul_zero] at eq
    rw [ite_eq_right le,mul_zero]
    omega

theorem Shape.formula (s : Shape c L) {x : ℕ} (grow : StrictMono a)
    (pattern : ∀ i, a (m+i)=x+terms L i) (enough : c.r ≤ n) :
    c.old a (m+n) = (x:ℤ)+terms L (n+1)-L*(1+tail c ((n+1)%L)) := by
  have add : (a (m+n):ℤ)+gap a (m+n)=a (m+(n+1)) := by
    have t : a (m+n)+gap a (m+n)=a (m+n+1) :=
      Nat.add_sub_of_le (grow (Nat.lt_succ_self _)).le
    rw [← Nat.add_assoc,← t,Nat.cast_add]
  have h := c.centered a (m+n) (gap a (m+n)) (a (m+(n+1)))
  rw [add,sub_self,mul_zero,zero_add] at h
  have f : c.old a (m+n)-(a (m+(n+1)):ℤ) =
      -moment c - L*tail c ((n+1)%L) := by
    rw [Form.old,h,moment,tail,Finset.mul_sum,← sum_neg_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    have ip : i < n+1 := by omega
    have eq := behind s.pos (lt.trans_le s.width) ip
    rw [show m+n-i=m+(n+1-(i+1)) by omega,pattern,pattern,Nat.cast_add,Nat.cast_add,
      add_sub_add_left_eq_sub,eq]
    split <;> ring
  rw [pattern,Nat.cast_add,s.dist] at f
  linarith

theorem Shape.mark (s : Shape c L) (n : ℕ) (enough : c.r ≤ n) :
    c.old (terms L) n = (terms L (n+1):ℤ)-L*(1+tail c ((n+1)%L)) := by
  simpa using s.formula (m:=0) (x:=0) (inc L) (fun _ => by simp) enough

theorem Paired.tail_even (e : Paired c) (u : ℕ) : (2:ℤ) ∣ tail c u := by
  apply dvd_sum
  intro i hi
  split
  · exact e i (mem_range.mp hi)
  · exact dvd_zero _

theorem tail_zero (le : c.W ≤ u) : tail c u = 0 := by
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  exact ite_eq_right (by omega)

theorem tail_step (lt : u < c.W) : tail c u = c.w u + tail c (u+1) := by
  have one : c.w u = ∑ i ∈ range c.W, if i=u then c.w i else 0 := by
    simp [lt]
  unfold tail
  rw [one,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases eq : i=u
  · subst i; simp
  rw [ite_eq_right eq,zero_add]
  split <;> split <;> first | rfl | omega


theorem Shape.misses (s : Shape c L) (e : Paired c) (enough : c.r ≤ n) (i : ℕ) :
    c.old (terms L) n ≠ (terms L i:ℤ) := by
  obtain ⟨z,ez⟩ := e.tail_even ((n+1)%L)
  rw [s.mark n enough,ez,line,line L i]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  intro eq
  let f := 2*((↑((n+1)/L):ℤ)-↑(i/L)-z)-1
  have h : (L:ℤ)*f=(↑(i%L):ℤ)-↑((n+1)%L) := by unfold f; linarith
  have := Nat.mod_lt (n+1) s.pos
  have := Nat.mod_lt i s.pos
  have nz : f ≠ 0 := by unfold f; omega
  rcases lt_or_gt_of_ne nz with lo | hi
  · have := mul_le_mul_of_nonneg_left (show f ≤ -1 by omega) (Int.natCast_nonneg L)
    rw [mul_neg_one] at this
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ f by omega) (Int.natCast_nonneg L)
    rw [mul_one] at this
    omega

theorem Shape.accepts (s : Shape c L) (e : Paired c) (n : ℕ) :
    c.Allowed (terms L) n (gap (terms L) n) := by
  have eq : (terms L n:ℤ) + gap (terms L) n = (terms L (n+1):ℤ) := by
    exact_mod_cast adds L n
  refine ⟨Nat.sub_pos_of_lt (inc L (Nat.lt_succ_self n)),fun enough => ⟨?_,?_,?_⟩⟩
  · rintro ⟨j,hj,_,hit⟩
    exact s.misses e hj (n+1) (hit.trans eq)
  · rw [eq]
    exact s.misses e enough (n+1)
  · exact fun i _ => s.misses e enough i


theorem gap_row (pos : 0 < L) (q : ℕ) (lt : u < L) :
    gap (terms L) (L*q+u) = if u+1=L then L+1 else 1 := by
  have add := adds L (L*q+u)
  rw [at_row pos q lt] at add
  split
  next eq =>
    rw [Nat.add_assoc (L*q),eq,← Nat.mul_add_one L q,show L*(q+1)=L*(q+1)+0 by omega,
      at_row pos _ pos,Nat.mul_add,Nat.mul_one] at add
    omega
  next ne =>
    rw [Nat.add_assoc (L*q),at_row pos q (show u+1 < L by omega)] at add
    omega

theorem Shape.zero (s : Shape c L) : tail c 0 = 0 := by
  have t := c.total
  rw [s.last] at t
  simp only [tail,Nat.zero_le,↓reduceIte,Form.W]
  omega

/-- At the end of a block each of the L intervening trials
    produces an old term, in order. -/
theorem Shape.reject (s : Shape c L) (q : ℕ) (endrow : u+1=L)
    (pos : 0 < d) (small : d ≤ L) :
    c.value (terms L) (L*q+u) d = (terms L (L*q+(d-1)):ℤ) := by
  have bound := s.width
  have enough : c.r ≤ L*q+u := by unfold Form.W at bound; omega
  have eq := s.mark _ enough
  have nxt : L*q+u+1 = L*(q+1) := by rw [Nat.add_assoc,endrow,Nat.mul_add_one]
  have nextVal : terms L (L*(q+1))=2*L*(q+1)+1 := by simpa using at_row s.pos (q+1) s.pos
  have r : L*(q+1)%L=0 := by simp
  rw [nxt,r,s.zero,nextVal,Form.old,Form.linear,s.last,gap_row s.pos q (by omega),
    ite_eq_left endrow] at eq
  rw [Form.linear,s.last,at_row s.pos q (by omega : d-1 < L)]
  rw [Nat.mul_add,Nat.mul_one] at eq
  simp only [one_mul,add_zero,mul_one] at eq ⊢
  omega

theorem Shape.least (s : Shape c L) (n d : ℕ) (ok : c.Allowed (terms L) n d) :
    gap (terms L) n ≤ d := by
  have pos := ok.1
  let q := n/L
  let u := n%L
  have eq : L*q+u=n := (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  have lt : u < L := Nat.mod_lt n s.pos
  rw [← eq,gap_row s.pos q lt]
  split
  next endrow =>
    by_contra! small
    have bound := s.width
    have enough : c.r ≤ n := by unfold Form.W at bound; omega
    apply (ok.2 enough).2.2 (L*q+(d-1)) (by omega)
    rw [← eq]
    exact s.reject q endrow pos (by omega)
  next => omega

theorem Shape.run (s : Shape c L) (e : Paired c) : c.Run (terms L) :=
  ⟨by simp [terms],inc L,s.accepts e,s.least⟩

theorem unique (ha : c.Run a) (hb : c.Run b) : a=b := by
  have prefix_eq (n : ℕ) : ∀ i ≤ n, a i=b i := by
    induction n with
    | zero =>
      intro i le
      rw [show i=0 by omega,ha.start,hb.start]
    | succ n ih =>
      have same : Form.past a n=Form.past b n := by
        funext i
        unfold Form.past
        split
        · exact ih i (by assumption)
        · rfl
      have iff (d : ℕ) : c.Allowed a n d ↔ c.Allowed b n d := by
        rw [← Form.past_allowed, same, Form.past_allowed]
      have v := ha.least n _ ((iff _).mpr (hb.accepts n))
      have w := hb.least n _ ((iff _).mp (ha.accepts n))
      intro i le
      by_cases prev : i ≤ n
      · exact ih i prev
      rw [show i=n+1 by omega,← ha.add,← hb.add,ih n le_rfl,Nat.le_antisymm v w]
  exact funext fun n => prefix_eq n n le_rfl


/- If some tail is odd, the forbidden value is a whole number of
   rows from a term in the same column, even arbitrarily far out. -/
theorem Shape.even_if_eventual (s : Shape c L) (run : c.Run a) (event : Eventually a L)
    (u : ℕ) : (2:ℤ) ∣ tail c u := by
  by_cases many : c.W ≤ u
  · rw [tail_zero many]; exact dvd_zero _
  have lt : u < L := (Nat.lt_of_not_ge many).trans_le s.width
  obtain ⟨m,x,pattern⟩ := event
  by_contra bad
  have odd : ∃ z : ℤ, 1+tail c u=2*z := by
    exact ⟨(1+tail c u)/2,by omega⟩
  obtain ⟨z,ez⟩ := odd
  let q := z.toNat+1
  let p := (-z).toNat+1
  have diff : (q:ℤ)=p+z := by unfold q p; omega
  let n := L*q+u-1
  have big := Nat.le_mul_of_pos_right L (show 0 < q by unfold q; omega)
  have w : c.r+1 ≤ L := s.width
  have en : c.r ≤ n := by unfold n; omega
  have endpt : n+1=L*q+u := by unfold n; omega
  have rem : (L*q+u)%L=u := by rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  have eq := s.formula (m:=m) run.inc pattern en
  rw [endpt,rem,ez,at_row s.pos q lt] at eq
  apply run.disjoint (j:=m+n) (by omega)
  refine ⟨m+(L*p+u),?_⟩
  rw [eq,pattern,at_row s.pos p lt]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,diff]
  ring

theorem Shape.necessary (s : Shape c L) (run : c.Run a) (event : Eventually a L) :
    Paired c := by
  intro i hi
  have e := s.even_if_eventual run event
  have h := e i
  rw [tail_step hi] at h
  have := e (i+1)
  omega

theorem criterion (s : Shape c L) :
    ((∃ a, c.Run a ∧ Eventually a L) ↔ Paired c) ∧
    (Paired c ↔ c.Run (terms L)) ∧
    (Paired c → ∀ a, c.Run a → a = terms L) := by
  have whole : Eventually (terms L) L := ⟨0,0,by simp⟩
  exact ⟨⟨fun ⟨_,h,e⟩ => s.necessary h e,fun e => ⟨_,s.run e,whole⟩⟩,
    ⟨s.run,fun h => s.necessary h whole⟩,fun e _ h => unique h (s.run e)⟩


theorem membership (pos : 0 < L) (n : ℕ) :
    (∃ i, terms L i=n+1) ↔ n%(2*L)<L := by
  constructor
  · rintro ⟨i,eq⟩
    rw [line] at eq
    have lt := Nat.mod_lt i pos
    have e : n=2*L*(i/L)+i%L := by omega
    rw [e,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : i%L<2*L)]
    exact lt
  · intro lt
    refine ⟨L*(n/(2*L))+n%(2*L),?_⟩
    rw [at_row pos _ lt,Nat.add_comm (2*L*(n/(2*L))),Nat.mod_add_div]

theorem shift (pos : 0 < L) (n : ℕ) : terms L (n+L)=terms L n+2*L := by
  rw [terms,terms,Nat.add_div_right _ pos]
  ring

theorem primitive (pos : 0 < L) (p : ℕ) (hp : 0 < p)
    (h : ∀ n, gap (terms L) (n+p)=gap (terms L) n) : L ≤ p := by
  by_contra! lt
  have first : gap (terms L) (L-1) = L+1 := by
    simpa [Nat.sub_add_cancel pos] using gap_row pos 0 (show L-1<L by omega)
  have last := h (L-1)
  rw [first,show L-1+p=L*1+(p-1) by omega,gap_row pos 1 (by omega : p-1 < L),
    ite_eq_right (by omega)] at last
  omega

open Polynomial Polynomial.Chebyshev

/-- The degree counts lags from the most recent term. No zero
    coefficients in the middle of the vector are suppressed. -/
theorem sum_coeffs (p : ℤ[X]) :
    p.coeff 0 + ∑ i ∈ range p.natDegree, p.coeff (i+1) = p.eval 1 := by
  rw [eval_eq_sum_range,Finset.sum_range_succ']
  simp [add_comm]

theorem moment_coeffs (p : ℤ[X]) :
    (∑ i ∈ range p.natDegree, p.coeff (i+1)*((i:ℤ)+1)) = (derivative p).eval 1 := by
  rw [derivative_eval,sum_over_range _ (by simp),Finset.sum_range_succ']
  simp

theorem cheb_zero (k : ℕ) : (T ℤ (↑(4*k):ℤ)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero,show (↑(4*k):ℤ) = 2*(2*(k:ℤ)) by omega,
    T_eval_two_mul_zero,Int.negOnePow_two_mul]
  rfl

theorem cheb_even (m : ℤ) (i : ℕ) : (2:ℤ) ∣ (T ℤ (2*m)).coeff (i+1) := by
  have h := T_mul_T ℤ m m
  rw [sub_self,T_zero,← two_mul m,mul_assoc] at h
  rw [show T ℤ (2*m) = 2*(T ℤ m*T ℤ m)-1 by rw [h,add_sub_cancel_right],
    coeff_sub,two_mul,coeff_add,coeff_one]
  simp [← two_mul]


def descending (p : ℤ[X]) (dp : 0 < p.natDegree) (constant : p.coeff 0 ≠ 0)
    (unit : p.eval 1 = 1) : Form where
  r := p.natDegree-1
  t := p.coeff 0
  w i := p.coeff (i+1)
  active := constant
  total := by rw [Nat.sub_add_cancel dp,sum_coeffs,unit]

theorem degree_pos {p : ℤ[X]} {j : ℕ} (eq : p.natDegree=j) (pos : 0 < j) :
    0 < p.natDegree := eq.symm ▸ pos

theorem descending_width {p : ℤ[X]} (dp : 0 < p.natDegree) (constant : p.coeff 0 ≠ 0)
    (unit : p.eval 1 = 1) : (descending p dp constant unit).W=p.natDegree :=
  Nat.sub_add_cancel dp

theorem descending_moment {p : ℤ[X]} (dp : 0 < p.natDegree) (constant : p.coeff 0 ≠ 0)
    (unit : p.eval 1 = 1) :
    moment (descending p dp constant unit)=(derivative p).eval 1 := by
  rw [moment,descending_width]
  exact moment_coeffs p

theorem cheb_degree (j : ℕ) : (T ℤ j).natDegree=j := by rw [natDegree_T]; simp

theorem cheb_constant (h : 4 ∣ j) : (T ℤ j).coeff 0 = 1 := by
  obtain ⟨k,rfl⟩ := h
  exact cheb_zero k

def vector (j : ℕ) (pos : 0 < j) (h : 4 ∣ j) :=
  descending (T ℤ j) (degree_pos (cheb_degree _) pos)
    (by rw [cheb_constant h]; exact one_ne_zero) (T_eval_one _ _)

theorem cheb_shape (pos : 0 < j) (h : 4 ∣ j) : Shape (vector j pos h) (j^2) := by
  refine ⟨cheb_constant h,?_,?_⟩
  · rw [vector,descending_width,cheb_degree,sq]
    exact Nat.le_mul_of_pos_right _ pos
  · rw [vector,descending_moment,derivative_T_eval_one,Nat.cast_pow,Int.cast_id]

theorem cheb_paired (pos : 0 < j) (h : 4 ∣ j) : Paired (vector j pos h) := by
  intro i _
  change (2:ℤ) ∣ (T ℤ j).coeff (i+1)
  obtain ⟨k,rfl⟩ := h
  rw [show (↑(4*k):ℤ)=2*(2*(k:ℤ)) by omega]
  exact cheb_even _ _

/-- The descending coefficient vector of the first-kind polynomial
    of any positive degree divisible by four. -/
theorem chebyshev_blocks (j : ℕ) (pos : 0 < j) (h : 4 ∣ j) :
    let c := vector j pos h
    let L := j^2
    c.Run (terms L) ∧
    ∀ a, c.Run a →
      (∀ n, a n=n+1+L*(n/L)) ∧
      (∀ n, (∃ i, a i=n+1) ↔ n%(2*L)<L) ∧
      (∀ n, a (n+L)=a n+2*L ∧ gap a (n+L)=gap a n) ∧
      ∀ p : ℕ, 0<p → (∀ n, gap a (n+p)=gap a n) → L ≤ p := by
  have s := cheb_shape pos h
  have run := s.run (cheb_paired pos h)
  refine ⟨run,?_⟩
  intro a ha
  have same := unique ha run
  subst a
  refine ⟨fun _ => rfl,membership s.pos,?_,primitive s.pos⟩
  intro n
  refine ⟨shift s.pos n,?_⟩
  rw [gap,gap,show n+j^2+1=n+1+j^2 by omega,shift s.pos,shift s.pos]
  omega

#print axioms Shape.formula
#print axioms Shape.reject
#print axioms Shape.run
#print axioms Shape.necessary
#print axioms criterion
#print axioms descending_moment
#print axioms cheb_shape
#print axioms cheb_paired
#print axioms chebyshev_blocks

end
end HalfBlock

