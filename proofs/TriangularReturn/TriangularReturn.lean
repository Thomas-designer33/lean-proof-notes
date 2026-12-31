/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  First repeated triangular residue, OEIS A318894 / A205007.
  Work with doubled triangular numbers. A gap of one between the
  factors would put the lower triangular index at zero, which is excluded.
-/
module
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TriangularReturn

def legal (n o e : ℕ) :=
  o%2=1 ∧ 0<e ∧ e%2=0 ∧ (o+3≤e ∨ e+3≤o) ∧ 2*n ∣ o*e

def exception (n : ℕ) := n=1 ∨ (n%2=0 ∧ ∃ t : ℕ, 2*n=t*(t+1))

lemma oddParts {o x : ℕ} (h : (o*x)%2=1) : o%2=1 ∧ x%2=1 := by
  rw [Nat.mul_mod] at h
  have a : o%2≠0 := fun e => by simp [e] at h
  have b : x%2≠0 := fun e => by simp [e] at h
  omega

lemma shortPair {n o e : ℕ} (h : legal n o e) (hi : 2*n<o*e) (l : o+e≤7) : n≤2 := by
  obtain ⟨_,_,_,gap,m,h⟩ := h
  have small : o*e≤10 := by
    have u : (o+e)^2 ≤ 49 := by nlinarith
    rcases gap with q|q
    · nlinarith [Nat.mul_le_mul q q]
    · nlinarith [Nat.mul_le_mul q q]
  have g : m≥2 := by
    by_contra! w
    have := Nat.mul_le_mul_left (2*n) (show m≤1 by omega)
    nlinarith
  have := Nat.mul_le_mul_left (2*n) g
  nlinarith

/-- Minimize the sum, without needing a tie-break on the lower index. -/
theorem descent {n o e : ℕ} (h : legal n o e)
    (best : ∀ u v, legal n u v → o+e≤u+v) (hi : 2*n<o*e) :
    o*e=4*n ∧ exception n := by
  obtain ⟨ho,he,he2,gap,hd⟩ := h
  obtain ⟨p,q,hp,hq,hpq⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have po := Nat.le_of_dvd (show 0<o by omega) hp
  have qe := Nat.le_of_dvd he hq
  obtain ⟨x,ox⟩ := hp
  obtain ⟨y,ey⟩ := hq
  have pp := oddParts (ox ▸ ho : (p*x)%2=1)
  have pos : 0<q := by by_contra! f;rw [show q=0 by omega] at ey;simp at ey;omega
  have ev : q%2=0 := by
    have w : (p*q)%2=0 := by omega
    rw [Nat.mul_mod,pp.1,one_mul,Nat.mod_mod] at w
    exact w
  have near : p+1=q ∨ q+1=p := by
    by_contra! f
    have s := best p q ⟨pp.1,pos,ev,by omega,by rw [hpq]⟩
    have v : p=o := by omega
    have w : q=e := by omega
    rw [v,w] at hpq
    omega
  by_cases u : q=2
  · have t : p=1 ∨ p=3 := by omega
    rcases t with t|t
    · have nn : n=1 := by rw [t,u] at hpq;omega
      subst n
      have l := best 1 4 ⟨rfl,by omega,rfl,by omega,⟨2,rfl⟩⟩
      have a : o*e≤4 := by
        rcases gap with f|f <;> nlinarith [Nat.mul_le_mul f f,
          Nat.mul_le_mul l l]
      exact ⟨by omega,Or.inl rfl⟩
    · have nn : n=3 := by rw [t,u] at hpq;omega
      subst n
      have l := best 1 6 ⟨rfl,by omega,rfl,by omega,⟨1,rfl⟩⟩
      have := shortPair ⟨ho,he,he2,gap,hd⟩ hi l
      omega
  have big : q≥4 := by omega
  have price := best p (2*q) ⟨pp.1,by omega,by omega,by omega,⟨2,by rw [hpq];ring⟩⟩
  have ox' : o=p := by
    have : x=1 := by
      by_contra f
      have l := Nat.mul_le_mul_left p (show 3≤x by omega)
      omega
    rw [ox,this,mul_one]
  have ey' : e=2*q := by
    have w : y≥2 := by
      by_contra! f
      have r : e=q := by
        have := Nat.mul_le_mul_left q (show y≤1 by omega)
        simpa [ey] using le_antisymm (show e≤q by omega) qe
      rw [ox',r] at hi
      omega
    have l := Nat.mul_le_mul_left q w
    omega
  have four : q%4=0 := by
    by_contra f
    have half : 2*(q/2)=q := by omega
    have t := best (q/2) (2*p)
      ⟨by omega,by omega,by omega,by omega,by rw [hpq, mul_comm 2 p,
        ←mul_assoc,mul_comm (q/2),mul_assoc,mul_comm (q/2) 2,half]⟩
    omega
  constructor
  · rw [ox',ey',show 4*n=2*(2*n) by ring,hpq]
    ring
  right
  constructor
  · obtain ⟨r,hr⟩ := Nat.dvd_of_mod_eq_zero four
    rw [hr] at hpq
    have : n=2*(p*r) := by nlinarith
    omega
  · rw [hpq]
    rcases near with l|l
    · exact ⟨p,by rw [l]⟩
    · exact ⟨q,by rw [l,mul_comm]⟩

def first (n k j : ℕ) :=
  0<j ∧ j<k ∧ 2*n ∣ k*(k+1)-j*(j+1) ∧
    ∀ r s : ℕ, 0<s → s<r → 2*n ∣ r*(r+1)-s*(s+1) → k≤r

lemma makePair {n k j : ℕ} (h : first n k j) {u v : ℕ}
    (hu : 0<u) (hg : u+3≤v) (hp : (u+v)%2=1) (hd : 2*n ∣ u*v) :
    2*k+1≤u+v := by
  let s:=(v-u-1)/2
  have vs : v=2*s+u+1 := by unfold s;omega
  have eq : (s+u)*(s+u+1)-s*(s+1)=u*v := by
    rw [vs]
    apply Nat.sub_eq_of_eq_add
    ring
  have := h.2.2.2 (s+u) s (by omega) (by omega) (by rwa [eq])
  omega

theorem firstReturn {n k j : ℕ} (h : first n k j) (hi : 2*n<k*(k+1)-j*(j+1)) :
    k*(k+1)-j*(j+1)=4*n ∧ exception n := by
  have u:=h.1
  have v:=h.2.1
  have e : k*(k+1)-j*(j+1)=(k-j)*(k+j+1) := by
    apply Nat.sub_eq_of_eq_add
    have t : k-j+j=k := by omega
    generalize k-j = w at t ⊢
    rw [←t]
    ring
  have hd := h.2.2.1
  rw [e] at hi hd ⊢
  have best : ∀ x y, legal n x y → 2*k+1≤x+y := by
    rintro x y ⟨hx,hy,hz,r|r,d⟩
    · exact makePair h (by omega) r (by omega) d
    · rw [add_comm x y]
      exact makePair h hy r (by omega) (by rwa [mul_comm y x])
  by_cases z : (k-j)%2=1
  · exact descent ⟨z,by omega,by omega,by omega,hd⟩ (fun x y p => by have := best x y p;omega) hi
  · rw [mul_comm (k-j)] at hi hd ⊢
    exact descent ⟨by omega,by omega,by omega,by omega,hd⟩
      (fun x y p => by have := best x y p;omega) hi

#print axioms descent
#print axioms makePair
#print axioms firstReturn
def triangle (s : ℕ) := s*(s+1)/2

lemma twice (s : ℕ) : 2*triangle s=s*(s+1) := by
  have h : 2 ∣ s*(s+1) := by
    rcases (show 2∣s ∨ 2∣s+1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  exact Nat.mul_div_cancel' h

theorem karttunen {n k j : ℕ} (hn : 0<n) (h : first n k j)
    (hi : 1 < (triangle k - triangle j)/n) :
    (triangle k - triangle j)/n=2 ∧
      (n=1 ∨ n%2=0 ∧ ∃ t, n=triangle t) := by
  have e : k*(k+1)-j*(j+1)=2*(triangle k - triangle j) := by
    rw [Nat.mul_sub,twice,twice]
  have l := (Nat.le_div_iff_mul_le hn).mp (show 2≤(triangle k - triangle j)/n from hi)
  obtain ⟨r,s⟩ := firstReturn h (by omega)
  constructor
  · rw [show triangle k-triangle j=2*n by omega,Nat.mul_div_cancel _ hn]
  rcases s with u|⟨u,t,v⟩
  · exact Or.inl u
  · exact Or.inr ⟨u,t,by have := twice t;omega⟩

#print axioms karttunen

end TriangularReturn
end
