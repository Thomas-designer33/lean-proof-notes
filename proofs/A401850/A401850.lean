/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  Centered equilateral triangles in the integer lattice
  Mahmoud Elgamal, OEIS A401850. See also A003136 and A004016.
  This file uses only the standard library of Lean 4.37.1.

  The finite sets below are predicates. A size witness is any repetition-free
  list with exactly that membership. No set of lattice points is computed.
-/
import Std

namespace Lattice
variable {α β : Type}

def Covered (p : α → Prop) : Prop := ∃ l : List α, ∀ x, p x → x ∈ l

def Size (p : α → Prop) (n : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ p x) ∧ l.length = n

theorem Size.covered {p : α → Prop} {n} (h : Size p n) : Covered p := by
  obtain ⟨l, _, h, _⟩ := h
  exact ⟨l, fun x hx => (h x).2 hx⟩

theorem Size.unique {p : α → Prop} {m n} (h : Size p m) (g : Size p n) : m = n := by
  obtain ⟨l, hl, el, rfl⟩ := h
  obtain ⟨r, hr, er, rfl⟩ := g
  exact ((List.perm_ext_iff_of_nodup hl hr).2
    (fun x => (el x).trans (er x).symm)).length_eq

theorem Size.congr {p q : α → Prop} {m} (h : Size p m)
    (e : ∀ x, p x ↔ q x) : Size q m := by
  have eq : p = q := funext (fun x => propext (e x))
  exact eq ▸ h

theorem Size.single (x : α) : Size (fun a => a = x) 1 :=
  ⟨[x], by simp, fun a => by simp, rfl⟩

theorem Size.union {p q : α → Prop} {m n} (h : Size p m) (g : Size q n)
    (disj : ∀ x, p x → q x → False) : Size (fun x => p x ∨ q x) (m+n) := by
  obtain ⟨l, hl, el, rfl⟩ := h
  obtain ⟨r, hr, er, rfl⟩ := g
  refine ⟨l ++ r, List.nodup_append.2 ⟨hl, hr, ?_⟩, ?_, List.length_append⟩
  · rintro a ha b hb rfl
    exact disj a ((el a).1 ha) ((er a).1 hb)
  · intro x; rw [List.mem_append, el, er]

theorem Covered.sub {p q : α → Prop} (h : Covered p)
    (hsub : ∀ x, q x → p x) : Covered q := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, fun x hx => hl x (hsub x hx)⟩

theorem Covered.image {p : α → Prop} {q : β → Prop} (h : Covered p) (f : α → β)
    (surj : ∀ y, q y → ∃ x, p x ∧ f x = y) : Covered q := by
  obtain ⟨l, hl⟩ := h
  refine ⟨l.map f, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := surj y hy
  exact List.mem_map.2 ⟨x, hl x hx, rfl⟩

theorem Covered.prod {p : α → Prop} {q : β → Prop} (h : Covered p) (g : Covered q) :
    Covered (fun a : α × β => p a.1 ∧ q a.2) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨r, hr⟩ := g
  exact ⟨l.flatMap (fun x => r.map (fun y => (x,y))), fun ⟨x,y⟩ hxy =>
    List.mem_flatMap.2 ⟨x, hl x hxy.1, List.mem_map.2 ⟨y, hr y hxy.2, rfl⟩⟩⟩

theorem Covered.hasSize {p : α → Prop} (h : Covered p) : ∃ n, Size p n := by
  classical
  obtain ⟨l, hl⟩ := h
  induction l generalizing p with
  | nil =>
    refine ⟨0, [], List.nodup_nil, ?_, rfl⟩
    intro x; exact ⟨by simp, hl x⟩
  | cons a l ih =>
    have h' : ∀ x, (p x ∧ x ≠ a) → x ∈ l := by
      intro x hx
      exact (List.mem_cons.1 (hl x hx.1)).resolve_left hx.2
    obtain ⟨n, hn⟩ := ih (p := fun x => p x ∧ x ≠ a) h'
    by_cases ha : p a
    · refine ⟨1+n, ((Size.single a).union hn (by rintro x rfl h; exact h.2 rfl)).congr ?_⟩
      intro x; by_cases hx : x = a <;> simp [hx, ha]
    · refine ⟨n, hn.congr ?_⟩
      intro x; by_cases hx : x = a <;> simp [hx, ha]

noncomputable def count (p : α → Prop) : Nat := by
  classical
  exact if h : Covered p then Classical.choose h.hasSize else 0

theorem Covered.counted {p : α → Prop} (h : Covered p) : Size p (count p) := by
  rw [count, dite_eq_left h]
  exact Classical.choose_spec h.hasSize

theorem Size.eq_count {p : α → Prop} {n} (h : Size p n) : count p = n :=
  h.covered.counted.unique h

theorem Covered.positive {p : α → Prop} (h : Covered p) :
    0 < count p ↔ ∃ x, p x := by
  obtain ⟨l, _, hl, e⟩ := h.counted
  rw [← e]
  constructor
  · intro hp
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l (by intro h0; simp [h0] at hp)
    exact ⟨x, (hl x).1 hx⟩
  · rintro ⟨x, hx⟩
    exact List.length_pos_of_mem ((hl x).2 hx)

theorem Size.fibers {p : α → Prop} {q : β → Prop} {m n : Nat} (f : α → β)
    (hq : Size q n) (maps : ∀ x, p x → q (f x))
    (fiber : ∀ y, q y → Size (fun x => p x ∧ f x = y) m) :
    Size p (n*m) := by
  obtain ⟨l, nd, hl, rfl⟩ := hq
  have main (s : List β) (hs : s.Nodup) (sub : ∀ y, y ∈ s → q y) :
      Size (fun x => p x ∧ f x ∈ s) (s.length*m) := by
    induction s with
    | nil => exact ⟨[], List.nodup_nil, by simp, by simp⟩
    | cons y s ih =>
      obtain ⟨out, ns⟩ := List.nodup_cons.1 hs
      have hy := fiber y (sub y (by simp))
      have rest := ih ns (fun z hz => sub z (List.mem_cons_of_mem _ hz))
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      refine (hy.union rest ?_).congr ?_
      · rintro x ⟨_, e⟩ ⟨_, h⟩; exact out (e ▸ h)
      · intro x; rw [List.mem_cons]; exact and_or_left.symm
  refine (main l nd (fun y => (hl y).1)).congr ?_
  intro x; exact ⟨And.left, fun h => ⟨h, (hl _).2 (maps x h)⟩⟩

theorem Size.transport {p : α → Prop} {q : β → Prop} {n} (h : Size p n)
    (f : α → β) (g : β → α)
    (toQ : ∀ x, p x → q (f x)) (toP : ∀ y, q y → p (g y))
    (gf : ∀ x, p x → g (f x) = x) (fg : ∀ y, q y → f (g y) = y) :
    Size q n := by
  have e (x) (hx : p x) : Size (fun y => q y ∧ g y = x) 1 := by
    refine (Size.single (f x)).congr ?_
    intro y
    constructor
    · rintro rfl; exact ⟨toQ x hx, gf x hx⟩
    · rintro ⟨hy, rfl⟩; exact (fg y hy).symm
  simpa only [Nat.mul_one] using (Size.fibers g h toP e)

theorem Size.puncture {p : α → Prop} {n} (h : Size p (n+1)) (a : α) (ha : p a) :
    Size (fun x => p x ∧ x ≠ a) n := by
  classical
  let q := fun x => p x ∧ x ≠ a
  have hq : Covered q := h.covered.sub (fun _ hx => hx.1)
  have e : Size p (1+count q) := by
    refine ((Size.single a).union hq.counted (fun _ he hne => hne.2 he)).congr ?_
    intro x; by_cases hx : x = a <;> simp [hx, q, ha]
  have v := e.unique h
  have : count q = n := by omega
  rw [← this]
  exact hq.counted

theorem Size.distinctPairs {p : α → Prop} (h : Size p 3) :
    Size (fun e : α × α => p e.1 ∧ p e.2 ∧ e.1 ≠ e.2) 6 := by
  refine Size.fibers (m := 2) Prod.fst h (fun _ hx => hx.1) ?_
  intro a ha
  refine (h.puncture (n := 2) a ha).transport (fun b => (a,b)) Prod.snd ?_ ?_ ?_ ?_
  · exact fun b hb => ⟨⟨ha, hb.1, Ne.symm hb.2⟩, rfl⟩
  · rintro ⟨x,y⟩ ⟨⟨_, hy, hxy⟩, rfl⟩
    exact ⟨hy, Ne.symm hxy⟩
  · exact fun _ _ => rfl
  · rintro ⟨x,y⟩ ⟨_, hx⟩; simp at hx; rw [hx]

/-- A sign-reversing involution splits a finite set into two equal parts. -/
theorem halve {p r : α → Prop} (hp : Covered p) (f : α → α)
    (inv : ∀ x, f (f x) = x) (pres : ∀ x, p x → p (f x))
    (flip : ∀ x, p x → (r (f x) ↔ ¬ r x)) :
    count p = 2 * count (fun x => p x ∧ r x) := by
  classical
  let q := fun x => p x ∧ r x
  let t := fun x => p x ∧ ¬r x
  have hq : Covered q := hp.sub (fun _ h => h.1)
  have ht : Size t (count q) := by
    refine hq.counted.transport f f ?_ ?_ (fun x _ => inv x) (fun x _ => inv x)
    · exact fun x h => ⟨pres x h.1, fun rx => (flip x h.1).1 rx h.2⟩
    · exact fun x h => ⟨pres x h.1, (flip x h.1).2 h.2⟩
  have hsum : Size p (count q + count q) := by
    refine (hq.counted.union ht (fun _ h g => g.2 h.2)).congr ?_
    intro x; by_cases hx : r x <;> simp [hx, q, t]
  rw [hsum.eq_count, Nat.two_mul]

/- Vectors, their unordered triples and the two OEIS counts. -/

structure V where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def dot (u v : V) := u.x*v.x + u.y*v.y + u.z*v.z
def norm (u : V) := dot u u
def cross (u v : V) : V :=
  ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩
def third (u v : V) : V := ⟨-u.x-v.x, -u.y-v.y, -u.z-v.z⟩
def triple (u v w : V) : V → Prop := fun t => t = u ∨ t = v ∨ t = w

def Valid (n : Int) (u v w : V) : Prop :=
  norm u = 2*n ∧ norm v = 2*n ∧ norm w = 2*n ∧ w = third u v

/-- A triangle is the set of its vertices. The last vertex is forced by centering. -/
def Triangle (n : Int) (t : V → Prop) : Prop :=
  ∃ u v w, Valid n u v w ∧ t = triple u v w

abbrev Frame := V × V
def Edge (n : Int) (e : Frame) : Prop :=
  norm e.1 = 2*n ∧ norm e.2 = 2*n ∧ dot e.1 e.2 = -n

def face (e : Frame) := triple e.1 e.2 (third e.1 e.2)
def normal (e : Frame) := cross e.1 e.2
def Q (x y : Int) := x*x + x*y + y*y
def Rep (n : Int) (p : Int × Int) : Prop := Q p.1 p.2 = n

noncomputable def A401850 (n : Nat) : Nat := count (Triangle (n:Int))
noncomputable def A004016 (n : Nat) : Nat := count (Rep (n:Int))

variable {n : Int} {u v w : V} {t : V → Prop} {e : Frame}

theorem sq_nonneg (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -a)
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h'
    exact h'

theorem le_sq (a : Int) : a ≤ a*a := by
  by_cases h : a ≤ 0
  · exact Int.le_trans h (sq_nonneg a)
  have h' := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ a-1)
  rw [Int.mul_sub, Int.mul_one] at h'
  omega

theorem abs_bound (a b : Int) (h : a*a ≤ b) : a.natAbs ≤ b.toNat := by
  have l := le_sq (-a)
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at l
  have r := le_sq a
  omega

theorem interval (N : Nat) : Covered (fun a : Int => a.natAbs ≤ N) := by
  induction N with
  | zero => exact ⟨[0], by intro x hx; simp; omega⟩
  | succ N ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨(↑(N+1) : Int) :: -↑(N+1) :: l, ?_⟩
    intro x hx
    by_cases h : x.natAbs ≤ N
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hl x h))
    · rw [List.mem_cons, List.mem_cons]
      omega

def embed (p : Int × Int) : V := ⟨p.1, p.2, -p.1-p.2⟩
def project (u : V) : Int × Int := (u.x,u.y)

theorem embed_norm (p : Int × Int) : norm (embed p) = 2 * Q p.1 p.2 := by
  simp only [embed, norm, dot, Q]; grind

theorem sphere_finite (n : Int) : Covered (fun u : V => norm u = 2*n) := by
  have c := interval (2*n).toNat
  refine (c.prod (c.prod c)).image (fun p => ⟨p.1,p.2.1,p.2.2⟩) ?_
  intro u hu
  change u.x*u.x + u.y*u.y + u.z*u.z = 2*n at hu
  have hx := sq_nonneg u.x
  have hy := sq_nonneg u.y
  have hz := sq_nonneg u.z
  exact ⟨(u.x,u.y,u.z), ⟨abs_bound u.x (2*n) (by omega), abs_bound u.y (2*n) (by omega),
    abs_bound u.z (2*n) (by omega)⟩, rfl⟩

theorem edge_finite (n : Int) : Covered (Edge n) :=
  ((sphere_finite n).prod (sphere_finite n)).sub (fun _ h => ⟨h.1,h.2.1⟩)

theorem rep_finite (n : Int) : Covered (Rep n) := by
  refine (sphere_finite n).image project ?_
  intro p hp
  exact ⟨embed p, by rw [embed_norm, show Q p.1 p.2 = n from hp], rfl⟩

theorem Valid.rotate (h : Valid n u v w) : Valid n v w u := by
  obtain ⟨hu,hv,hw,rfl⟩ := h
  refine ⟨hv,hw,hu,?_⟩
  cases u; simp [third]; omega

theorem Valid.swap (h : Valid n u v w) : Valid n u w v := by
  obtain ⟨hu,hv,hw,rfl⟩ := h
  refine ⟨hu,hw,hv,?_⟩
  cases v; simp [third]; omega

theorem Valid.edge (h : Valid n u v w) : Edge n (u,v) := by
  obtain ⟨hu,hv,hw,rfl⟩ := h
  refine ⟨hu,hv,?_⟩
  simp only [norm,dot,third] at *
  grind

theorem Edge.valid (h : Edge n e) : Valid n e.1 e.2 (third e.1 e.2) := by
  obtain ⟨hu,hv,hv'⟩ := h
  refine ⟨hu,hv,?_,rfl⟩
  simp only [norm,dot,third] at *
  grind

theorem Edge.face (h : Edge n e) : Triangle n (face e) :=
  ⟨_,_,_,h.valid,rfl⟩

theorem Edge.ne (h : Edge n e) (hn : 0 < n) : e.1 ≠ e.2 := by
  intro he
  have h1 := h.1
  have h2 := h.2.2
  rw [← he] at h2
  unfold norm at h1
  omega

theorem triangle_finite (n : Int) : Covered (Triangle n) := by
  refine (edge_finite n).image face ?_
  rintro _ ⟨u,v,w,h,rfl⟩
  exact ⟨(u,v), h.edge, by rw [h.2.2.2]; rfl⟩

theorem Triangle.three (h : Triangle n t) (hn : 0 < n) : Size t 3 := by
  obtain ⟨u,v,w,h,rfl⟩ := h
  have uv : u ≠ v := h.edge.ne hn
  have vw : v ≠ w := h.rotate.edge.ne hn
  have uw : u ≠ w := h.swap.edge.ne hn
  exact ⟨[u,v,w], by simp [uv, vw, uw], by simp [triple], rfl⟩

theorem rotate_set (u v w : V) : triple u v w = triple v w u := by
  funext x
  apply propext
  unfold triple
  exact or_left_comm.trans (or_congr Iff.rfl or_comm)

theorem Triangle.first (h : Triangle n t) (hu : t u) :
    ∃ v w, Valid n u v w ∧ t = triple u v w := by
  obtain ⟨a,b,c,g,rfl⟩ := h
  rcases hu with rfl | rfl | rfl
  · exact ⟨_,_,g,rfl⟩
  · exact ⟨_,_,g.rotate,rotate_set _ _ _⟩
  · exact ⟨_,_,g.rotate.rotate,(rotate_set _ _ _).trans (rotate_set _ _ _)⟩

theorem fiber_face (h : Triangle n t) (hn : 0 < n) (e : Frame) :
    (Edge n e ∧ face e = t) ↔ (t e.1 ∧ t e.2 ∧ e.1 ≠ e.2) := by
  constructor
  · rintro ⟨he,rfl⟩
    exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), he.ne hn⟩
  · rcases e with ⟨a,b⟩
    change t a ∧ t b ∧ a ≠ b → _
    rintro ⟨ha,hb,hab⟩
    obtain ⟨v,w,g,rfl⟩ := h.first ha
    rcases hb with eq | rfl | rfl
    · exact False.elim (hab eq.symm)
    · exact ⟨g.edge, by rw [g.2.2.2]; rfl⟩
    · refine ⟨g.swap.edge, ?_⟩
      change triple a b (third a b) = _
      rw [← g.swap.2.2.2]
      funext x
      apply propext
      unfold triple
      exact or_congr Iff.rfl or_comm

theorem edge_count (hn : 0 < n) : count (Edge n) = count (Triangle n) * 6 := by
  refine (Size.fibers face (triangle_finite n).counted (fun _ h => h.face) ?_).eq_count
  intro t ht
  exact (ht.three hn).distinctPairs.congr (fun e => (fiber_face ht hn e).symm)


/- The normal has squared length 3 n². None of its coordinates vanishes.
   Otherwise x² + y² = 3 n², and division by two gives an infinite descent. -/

theorem Edge.normal_length (h : Edge n e) : norm (normal e) = 3*n*n := by
  obtain ⟨hu,hv,hxy⟩ := h
  simp only [norm, normal, cross, dot] at *
  grind

theorem orthogonal (e : Frame) : dot e.1 (normal e) = 0 := by
  simp only [normal, cross, dot]
  grind

theorem square_residue (a : Int) : (a*a)%4 = a%2 := by
  have h : a*a = 4*(a/2 * (a/2) + a/2 * (a%2)) + (a%2)*(a%2) := by
    have eq : a = 2*(a/2) + a%2 := by omega
    calc
      _ = (2*(a/2)+a%2)*(2*(a/2)+a%2) := congrArg (fun t => t*t) eq
      _ = _ := by grind
  have e : (a%2)*(a%2) = a%2 := by
    have e : a%2 = 0 ∨ a%2 = 1 := by omega
    rcases e with hz | ho
    · rw [hz]; rfl
    · rw [ho]; rfl
  omega

theorem no_two_squares (n x y : Int) (hn : 0 < n) (he : x*x + y*y = 3*n*n) :
    False := by
  have hx := square_residue x
  have hy := square_residue y
  have hz := square_residue n
  rw [Int.mul_assoc 3 n n] at he
  have z : (x*x%4 + y*y%4 + n*n%4)%4 = 0 := by
    have h : (x*x + y*y + n*n)%4 = 0 := by rw [he]; omega
    rw [Int.add_emod, Int.add_emod (x*x)] at h
    rw [Int.add_emod, Int.emod_emod (n*n)]
    exact h
  have ex : x = 2 * (x/2) := by omega
  have ey : y = 2 * (y/2) := by omega
  have en : n = 2 * (n/2) := by omega
  have h : 4*((x/2)*(x/2) + (y/2)*(y/2)) = 4*(3*(n/2)*(n/2)) := by
    calc
      _ = (2*(x/2))*(2*(x/2)) + (2*(y/2))*(2*(y/2)) := by grind
      _ = 3*((2*(n/2))*(2*(n/2))) := by rw [← ex, ← ey, ← en, he]
      _ = _ := by grind
  exact no_two_squares (n/2) (x/2) (y/2) (by omega)
    (Int.eq_of_mul_eq_mul_left (by omega : (4:Int) ≠ 0) h)
termination_by n.toNat
decreasing_by omega

theorem Edge.normal_nonzero (h : Edge n e) (hn : 0 < n) :
    (normal e).x ≠ 0 ∧ (normal e).y ≠ 0 ∧ (normal e).z ≠ 0 := by
  have eq := h.normal_length
  unfold norm dot at eq
  refine ⟨?_,?_,?_⟩
  · intro hx; rw [hx] at eq
    exact no_two_squares n (normal e).y (normal e).z hn (by omega)
  · intro hy; rw [hy] at eq
    exact no_two_squares n (normal e).x (normal e).z hn (by omega)
  · intro hz; rw [hz] at eq
    exact no_two_squares n (normal e).x (normal e).y hn (by omega)

/- Swapping the endpoints after reflecting one coordinate flips exactly
   that coordinate of the normal, leaving the other two unchanged. -/

def rx (u : V) : V := ⟨-u.x,u.y,u.z⟩
def ry (u : V) : V := ⟨u.x,-u.y,u.z⟩
def rz (u : V) : V := ⟨u.x,u.y,-u.z⟩
def neg (u : V) : V := ⟨-u.x,-u.y,-u.z⟩
def fx (e : Frame) : Frame := (rx e.2,rx e.1)
def fy (e : Frame) : Frame := (ry e.2,ry e.1)
def fz (e : Frame) : Frame := (rz e.2,rz e.1)
def opposite (e : Frame) : Frame := (neg e.1,neg e.2)

theorem fx_edge (h : Edge n e) : Edge n (fx e) := by
  simp only [Edge,norm,dot,fx,rx] at *; grind
theorem fy_edge (h : Edge n e) : Edge n (fy e) := by
  simp only [Edge,norm,dot,fy,ry] at *; grind
theorem fz_edge (h : Edge n e) : Edge n (fz e) := by
  simp only [Edge,norm,dot,fz,rz] at *; grind
theorem opp_edge (h : Edge n e) : Edge n (opposite e) := by
  simp only [Edge,norm,dot,opposite,neg] at *; grind

theorem fx_normal (e : Frame) : normal (fx e) = rx (normal e) := by
  simp only [normal,cross,fx,rx,V.mk.injEq]; grind
theorem fy_normal (e : Frame) : normal (fy e) = ry (normal e) := by
  simp only [normal,cross,fy,ry,V.mk.injEq]; grind
theorem fz_normal (e : Frame) : normal (fz e) = rz (normal e) := by
  simp only [normal,cross,fz,rz,V.mk.injEq]; grind
theorem opp_normal (e : Frame) : normal (opposite e) = normal e := by
  simp only [normal,cross,opposite,neg,V.mk.injEq]; grind

def PosX (n : Int) (e : Frame) : Prop := Edge n e ∧ 0 < (normal e).x
def PosXY (n : Int) (e : Frame) : Prop := PosX n e ∧ 0 < (normal e).y
def Octant (n : Int) (e : Frame) : Prop := PosXY n e ∧ 0 < (normal e).z

theorem octant_finite (n : Int) : Covered (Octant n) :=
  (edge_finite n).sub (fun _ h => h.1.1.1)

theorem octant_count (hn : 0 < n) : count (Edge n) = 8 * count (Octant n) := by
  have hx : count (Edge n) = 2 * count (PosX n) := by
    refine halve (r := fun e => 0 < (normal e).x) (edge_finite n) fx
      (by intro e; simp [fx,rx]) (fun _ => fx_edge) ?_
    intro e he
    have h := (he.normal_nonzero hn).1
    rw [fx_normal]; simp only [rx]; omega
  have hy : count (PosX n) = 2 * count (PosXY n) := by
    have hf : Covered (PosX n) := (edge_finite n).sub (fun _ h => h.1)
    refine halve (r := fun e => 0 < (normal e).y) hf fy
      (by intro e; simp [fy,ry]) ?_ ?_
    · intro e he
      exact ⟨fy_edge he.1, by rw [fy_normal]; exact he.2⟩
    · intro e he
      have h := (he.1.normal_nonzero hn).2.1
      rw [fy_normal]; simp only [ry]; omega
  have hz : count (PosXY n) = 2 * count (Octant n) := by
    have hf : Covered (PosXY n) := (edge_finite n).sub (fun _ h => h.1.1)
    refine halve (r := fun e => 0 < (normal e).z) hf fz
      (by intro e; simp [fz,rz]) ?_ ?_
    · intro e he
      exact ⟨⟨fz_edge he.1.1, by rw [fz_normal]; exact he.1.2⟩,
        by rw [fz_normal]; exact he.2⟩
    · intro e he
      have h := (he.1.1.normal_nonzero hn).2.2
      rw [fz_normal]; simp only [rz]; omega
  omega

def lexPos (u : V) : Prop := 0 < u.x ∨ (u.x = 0 ∧ (0 < u.y ∨ (u.y = 0 ∧ 0 < u.z)))

theorem octant_even (hn : 0 < n) : ∃ k, count (Octant n) = 2*k := by
  refine ⟨_, halve (r := fun e => lexPos e.1) (octant_finite n) opposite
    (by intro e; simp [opposite,neg]) ?_ ?_⟩
  · intro e h
    exact ⟨⟨⟨opp_edge h.1.1.1, by rw [opp_normal]; exact h.1.1.2⟩,
      by rw [opp_normal]; exact h.1.2⟩, by rw [opp_normal]; exact h.2⟩
  · intro e h
    have hu := h.1.1.1.1
    have ne : e.1.x ≠ 0 ∨ e.1.y ≠ 0 ∨ e.1.z ≠ 0 := by
      by_cases hx : e.1.x = 0
      · by_cases hy : e.1.y = 0
        · right; right; intro hz
          simp [norm, dot, hx, hy, hz] at hu
          omega
        · exact Or.inr (Or.inl hy)
      · exact Or.inl hx
    simp only [opposite, lexPos, neg]
    omega

theorem counting_identity (hn : 0 < n) : 3 * count (Triangle n) = 4 * count (Octant n) := by
  have a := edge_count hn
  have b := octant_count hn
  omega

/-- All positive indices, without a squarefreeness assumption. -/
theorem divisible_by_eight (m : Nat) (hm : 0 < m) : 8 ∣ A401850 m := by
  have hn : 0 < (m:Int) := by omega
  obtain ⟨k,hk⟩ := octant_even hn
  have h := counting_identity hn
  unfold A401850
  omega


/- For squarefree m, m dividing a square implies it divides the base.
   Cancel the gcd, then use Euclid's lemma twice. -/

def Squarefree (m : Nat) : Prop := ∀ d : Nat, d*d ∣ m → d = 1

theorem squarefree_cancel {m a : Nat} (hm : 0 < m) (sf : Squarefree m)
    (div : m ∣ a*a) : m ∣ a := by
  let g := Nat.gcd m a
  let b := m/g
  let c := a/g
  have eg : 0 < g := Nat.gcd_pos_of_pos_left a hm
  have em : g*b = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m a)
  have ea : g*c = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right m a)
  have co : b.Coprime c := Nat.coprime_div_gcd_div_gcd eg
  have h : g*b ∣ g*(c*(g*c)) := by rw [← Nat.mul_assoc, em, ea]; exact div
  have h1 : b ∣ g*c := co.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left eg h)
  have h2 : b ∣ g := co.dvd_of_dvd_mul_right h1
  have hb : b = 1 := by
    apply sf
    obtain ⟨t,ht⟩ := h2
    refine ⟨t, ?_⟩
    calc
      m = g*b := em.symm
      _ = (b*t)*b := congrArg (fun v => v*b) ht
      _ = b*b*t := by ac_rfl
  rw [hb, Nat.mul_one] at em
  rw [← em]
  exact Nat.gcd_dvd_right m a

theorem squarefree_int {m : Nat} {x : Int} (hm : 0 < m) (sf : Squarefree m)
    (div : (m:Int) ∣ x*x) : (m:Int) ∣ x := by
  rw [← Int.natAbs_dvd_natAbs] at div ⊢
  rw [Int.natAbs_mul] at div
  exact squarefree_cancel hm sf div

/-- The key divisibility identity, with no appeal to factorization of the normal. -/
theorem Edge.normal_squares (h : Edge n e) :
    n ∣ (normal e).x * (normal e).x ∧
    n ∣ (normal e).y * (normal e).y ∧
    n ∣ (normal e).z * (normal e).z := by
  obtain ⟨hu,hv,hd⟩ := h
  refine ⟨⟨3*n-2*Q e.1.x e.2.x,?_⟩,⟨3*n-2*Q e.1.y e.2.y,?_⟩,
    ⟨3*n-2*Q e.1.z e.2.z,?_⟩⟩ <;>
    simp only [norm,dot,Q,normal,cross] at * <;> grind

theorem positive_multiple {x : Int} (hn : 0 < n) (hx : 0 < x) (d : n ∣ x) :
    n ≤ x := by
  obtain ⟨k,rfl⟩ := d
  have hk : 1 ≤ k := by
    by_cases h : 0 < k
    · omega
    have nn := Int.mul_nonneg (by omega : 0 ≤ n) (by omega : 0 ≤ -k)
    rw [Int.mul_neg] at nn
    omega
  have v := Int.mul_le_mul_of_nonneg_left hk (by omega : 0 ≤ n)
  simpa using v

theorem sq_mono {x : Int} (hn : 0 < n) (h : n ≤ x) : n*n ≤ x*x := by
  have l := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ n)
  have r := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ x)
  omega

theorem sq_inj {x : Int} (hn : 0 < n) (h : n ≤ x) (e : x*x = n*n) : x = n := by
  have v : (x+n)*(x-n) = 0 := by grind
  have d := (Int.mul_eq_zero.1 v).resolve_left (by omega)
  omega

def diag (n : Int) : V := ⟨n,n,n⟩
def Diagonal (n : Int) (e : Frame) : Prop := Edge n e ∧ normal e = diag n

theorem squarefree_normal {m : Nat} (hm : 0 < m) (sf : Squarefree m)
    (h : Octant (m:Int) e) : normal e = diag (m:Int) := by
  have hn : 0 < (m:Int) := by omega
  obtain ⟨dx,dy,dz⟩ := h.1.1.1.normal_squares
  have lx := positive_multiple hn h.1.1.2 (squarefree_int hm sf dx)
  have ly := positive_multiple hn h.1.2 (squarefree_int hm sf dy)
  have lz := positive_multiple hn h.2 (squarefree_int hm sf dz)
  have bx := sq_mono hn lx
  have by' := sq_mono hn ly
  have bz := sq_mono hn lz
  have len := h.1.1.1.normal_length
  rw [norm, dot, Int.mul_assoc] at len
  have ex := sq_inj hn lx (by omega)
  have ey := sq_inj hn ly (by omega)
  have ez := sq_inj hn lz (by omega)
  exact (show normal e = ⟨(normal e).x,(normal e).y,(normal e).z⟩ from rfl).trans
    (by rw [ex,ey,ez]; rfl)

/- In the plane x+y+z=0, one marked vertex determines the other two.
   A cyclic shift gives the unique orientation with positive normal. -/

def rotate (u : V) : V := ⟨u.z,u.x,u.y⟩
def fromRep (p : Int × Int) : Frame := (embed p, rotate (embed p))
def toRep (e : Frame) := project e.1

theorem fromRep_diag {p : Int × Int} (h : Rep n p) : Diagonal n (fromRep p) := by
  simp only [Rep, Diagonal, Edge, fromRep, embed, rotate, norm, dot, normal, cross, diag,
    V.mk.injEq, Q] at *
  grind

theorem Diagonal.plane (h : Diagonal n e) (hn : 0 < n) :
    e.1.x + e.1.y + e.1.z = 0 := by
  have eq := orthogonal e
  rw [h.2] at eq
  simp only [dot,diag] at eq
  apply Int.eq_of_mul_eq_mul_right (by omega : n ≠ 0)
  grind

theorem Diagonal.recover (h : Diagonal n e) (hn : 0 < n) :
    embed (toRep e) = e.1 := by
  have eq := h.plane hn
  change V.mk e.1.x e.1.y (-e.1.x-e.1.y) = e.1
  rw [show -e.1.x-e.1.y = e.1.z by omega]

theorem Diagonal.rep (h : Diagonal n e) (hn : 0 < n) : Rep n (toRep e) := by
  have eq := embed_norm (toRep e)
  rw [h.recover hn, h.1.1] at eq
  unfold Rep
  omega

theorem Edge.triple_product (h : Edge n e) :
    cross (normal e) e.1 =
    ⟨2*n*e.2.x + n*e.1.x, 2*n*e.2.y + n*e.1.y, 2*n*e.2.z + n*e.1.z⟩ := by
  obtain ⟨hu,hv,hd⟩ := h
  simp only [normal, cross, V.mk.injEq, norm, dot] at *
  grind

theorem Diagonal.rotated (h : Diagonal n e) (hn : 0 < n) : rotate e.1 = e.2 := by
  have plane := h.plane hn
  have eq := h.1.triple_product
  rw [h.2] at eq
  simp only [diag,cross,V.mk.injEq] at eq
  have nz : 2*n ≠ 0 := by omega
  have x : e.1.z = e.2.x := Int.eq_of_mul_eq_mul_left nz (by grind)
  have y : e.1.x = e.2.y := Int.eq_of_mul_eq_mul_left nz (by grind)
  have z : e.1.y = e.2.z := Int.eq_of_mul_eq_mul_left nz (by grind)
  change V.mk e.1.z e.1.x e.1.y = e.2
  rw [x,y,z]

theorem diagonal_size (hn : 0 < n) : Size (Diagonal n) (count (Rep n)) := by
  refine (rep_finite n).counted.transport fromRep toRep (fun _ => fromRep_diag)
    (fun _ h => h.rep hn) (fun _ _ => rfl) ?_
  intro e h
  rw [fromRep,h.recover hn,h.rotated hn]

theorem diag_subset (hn : 0 < n) (e : Frame) (h : Diagonal n e) : Octant n e := by
  refine ⟨⟨⟨h.1, ?_⟩, ?_⟩, ?_⟩ <;> rw [h.2] <;> exact hn

theorem Size.mono {p q : α → Prop} {k l} (h : Size p k) (g : Size q l)
    (sub : ∀ x, p x → q x) : k ≤ l := by
  obtain ⟨a,da,ha,rfl⟩ := h
  obtain ⟨b,_,hb,rfl⟩ := g
  exact da.length_le_of_subset (fun x hx => (hb x).2 (sub x ((ha x).1 hx)))

/-- A lower bound without any arithmetic condition on m. -/
theorem lower_bound (m : Nat) (hm : 0 < m) : 4 * A004016 m ≤ 3 * A401850 m := by
  have hn : 0 < (m:Int) := by omega
  have e := (diagonal_size hn).mono (octant_finite _).counted (diag_subset hn)
  have h := counting_identity hn
  unfold A004016 A401850
  omega

/-- A401850, the squarefree counting conjecture, with the denominator cleared. -/
theorem squarefree_count (m : Nat) (hm : 0 < m) (sf : Squarefree m) :
    3 * A401850 m = 4 * A004016 m := by
  have hn : 0 < (m:Int) := by omega
  have h : Size (Octant (m:Int)) (count (Rep (m:Int))) := by
    refine (diagonal_size hn).congr ?_
    intro e
    exact ⟨diag_subset hn e, fun a => ⟨a.1.1.1, squarefree_normal hm sf a⟩⟩
  unfold A401850 A004016
  rw [counting_identity hn,h.eq_count]


/- Existence for all n. Reflect the rational plane of the triangle to x+y+z=0.
   The squared norm of a difference is used as a common denominator. -/

def vsub (u v : V) : V := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def scale (r : Int) (u : V) : V := ⟨r*u.x,r*u.y,r*u.z⟩
def reflect (u d : V) : V := vsub (scale (norm d) u) (scale (2*dot u d) d)

theorem dot_comm (u v : V) : dot u v = dot v u := by unfold dot; grind
theorem dot_sub (u v w : V) : dot (vsub u v) w = dot u w - dot v w := by
  simp only [vsub,dot]; grind
theorem dot_sub_r (u v w : V) : dot u (vsub v w) = dot u v - dot u w := by
  simp only [vsub,dot]; grind
theorem dot_scale (r : Int) (u v : V) : dot (scale r u) v = r * dot u v := by
  simp only [scale,dot]; grind
theorem dot_scale_r (r : Int) (u v : V) : dot u (scale r v) = r * dot u v := by
  simp only [scale,dot]; grind

theorem reflect_norm (u d : V) : norm (reflect u d) = norm u * norm d * norm d := by
  simp only [norm, reflect, dot_sub, dot_scale, dot_sub_r, dot_scale_r, dot_comm d u]
  grind

theorem reflect_plane (u p b : V) (hp : norm p = norm b) (hu : dot u p = 0) :
    dot (reflect u (vsub p b)) b = 0 := by
  simp only [reflect,norm,dot_sub,dot_scale,dot_sub_r,dot_comm b p] at *
  grind

theorem vsub_pos (u v : V) (hne : u ≠ v) : 0 < norm (vsub u v) := by
  have x := le_sq (u.x-v.x)
  have y := le_sq (u.y-v.y)
  have z := le_sq (u.z-v.z)
  have x' := le_sq (v.x-u.x)
  have y' := le_sq (v.y-u.y)
  have z' := le_sq (v.z-u.z)
  have flip (a b : Int) : (a-b)*(a-b) = (b-a)*(b-a) := by grind
  rw [flip v.x u.x] at x'
  rw [flip v.y u.y] at y'
  rw [flip v.z u.z] at z'
  have nx := sq_nonneg (u.x-v.x)
  have ny := sq_nonneg (u.y-v.y)
  have nz := sq_nonneg (u.z-v.z)
  simp only [norm,vsub,dot]
  by_cases h : u.x = v.x ∧ u.y = v.y ∧ u.z = v.z
  · cases u; cases v; simp only [V.mk.injEq, ne_eq] at hne; exact False.elim (hne h)
  · omega

theorem plane_norm (hn : 0 < n) {z : V} {d : Int}
    (perp : dot z (diag n) = 0) (len : norm z = 2*n*d*d) :
    Q z.x z.y = n*d*d := by
  have h : z.x + z.y + z.z = 0 := by
    simp only [dot,diag] at perp
    apply Int.eq_of_mul_eq_mul_right (by omega : n ≠ 0)
    grind
  have e : embed (project z) = z := by
    change V.mk z.x z.y (-z.x-z.y) = z
    rw [show -z.x-z.y = z.z by omega]
  have t := embed_norm (project z)
  rw [e,len,Int.mul_assoc,Int.mul_assoc] at t
  change 2 * (n * (d*d)) = 2 * Q z.x z.y at t
  rw [Int.mul_assoc]
  omega

theorem rational_rep (hn : 0 < n) (h : Edge n e) :
    ∃ x y d : Int, 0 < d ∧ Q x y = n*d*d := by
  by_cases he : normal e = diag n
  · exact ⟨e.1.x,e.1.y,1,by omega, by
      simpa using plane_norm (d := 1) hn (by rw [← he]; exact orthogonal e)
        (by simpa using h.1 : norm e.1 = 2*n*1*1)⟩
  let d := vsub (normal e) (diag n)
  let z := reflect e.1 d
  have eq : norm (normal e) = norm (diag n) := by
    rw [h.normal_length]
    simp only [diag,norm,dot]; grind
  have perp : dot z (diag n) = 0 := reflect_plane _ _ _ eq (orthogonal e)
  have len : norm z = 2*n*norm d*norm d := by rw [show z = reflect e.1 d from rfl,
      reflect_norm, h.1]
  exact ⟨z.x,z.y,norm d,vsub_pos _ _ he,plane_norm hn perp len⟩

/- A denominator descent for the hexagonal norm.
   Write (x,y) = d(a,b)+(r,s), with the two remainders centered.
   The line through (a,b) and (x/d,y/d) meets Q=n again with denominator Q(r,s)/d. -/

theorem centered (x d : Int) (hd : 0 < d) :
    ∃ a r : Int, x = d*a+r ∧ -d ≤ 2*r ∧ 2*r ≤ d := by
  have h := Int.emod_add_mul_ediv x d
  have lo := Int.emod_nonneg x (by omega : d ≠ 0)
  have hi := Int.emod_lt_of_pos x hd
  by_cases e : 2*(x%d) ≤ d
  · exact ⟨x/d,x%d,by omega,by omega,e⟩
  · exact ⟨x/d+1,x%d-d,by rw [Int.mul_add,Int.mul_one]; omega,by omega,by omega⟩

theorem Q_nonneg (r s : Int) : 0 ≤ Q r s := by
  have e : 2*Q r s = r*r + s*s + (r+s)*(r+s) := by unfold Q; grind
  have a := sq_nonneg r
  have b := sq_nonneg s
  have c := sq_nonneg (r+s)
  omega

theorem Q_zero (r s : Int) (h : Q r s = 0) : r = 0 ∧ s = 0 := by
  have e : 2*Q r s = r*r + s*s + (r+s)*(r+s) := by unfold Q; grind
  have a := sq_nonneg r
  have b := sq_nonneg s
  have c := sq_nonneg (r+s)
  have x : r*r = 0 := by omega
  have y : s*s = 0 := by omega
  exact ⟨or_self_iff.1 (Int.mul_eq_zero.1 x), or_self_iff.1 (Int.mul_eq_zero.1 y)⟩

theorem Q_small {d r s : Int} (hd : 0 < d)
    (rlo : -d ≤ 2*r) (rhi : 2*r ≤ d) (slo : -d ≤ 2*s) (shi : 2*s ≤ d) :
    Q r s < d*d := by
  have bound (t : Int) (lo : -d ≤ 2*t) (hi : 2*t ≤ d) : 4*(t*t) ≤ d*d := by
    have h := Int.mul_nonneg (by omega : 0 ≤ d+2*t) (by omega : 0 ≤ d-2*t)
    rw [show (d+2*t)*(d-2*t) = d*d - 4*(t*t) by grind] at h
    omega
  have br := bound r rlo rhi
  have bs := bound s slo shi
  have h := sq_nonneg (r-s)
  have eq : 2*Q r s = 3*(r*r+s*s) - (r-s)*(r-s) := by unfold Q; grind
  have hpos := Int.mul_pos hd hd
  omega

def polar (a b r s : Int) := 2*a*r + a*s + b*r + 2*b*s

theorem Q_linear (a b r s d t : Int) :
    Q (d*a+t*r) (d*b+t*s) = d*d*Q a b + d*t*polar a b r s + t*t*Q r s := by
  unfold Q polar
  grind

private theorem toNat_strict {q d : Int} (hd : 0 < d) (h : q < d) : q.toNat < d.toNat := by
  omega

theorem Q_descent (n d x y : Int) (hd : 0 < d) (h : Q x y = n*d*d) :
    ∃ a b : Int, Q a b = n := by
  obtain ⟨a,r,ex,rlo,rhi⟩ := centered x d hd
  obtain ⟨b,s,ey,slo,shi⟩ := centered y d hd
  let t := Q a b - n
  let q := -(d*t + polar a b r s)
  have qeq : Q r s = d*q := by
    rw [ex,ey] at h
    have h' := Q_linear a b r s d 1
    simp only [Int.one_mul,Int.mul_one] at h'
    unfold q t
    grind
  have qsmall : q < d := by
    have sm := Q_small hd rlo rhi slo shi
    rw [qeq] at sm
    exact Int.lt_of_mul_lt_mul_left sm (by omega)
  have qnon : 0 ≤ q := by
    have h0 := Q_nonneg r s
    rw [qeq] at h0
    by_cases hq : 0 ≤ q
    · exact hq
    have hneg := Int.mul_pos hd (by omega : 0 < -q)
    rw [Int.mul_neg] at hneg
    omega
  by_cases hq : q = 0
  · have zero := Q_zero r s (by rw [qeq,hq,Int.mul_zero])
    refine ⟨a,b,?_⟩
    rw [ex,ey,zero.1,zero.2] at h
    apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by omega : d ≠ 0) (by omega : d ≠ 0))
    unfold Q at *
    grind
  · have newrep : Q (q*a+t*r) (q*b+t*s) = n*q*q := by
      rw [Q_linear, qeq]
      have defq : q + d*t + polar a b r s = 0 := by unfold q; omega
      have deft : Q a b = n + t := by unfold t; omega
      calc
        _ = n*q*q + q*t*(q+d*t+polar a b r s) := by rw [deft]; grind
        _ = _ := by rw [defq, Int.mul_zero, Int.add_zero]
    exact Q_descent n q _ _ (by omega) newrep
termination_by d.toNat
decreasing_by exact toNat_strict hd qsmall

/-- Positivity is equivalent to membership in A003136. -/
theorem positive_iff (m : Nat) (hm : 0 < m) :
    0 < A401850 m ↔ ∃ x y : Int, x*x+x*y+y*y = (m:Int) := by
  have hn : 0 < (m:Int) := by omega
  rw [A401850, (triangle_finite _).positive]
  constructor
  · rintro ⟨_,u,v,w,h,_⟩
    obtain ⟨x,y,d,hd,e⟩ := rational_rep hn h.edge
    exact Q_descent _ d x y hd e
  · rintro ⟨x,y,h⟩
    have e : Rep (m:Int) (x,y) := h
    exact ⟨_, (fromRep_diag e).1.face⟩

#print axioms edge_count
#print axioms divisible_by_eight
#print axioms lower_bound
#print axioms squarefree_count
#print axioms positive_iff

end Lattice

