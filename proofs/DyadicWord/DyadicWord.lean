/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  The dyadic gap-word conjecture for (-t,t+1), t=2^e-2, e≥2.
  Hoang Xuan Thanh, Greedy sequences avoiding linear expressions,
  Volume I, version 2.1, Chapter 6, section on the words G_e.
  Positions in the word are measured in distance from the first term 1.
-/
module
public import ForwardWindows

@[expose] public section
namespace Dyadic
open Forward (Stream gap)
noncomputable section

abbrev Word := List ℕ
variable {w v u : Word} {b x y z g h i j k p m n r q t d e N T : ℕ} {a : Stream}

/-- The interval of length g starting at x occurs when the word
    of consecutive gaps is laid out with its first term at b. -/
def Tile : Word → ℕ → ℕ → ℕ → Prop
  | [], _, _, _ => False
  | h :: w, b, x, g => (x=b ∧ g=h) ∨ Tile w (b+h) x g

def Hole (w : Word) (b y : ℕ) := ∃ x g, Tile w b x g ∧ x < y ∧ y < x+g

theorem tile_join : Tile (w++v) b x g ↔ Tile w b x g ∨ Tile v (b+w.sum) x g := by
  induction w generalizing b with
  | nil => simp [Tile]
  | cons h w ih =>
    rw [List.cons_append,Tile,Tile,ih,List.sum_cons,Nat.add_assoc,or_assoc]

theorem hole_join : Hole (w++v) b y ↔ Hole w b y ∨ Hole v (b+w.sum) y := by
  constructor
  · rintro ⟨x,g,atx,lo,hi⟩
    rcases tile_join.mp atx with l | r
    · exact .inl ⟨x,g,l,lo,hi⟩
    · exact .inr ⟨x,g,r,lo,hi⟩
  · rintro (⟨x,g,atx,lo,hi⟩ | ⟨x,g,atx,lo,hi⟩)
    · exact ⟨x,g,tile_join.mpr (.inl atx),lo,hi⟩
    · exact ⟨x,g,tile_join.mpr (.inr atx),lo,hi⟩

theorem Tile.range (l : Tile w b x g) : b ≤ x ∧ x+g ≤ b+w.sum := by
  induction w generalizing b with
  | nil => exact False.elim l
  | cons h w ih =>
    rw [Tile] at l
    rw [List.sum_cons]
    rcases l with ⟨rfl,rfl⟩ | e
    · omega
    · have := ih e; omega

def Positive (w : Word) := ∀ g ∈ w, 0 < g

theorem Tile.pos (l : Tile w b x g) (pos : Positive w) : 0 < g := by
  induction w generalizing b with
  | nil => exact False.elim l
  | cons h w ih =>
    rw [Tile] at l
    rcases l with ⟨_,rfl⟩ | e
    · exact pos _ (by simp)
    · exact ih e (fun z hz => pos _ (by simp [hz]))

theorem Tile.order (l : Tile w b x g) (r : Tile w b y h) (pos : Positive w) (le : x ≤ y) :
    (x=y ∧ g=h) ∨ x+g ≤ y := by
  induction w generalizing b with
  | nil => exact False.elim l
  | cons f w ih =>
    rw [Tile] at l r
    rcases l with l | l <;> rcases r with r | r
    · omega
    · have := r.range; omega
    · have := l.range
      have := pos f (by simp)
      omega
    · exact ih l r (fun z hz => pos _ (by simp [hz]))

theorem tile_move (k : ℕ) : Tile w (k+b) (k+x) g ↔ Tile w b x g := by
  induction w generalizing b with
  | nil => simp [Tile]
  | cons h w ih => rw [Tile,Tile,Nat.add_left_cancel_iff,Nat.add_assoc,ih]

theorem hole_move (l : Hole w b y) (k : ℕ) : Hole w (k+b) (k+y) := by
  obtain ⟨x,g,r,lo,hi⟩ := l
  exact ⟨k+x,g,(tile_move k).mpr r,by omega,by omega⟩

def copies (n : ℕ) (w : Word) : Word :=
  match n with
  | 0 => []
  | k+1 => w ++ copies k w

theorem sum_copies (n : ℕ) (w : Word) : (copies n w).sum = n*w.sum := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.sum_append,ih,Nat.succ_mul,Nat.add_comm]

theorem length_copies (n : ℕ) (w : Word) : (copies n w).length = n*w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem tile_copies : Tile (copies n w) b x g ↔
    ∃ i < n, Tile w (b+i*w.sum) x g := by
  induction n generalizing b with
  | zero => simp [copies,Tile]
  | succ n ih =>
    rw [copies,tile_join,ih]
    constructor
    · rintro (base | ⟨i,il,at_i⟩)
      · exact ⟨0,by omega,by simpa⟩
      · exact ⟨i+1,by omega,by rw [show b+(i+1)*w.sum=b+w.sum+i*w.sum by ring]; exact at_i⟩
    · rintro ⟨_ | i,il,at_i⟩
      · exact .inl (by simpa using at_i)
      · exact .inr ⟨i,by omega,by rw [show b+w.sum+i*w.sum=b+(i+1)*w.sum by ring]; exact at_i⟩

theorem hole_copies : Hole (copies n w) b y ↔
    ∃ i < n, Hole w (b+i*w.sum) y := by
  constructor
  · rintro ⟨x,g,atx,lo,hi⟩
    obtain ⟨i,il,at_i⟩ := tile_copies.mp atx
    exact ⟨i,il,x,g,at_i,lo,hi⟩
  · rintro ⟨i,il,x,g,at_i,lo,hi⟩
    exact ⟨x,g,tile_copies.mpr ⟨i,il,at_i⟩,lo,hi⟩

/-- A single word is a certificate when every mark hits a hole in
    this copy or the next, and every hole has a source in this copy. -/
structure Certificate (T : ℕ) (w : Word) : Prop where
  large : 1 < T
  pos : Positive w
  sound : ∀ {x g}, Tile w 0 x g →
    Hole w 0 (x+T*g) ∨ ∃ z, x+T*g = w.sum+z ∧ Hole w 0 z
  full : ∀ {y}, Hole w 0 y → ∃ x g, Tile w 0 x g ∧ x+T*g=y

def At (w : Word) (x g : ℕ) := ∃ k, Tile w (k*w.sum) x g
def Inside (w : Word) (y : ℕ) := ∃ x g, At w x g ∧ x < y ∧ y < x+g

theorem At.pos (a : At w x g) (p : Positive w) : 0 < g := by
  obtain ⟨_,l⟩ := a
  exact l.pos p

theorem At.order (l : At w x g) (r : At w y h) (p : Positive w) (le : x ≤ y) :
    (x=y ∧ g=h) ∨ x+g ≤ y := by
  obtain ⟨i,lt⟩ := l
  obtain ⟨j,rt⟩ := r
  have lb := lt.range
  have rb := rt.range
  rcases lt_trichotomy i j with a | b | c
  · have step := Nat.mul_le_mul_right w.sum (show i+1 ≤ j from a)
    rw [Nat.succ_mul] at step
    omega
  · subst j; exact lt.order rt p le
  · have step := Nat.mul_le_mul_right w.sum (show j+1 ≤ i from c)
    rw [Nat.succ_mul] at step
    have := rt.pos p
    omega

theorem At.clear_end (l : At w x g) (p : Positive w) : ¬ Inside w (x+g) := by
  rintro ⟨y,h,r,lo,hi⟩
  rcases le_total x y with le | ge
  · have := l.order r p le
    omega
  · have := r.order l p ge
    omega

theorem move_tile (l : Tile w b x g) : Tile w 0 (x-b) g := by
  apply (tile_move b).mp
  rw [Nat.add_zero,Nat.add_sub_of_le l.range.1]
  exact l

theorem Hole.inside (l : Hole w 0 y) (k : ℕ) : Inside w (k*w.sum+y) := by
  obtain ⟨x,g,t,lo,hi⟩ := l
  exact ⟨k*w.sum+x,g,⟨k,by simpa only [Nat.add_zero] using (tile_move (k*w.sum)).mpr t⟩,
    by omega,by omega⟩

theorem Certificate.excludes (c : Certificate T w) (l : At w x g) :
    Inside w (x+T*g) := by
  obtain ⟨k,t⟩ := l
  have le := t.range.1
  rcases c.sound (move_tile t) with miss | ⟨z,eq,miss⟩
  · rw [show x+T*g=k*w.sum+(x-k*w.sum+T*g) by omega]
    exact miss.inside k
  · rw [show x+T*g=(k+1)*w.sum+z by rw [Nat.succ_mul]; omega]
    exact miss.inside (k+1)

theorem Certificate.covers (c : Certificate T w) (l : Inside w y) :
    ∃ x g, At w x g ∧ x+T*g=y := by
  obtain ⟨x,g,⟨k,t⟩,lo,hi⟩ := l
  have le := t.range.1
  have loc : Hole w 0 (y-k*w.sum) :=
    ⟨x-k*w.sum,g,move_tile t,by omega,by omega⟩
  obtain ⟨z,h,at_z,eq⟩ := c.full loc
  exact ⟨k*w.sum+z,h,⟨k,by simpa only [Nat.add_zero] using (tile_move (k*w.sum)).mpr at_z⟩,
    by omega⟩


/-- The form associated with T is (1-T,T). Its forbidden value is
    the left endpoint plus T times the gap. -/
def pair (T : ℕ) (ht : 1 < T) : Forward.Rule where
  r := 1
  b := fun _ => T-1
  hr := by omega
  active := by simp; omega

theorem pair_mark (ht : 1 < T) (run : (pair T ht).Run a) (j : ℕ) :
    (pair T ht).mark a j = a j + T*gap a j := by
  have sum : (pair T ht).charge a j = (T-1)*gap a j := by
    simp [Forward.Rule.charge,pair]
  rw [Forward.Rule.mark,sum]
  change a (j+1) + _ = _
  rw [← run.add j,show T*gap a j=gap a j+(T-1)*gap a j by
    calc
      _ = ((T-1)+1)*gap a j := by rw [Nat.sub_add_cancel (by omega : 1 ≤ T)]
      _ = _ := by ring]
  omega

structure Before (w : Word) (a : Stream) (n b : ℕ) : Prop where
  now : a n = b+1
  past : ∀ j < n, ∃ x, a j=x+1 ∧ At w x (gap a j)
  seen : ∀ {x g}, x < b → At w x g → ∃ i < n, a i=x+1 ∧ gap a i=g

theorem Certificate.step (c : Certificate T w) (run : (pair T c.large).Run a)
    (past : Before w a n b) (now : At w b g) :
    gap a n = g ∧ Before w a (n+1) (b+g) := by
  have term := past.now
  have eq := run.add n
  have pos := run.pos n
  have size := now.pos c.pos
  have actual : gap a n = g := by
    apply le_antisymm
    · have free : (pair T c.large).Allowed a n (b+g+1) := by
        refine ⟨by omega,?_⟩
        rintro ⟨j,lt,hit⟩
        obtain ⟨x,ax,edge⟩ := past.past j lt
        rw [pair_mark _ run] at hit
        have miss := c.excludes edge
        rw [show x+T*gap a j=b+g by omega] at miss
        exact now.clear_end c.pos miss
      have := run.least _ _ free
      omega
    · by_contra early
      have skip : Inside w (b+gap a n) := ⟨b,g,now,by omega,by omega⟩
      obtain ⟨x,h,source,mark⟩ := c.covers skip
      have before : x < b := by
        by_contra fail
        have either := now.order source c.pos (by omega)
        have scale := Nat.le_mul_of_pos_left h (show 0 < T by have := c.large; omega)
        omega
      obtain ⟨j,lt,aj,gj⟩ := past.seen before source
      apply (run.accepts n).2
      refine ⟨j,lt,?_⟩
      rw [pair_mark _ run,gj]
      omega
  refine ⟨actual,⟨?_,?_,?_⟩⟩
  · omega
  · intro j lt
    by_cases prev : j < n
    · exact past.past j prev
    · rw [show j=n by omega,actual]
      exact ⟨b,term,now⟩
  · intro x h lt next
    by_cases prev : x < b
    · obtain ⟨j,jl,p⟩ := past.seen prev next
      exact ⟨j,by omega,p⟩
    · have := now.order next c.pos (by omega)
      exact ⟨n,by omega,by omega,by omega⟩

def Reads (a : Stream) (n : ℕ) : Word → Prop
  | [] => True
  | g :: w => gap a n = g ∧ Reads a (n+1) w

theorem Certificate.follow (c : Certificate T w) (run : (pair T c.large).Run a)
    (past : Before w a n b) (seg : ∀ {x g}, Tile v b x g → At w x g) :
    Reads a n v ∧ Before w a (n+v.length) (b+v.sum) := by
  induction v generalizing b n with
  | nil => simpa [Reads]
  | cons g v ih =>
    obtain ⟨actual,next⟩ := c.step run past (seg (x:=b) (g:=g) (by rw [Tile]; exact .inl ⟨rfl,rfl⟩))
    have cont : ∀ {x h}, Tile v (b+g) x h → At w x h :=
      fun e => seg (by rw [Tile]; exact .inr e)
    obtain ⟨tail,done⟩ := ih next cont
    rw [Reads,List.length_cons,List.sum_cons,show n+(v.length+1)=n+1+v.length by omega,
      ← Nat.add_assoc]
    exact ⟨⟨actual,tail⟩,done⟩

theorem Certificate.repeated (c : Certificate T w) (run : (pair T c.large).Run a)
    (k : ℕ) : Reads a (k*w.length) w ∧ a (k*w.length) = k*w.sum+1 := by
  have start (k : ℕ) : Before w a (k*w.length) (k*w.sum) := by
    induction k with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_mul]
      exact ⟨run.start,fun j lt => by omega,fun {x g} lt => by omega⟩
    | succ k ih =>
      rw [Nat.succ_mul,Nat.succ_mul]
      exact (c.follow (v:=w) run ih (fun e => ⟨k,e⟩)).2
  exact ⟨(c.follow (v:=w) run (start k) (fun e => ⟨k,e⟩)).1,(start k).now⟩


/- The dyadic blocks. All groups use a common spatial width 2N-3. -/

def ones (d g : ℕ) : Word := List.replicate (d-2) 1 ++ [g]
def part (d q : ℕ) : Word :=
  (copies (q-1) (ones d 2) ++ ones d (d-1)) ++ copies (q-1) [1,d-1]

theorem sum_ones (d g : ℕ) : (ones d g).sum = d-2+g := by
  simp [ones,List.sum_replicate]

theorem tile_units : Tile (List.replicate n 1) b x g ↔
    ∃ j < n, x=b+j ∧ g=1 := by
  induction n generalizing b with
  | zero => simp [Tile]
  | succ n ih =>
    rw [List.replicate_succ,Tile,ih]
    constructor
    · rintro (start | ⟨j,hj,jx,jg⟩)
      · exact ⟨0,by omega,start⟩
      · exact ⟨j+1,by omega,by omega,jg⟩
    · rintro ⟨_ | j,le,ex,eg⟩
      · exact .inl ⟨ex,eg⟩
      · exact .inr ⟨j,by omega,by omega,eg⟩

theorem tile_ones : Tile (ones d h) b x g ↔
    (∃ j < d-2, x=b+j ∧ g=1) ∨ (x=b+(d-2) ∧ g=h) := by
  rw [ones,tile_join,tile_units]
  simp [List.sum_replicate,Tile]

structure Row (N d q : ℕ) : Prop where
  d4 : 4 ≤ d
  q1 : 1 ≤ q
  eq : q*d = N

theorem Row.last (a : Row N d q) : (q-1)*d+d=N := by
  have := a.q1
  conv => lhs; rhs; rw [← Nat.one_mul d]
  rw [← Nat.add_mul,Nat.sub_add_cancel a.q1,a.eq]

theorem Row.prefix_span (a : Row N d q) :
    ((copies (q-1) (ones d 2)) ++ ones d (d-1)).sum = N+d-3 := by
  have := a.d4
  rw [List.sum_append,sum_copies,sum_ones,sum_ones,show d-2+2=d by omega]
  have := a.last
  omega

theorem Row.span (a : Row N d q) : (part d q).sum = 2*N-3 := by
  have := a.d4
  have := a.last
  rw [part,List.sum_append,a.prefix_span,sum_copies,
    show ([1,d-1] : List ℕ).sum=d by simp; omega]
  omega

theorem Row.size (a : Row N d q) : (part d q).length = N+q-2 := by
  have := a.d4
  have := a.q1
  have mul : (q-1)*(d-1)+(q-1)= (q-1)*d := by
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right (q-1) (by omega : 0 < d)
    omega
  have := a.last
  have len (g : ℕ) : (ones d g).length = d-1 := by simp [ones]; omega
  rw [part,List.length_append,List.length_append,length_copies,length_copies,len,len]
  change (q-1)*(d-1)+(d-1)+(q-1)*2 = N+q-2
  omega


theorem Row.tiles (a : Row N d q) (b x g : ℕ) : Tile (part d q) b x g ↔
    (∃ i < q, ∃ j < d-2, x=b+i*d+j ∧ g=1) ∨
    (∃ i < q-1, x=b+i*d+(d-2) ∧ g=2) ∨
    (∃ i < q-1, x=b+(N-1)+i*d+(d-2) ∧ g=1) ∨
    (∃ i < q, x=b+(N-2)+i*d ∧ g=d-1) := by
  have := a.d4
  have := a.q1
  have := a.last
  have two : (ones d 2).sum = d := by rw [sum_ones]; omega
  have short : ([1,d-1] : List ℕ).sum = d := by simp; omega
  have ends (z : ℕ) : Tile [1,d-1] z x g ↔ (x=z ∧ g=1) ∨ (x=z+1 ∧ g=d-1) := by
    simp [Tile]
  rw [part,tile_join,a.prefix_span,tile_join,sum_copies,tile_copies,tile_copies,
    two,short,tile_ones]
  simp_rw [tile_ones,ends]
  constructor
  · rintro ((⟨i,hi,⟨j,hj,ex,eg⟩ | ⟨ex,eg⟩⟩ | ⟨j,hj,ex,eg⟩ | ⟨ex,eg⟩) |
      ⟨i,hi,⟨ex,eg⟩ | ⟨ex,eg⟩⟩)
    · exact .inl ⟨i,by omega,j,hj,ex,eg⟩
    · exact .inr (.inl ⟨i,hi,ex,eg⟩)
    · exact .inl ⟨q-1,by omega,j,hj,ex,eg⟩
    · exact .inr (.inr (.inr ⟨0,by omega,by rw [Nat.zero_mul]; omega,eg⟩))
    · exact .inr (.inr (.inl ⟨i,hi,by omega,eg⟩))
    · exact .inr (.inr (.inr ⟨i+1,by omega,by rw [Nat.succ_mul]; omega,eg⟩))
  · rintro (⟨i,hi,j,hj,ex,eg⟩ | ⟨i,hi,ex,eg⟩ | ⟨i,hi,ex,eg⟩ | ⟨i,hi,ex,eg⟩)
    · by_cases prev : i < q-1
      · exact .inl (.inl ⟨i,prev,.inl ⟨j,hj,ex,eg⟩⟩)
      · rw [show i=q-1 by omega] at ex
        exact .inl (.inr (.inl ⟨j,hj,ex,eg⟩))
    · exact .inl (.inl ⟨i,hi,.inr ⟨ex,eg⟩⟩)
    · exact .inr ⟨i,hi,.inl ⟨by omega,eg⟩⟩
    · cases i with
      | zero =>
        rw [Nat.zero_mul] at ex
        exact .inl (.inr (.inr ⟨by omega,eg⟩))
      | succ i =>
        rw [Nat.succ_mul] at ex
        exact .inr ⟨i,by omega,.inr ⟨by omega,eg⟩⟩

theorem Row.holes (a : Row N d q) (b y : ℕ) : Hole (part d q) b y ↔
    (∃ i < q-1, y=b+i*d+(d-1)) ∨
    (∃ i < q, ∃ j < d-2, y=b+(N-1)+i*d+j) := by
  have := a.d4
  have := a.last
  constructor
  · rintro ⟨x,g,t,lo,hi⟩
    rcases (a.tiles _ _ _).mp t with
      ⟨i,il,j,jl,ex,eg⟩ | ⟨i,il,ex,eg⟩ | ⟨i,il,ex,eg⟩ | ⟨i,il,ex,eg⟩
    · omega
    · exact .inl ⟨i,il,by omega⟩
    · omega
    · exact .inr ⟨i,il,y-(x+1),by omega,by omega⟩
  · rintro (⟨i,il,eq⟩ | ⟨i,il,j,jl,eq⟩)
    · exact ⟨b+i*d+(d-2),2,(a.tiles _ _ _).mpr (.inr (.inl ⟨i,il,rfl,rfl⟩)),by omega,by omega⟩
    · exact ⟨b+(N-2)+i*d,d-1,(a.tiles _ _ _).mpr (.inr (.inr (.inr ⟨i,il,rfl,rfl⟩))),
        by omega,by omega⟩


/-- At recursion depth h the current width parameter is 2^(h+1).
    It halves while the number q of subblocks doubles. -/
def width (N : ℕ) := 2*N-3
def tower : ℕ → ℕ → Word
  | 0, q => List.replicate (q-1) 2
  | h+1, q => copies (2^(h+1)) (part (2^(h+2)) q) ++ tower h (2*q)

def stage (e : ℕ) := tower (e-1) 1

structure Frame (N h q : ℕ) : Prop where
  q1 : 1 ≤ q
  eq : q*2^(h+1) = N

theorem Frame.nondeg (a : Frame N h q) : 2^(h+1) ≤ N := by
  rw [← a.eq]
  exact Nat.le_mul_of_pos_left _ a.q1

theorem Frame.half (a : Frame N h q) : q*2^h = N/2 := by
  have eq := a.eq
  rw [pow_succ,← Nat.mul_assoc] at eq
  omega

theorem Frame.row (a : Frame N (h+1) q) : Row N (2^(h+2)) q := by
  refine ⟨?_,a.q1,a.eq⟩
  have pos : 0 < (2:ℕ)^h := by positivity
  rw [pow_succ,pow_succ]
  omega

theorem Frame.lower (a : Frame N (h+1) q) : Frame N h (2*q) := by
  refine ⟨by have := a.q1; omega,?_⟩
  have eq := a.eq
  rw [pow_succ] at eq
  rw [← eq]
  ring

theorem Frame.shift (a : Frame N (h+1) q) :
    (N-2^(h+2))*width N + 2^(h+1)*(part (2^(h+2)) q).sum =
      (N-2^(h+1))*width N := by
  have le := a.nondeg
  rw [show (part (2^(h+2)) q).sum = width N from a.row.span,← Nat.add_mul]
  rw [pow_succ] at le ⊢
  congr 1
  omega

theorem Frame.span (a : Frame N h q) :
    (tower h q).sum = (2^(h+1)-2)*width N+(N-2) := by
  induction h generalizing q with
  | zero =>
    have eq := a.eq
    rw [tower,List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
    rw [pow_one] at eq ⊢
    omega
  | succ h ih =>
    have pos : 0 < (2:ℕ)^h := by positivity
    have le : 2 ≤ (2:ℕ)^(h+1) := by rw [pow_succ]; omega
    rw [tower,List.sum_append,sum_copies,ih a.lower,
      show (part (2^(h+2)) q).sum = width N from a.row.span,← Nat.add_assoc,← Nat.add_mul]
    rw [show (2:ℕ)^(h+1)+(2^(h+1)-2)=2^(h+1+1)-2 by rw [pow_succ 2 (h+1)]; omega]

theorem Frame.size (a : Frame N h q) :
    (tower h q).length+1 = (2^(h+1)-2)*(N-2)+(h+1)*(N/2) := by
  induction h generalizing q with
  | zero =>
    have eq := a.half
    have := a.q1
    rw [tower,List.length_replicate,pow_one,Nat.sub_self,Nat.zero_mul,zero_add,show (0:ℕ)+1=1 from rfl,Nat.one_mul]
    rw [pow_zero,Nat.mul_one] at eq
    omega
  | succ h ih =>
    have pos : 0 < (2:ℕ)^h := by positivity
    have le : 2 ≤ (2:ℕ)^(h+1) := by rw [pow_succ]; omega
    have n4 : 4 ≤ N := a.row.d4.trans a.nondeg
    rw [tower,List.length_append,length_copies,a.row.size,Nat.add_assoc,ih a.lower]
    rw [show N+q-2=N-2+q by omega,Nat.mul_add,Nat.mul_comm (2^(h+1)) q,a.half]
    rw [show 2^(h+1+1)-2=(2^(h+1)-2)+2^(h+1) by rw [pow_succ 2 (h+1)]; omega]
    ring


/-- A block indexed by b belongs to level k when its remaining
    distance N-b is in (2^k,2^(k+1)]. -/
structure Level (N k b q : ℕ) : Prop where
  kp : 1 ≤ k
  qp : 1 ≤ q
  eq : q*2^(k+1) = N
  lo : N ≤ b+2^(k+1)
  hi : b+2^k < N

theorem Level.row (c : Level N k b q) : Row N (2^(k+1)) q := by
  have d := c.kp
  cases k with
  | zero => omega
  | succ k => exact Frame.row ⟨c.qp,c.eq⟩

theorem Frame.tiles (a : Frame N h q) (x g : ℕ) :
    Tile (tower h q) ((N-2^(h+1))*width N) x g ↔
    Tile (List.replicate (N/2-1) 2) ((N-2)*width N) x g ∨
    ∃ k b p, k ≤ h ∧ Level N k b p ∧ Tile (part (2^(k+1)) p) (b*width N) x g := by
  induction h generalizing q with
  | zero =>
    have half := a.half
    rw [pow_zero,Nat.mul_one] at half
    rw [tower,pow_one,half]
    refine ⟨Or.inl,?_⟩
    rintro (base | ⟨k,b,p,le,c,_⟩)
    · exact base
    · have := c.kp
      omega
  | succ h ih =>
    have le := a.nondeg
    have sp : (part (2^(h+2)) q).sum = width N := a.row.span
    rw [tower,tile_join,sum_copies,a.shift,ih a.lower,tile_copies,sp]
    constructor
    · rintro (⟨i,il,tx⟩ | tail | ⟨k,b,p,kl,r,t⟩)
      · refine .inr ⟨h+1,N-2^(h+1+1)+i,q,le_rfl,⟨by omega,a.q1,a.eq,by omega,?_⟩,?_⟩
        · rw [pow_succ 2 (h+1)] at le ⊢
          omega
        · rw [Nat.add_mul]
          exact tx
      · exact .inl tail
      · exact .inr ⟨k,b,p,by omega,r,t⟩
    · rintro (tail | ⟨k,b,p,kl,r,t⟩)
      · exact .inr (.inl tail)
      by_cases old : k ≤ h
      · exact .inr (.inr ⟨k,b,p,old,r,t⟩)
      have hk : k=h+1 := by omega
      subst k
      have eq : p=q := Nat.eq_of_mul_eq_mul_right
        (show 0 < 2^(h+1+1) by positivity) (r.eq.trans a.eq.symm)
      subst p
      have lo := r.lo
      have hi := r.hi
      refine .inl ⟨b-(N-2^(h+1+1)),?_,?_⟩
      · rw [pow_succ 2 (h+1)] at le ⊢
        omega
      · rw [← Nat.add_mul,Nat.add_sub_of_le (show N-2^(h+1+1) ≤ b by omega)]
        exact t


theorem tail_tiles (m b x g : ℕ) : Tile (List.replicate m 2) b x g ↔
    ∃ i < m, x=b+2*i ∧ g=2 := by
  induction m generalizing b with
  | zero => simp [Tile]
  | succ m ih =>
    rw [List.replicate_succ,Tile,ih]
    constructor
    · rintro (⟨ex,eg⟩ | ⟨i,il,ex,eg⟩)
      · exact ⟨0,by omega,by omega,eg⟩
      · exact ⟨i+1,by omega,by omega,eg⟩
    · rintro ⟨_ | i,il,ex,eg⟩
      · exact .inl ⟨by omega,eg⟩
      · exact .inr ⟨i,by omega,by omega,eg⟩

structure Setup (e N : ℕ) : Prop where
  e2 : 2 ≤ e
  eq : 2^e=N

theorem Setup.n4 (s : Setup e N) : 4 ≤ N := by
  rw [← s.eq]
  exact Nat.pow_le_pow_right (by omega : 0 < (2:ℕ)) s.e2

theorem Setup.frame (s : Setup e N) : Frame N (e-1) 1 := by
  refine ⟨le_rfl,?_⟩
  rw [Nat.one_mul,Nat.sub_add_cancel (by have := s.e2; omega : 1 ≤ e),s.eq]

theorem Setup.even (s : Setup e N) : 2*(N/2)=N := by
  have eq := s.frame.eq
  have half := s.frame.half
  rw [pow_succ,← Nat.mul_assoc,half] at eq
  omega

theorem Setup.span (s : Setup e N) : (stage e).sum = (N-2)*width N+(N-2) := by
  rw [stage,s.frame.span,Nat.sub_add_cancel (by have := s.e2; omega : 1 ≤ e),s.eq]

theorem Setup.span_eq (s : Setup e N) : (stage e).sum = 2*(N-2)*(N-1) := by
  have := s.n4
  rw [s.span,← Nat.mul_add_one,show width N+1=2*(N-1) by unfold width; omega]
  ring

theorem Setup.length_eq (s : Setup e N) :
    (stage e).length = (N-2)*(N-1)+(e-2)*2^(e-1)+1 := by
  have eq := s.frame.size
  have half := s.frame.half
  have := s.n4
  have := s.even
  have := s.e2
  rw [Nat.one_mul] at half
  rw [Nat.sub_add_cancel (by omega : 1 ≤ e),s.eq] at eq
  rw [stage,half,show N-1=N-2+1 by omega,Nat.mul_add,Nat.mul_one]
  have shift : e*(N/2) = (e-2)*(N/2) + 2*(N/2) := by
    rw [← Nat.add_mul,Nat.sub_add_cancel s.e2]
  omega

theorem Setup.tiles (s : Setup e N) (x g : ℕ) : Tile (stage e) 0 x g ↔
    (∃ i < N/2-1, x=(N-2)*width N+2*i ∧ g=2) ∨
    ∃ k b q, Level N k b q ∧ Tile (part (2^(k+1)) q) (b*width N) x g := by
  have all := s.frame.tiles x g
  have := s.e2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ e),s.eq,Nat.sub_self,Nat.zero_mul,tail_tiles] at all
  rw [stage,all]
  apply or_congr_right
  constructor
  · rintro ⟨k,b,q,_,lev,tx⟩
    exact ⟨k,b,q,lev,tx⟩
  · rintro ⟨k,b,q,lev,tx⟩
    have le : 2^(k+1) ≤ (2:ℕ)^e := by
      rw [s.eq,← lev.eq]
      exact Nat.le_mul_of_pos_left _ lev.qp
    have := (Nat.pow_le_pow_iff_right (by omega : 1 < (2:ℕ))).mp le
    exact ⟨k,b,q,by omega,lev,tx⟩

theorem Setup.holes (s : Setup e N) (y : ℕ) : Hole (stage e) 0 y ↔
    (∃ i < N/2-1, y=(N-2)*width N+2*i+1) ∨
    ∃ k b q, Level N k b q ∧ Hole (part (2^(k+1)) q) (b*width N) y := by
  constructor
  · rintro ⟨x,g,t,lo,hi⟩
    rcases (s.tiles _ _).mp t with ⟨i,il,eq,eg⟩ | ⟨k,b,q,l,tx⟩
    · exact .inl ⟨i,il,by omega⟩
    · exact .inr ⟨k,b,q,l,x,g,tx,lo,hi⟩
  · rintro (⟨i,il,eq⟩ | ⟨k,b,q,l,x,g,t,lo,hi⟩)
    · exact ⟨(N-2)*width N+2*i,2,(s.tiles _ _).mpr (.inl ⟨i,il,rfl,rfl⟩),by omega,by omega⟩
    · exact ⟨x,g,(s.tiles _ _).mpr (.inr ⟨k,b,q,l,t⟩),lo,hi⟩


theorem dyadic_interval (p : 2 < z) (cap : z ≤ 2^e) :
    ∃ k, 1 ≤ k ∧ 2^k < z ∧ z ≤ 2^(k+1) := by
  induction e with
  | zero => simp at cap; omega
  | succ e ih =>
    by_cases lo : z ≤ 2^e
    · exact ih lo
    · have ep : 1 ≤ e := by
        by_contra small
        rw [show e=0 by omega] at cap
        simp at cap
        omega
      exact ⟨e,ep,by omega,cap⟩

theorem Setup.split (s : Setup e N) (le : 2^(k+1) ≤ N) :
    ∃ q, 1 ≤ q ∧ q*2^(k+1)=N := by
  have := s.n4
  rw [← s.eq] at le
  have exp := (Nat.pow_le_pow_iff_right (by omega : 1 < (2:ℕ))).mp le
  refine ⟨2^(e-(k+1)),show 1 ≤ 2^(e-(k+1)) from Nat.succ_le_of_lt (by positivity),?_⟩
  rw [← pow_add,Nat.sub_add_cancel exp,s.eq]

theorem Setup.locate (s : Setup e N) (le : b+2 < N) :
    ∃ k q, Level N k b q := by
  obtain ⟨k,kp,lo,hi⟩ := dyadic_interval (show 2 < N-b by omega)
    (show N-b ≤ 2^e by rw [s.eq]; omega)
  have pc : 2^(k+1) ≤ N := by
    have exp : k < e := by
      by_contra bad
      have := Nat.pow_le_pow_right (by omega : 0 < (2:ℕ)) (show e ≤ k by omega)
      rw [s.eq] at this
      omega
    rw [← s.eq]
    exact Nat.pow_le_pow_right (by omega : 0 < (2:ℕ)) exp
  obtain ⟨q,qp,eq⟩ := s.split pc
  exact ⟨k,q,kp,qp,eq,by omega,by omega⟩


/-- The complete left-hole test at a level. -/
theorem Row.left (a : Row N d q) (lt : z+1 < N) (dv : d ∣ z+1) (b : ℕ) :
    Hole (part d q) b (b+z) := by
  apply (a.holes _ _).mpr
  obtain ⟨_ | j,eq⟩ := dv
  · rw [Nat.mul_zero] at eq
    omega
  · have prod : (j+1)*d < q*d := by rw [Nat.mul_comm (j+1),← eq,a.eq]; exact lt
    have less := lt_of_mul_lt_mul_right prod (Nat.zero_le d)
    rw [Nat.mul_comm d,Nat.succ_mul] at eq
    have := a.d4
    exact .inl ⟨j,by omega,by omega⟩

theorem Setup.left (s : Setup e N) (kp : 1 ≤ k) (target : N ≤ b+2^k)
    (last : b ≤ N-2) (small : z < N-2) (dv : 2^k ∣ z+1) :
    Hole (stage e) 0 (b*width N+z) := by
  apply (s.holes _).mpr
  by_cases tail : b=N-2
  · have div2 : 2 ∣ z+1 := dvd_trans
      (show (2:ℕ)^1 ∣ 2^k from pow_dvd_pow _ kp) dv
    have := s.even
    obtain ⟨i,eq⟩ := div2
    rw [tail]
    exact .inl ⟨i-1,by omega,by omega⟩
  · have := s.n4
    obtain ⟨j,q,lev⟩ := s.locate (by omega : b+2<N)
    have le : j+1 ≤ k := by
      by_contra fail
      have greater := Nat.pow_le_pow_right (by omega : 0 < (2:ℕ)) (show k ≤ j by omega)
      have := lev.hi
      omega
    exact .inr ⟨j,b,q,lev,lev.row.left (by omega : z+1<N) (dvd_trans (pow_dvd_pow _ le) dv) _⟩

theorem Setup.first_right (s : Setup e N) (small : z < N-2) :
    Hole (stage e) 0 (N-1+z) := by
  have e2 := s.e2
  have ed : 2^(e-1+1) = N := by rw [Nat.sub_add_cancel (by omega : 1 ≤ e),s.eq]
  have lev : Level N (e-1) 0 1 := by
    have p : 0 < (2:ℕ)^(e-1) := by positivity
    refine ⟨by omega,le_rfl,by rw [Nat.one_mul,ed],by omega,?_⟩
    rw [pow_succ] at ed
    omega
  apply (s.holes _).mpr
  refine .inr ⟨e-1,0,1,lev,(lev.row.holes _ _).mpr (.inr ⟨0,by omega,z,?_,?_⟩)⟩
  · rw [ed]; exact small
  · simp

theorem Level.small (lev : Level N k b q) : b+2 < N := by
  have p := Nat.pow_le_pow_right (by omega : 0 < (2:ℕ)) lev.kp
  rw [pow_one] at p
  have := lev.hi
  omega

theorem Setup.next_left (s : Setup e N) (lev : Level N k b q) (il : i < q-1) :
    Hole (stage e) 0 ((b+1)*width N+(i*2^(k+1)+(2^(k+1)-1))) := by
  have := lev.row.last
  have := lev.row.d4
  have := lev.lo
  have := lev.small
  have prev := Nat.mul_le_mul_right (2^(k+1)) (show i+1 ≤ q-1 from il)
  rw [Nat.succ_mul] at prev
  apply s.left (k := k+1) (by omega) (by omega) (by omega) (by omega)
  exact ⟨i+1,by rw [Nat.mul_comm _ (i+1),Nat.succ_mul]; omega⟩


/-- A long gap jumps forward by exactly half the level parameter
    in block numbers. Its new left coordinate is an odd multiple
    of half the parameter, minus one. -/
theorem jump (hn : 4 ≤ N) (_hk : 1 ≤ k) (i b : ℕ) :
    b*width N+(N-2)+i*2^(k+1)+(N-1)*(2^(k+1)-1) =
      (b+2^k)*width N + (i*2^(k+1)+(2^k-1)) := by
  have p : 0 < (2:ℕ)^k := by positivity
  have eq : (N-2)+(N-1)*(2^(k+1)-1) = 2^k*width N+(2^k-1) := by
    have aux : (N-1)*(2^(k+1)-1)+(N-1) = (N-1)*2^(k+1) := by
      conv => lhs; rhs; rw [← Nat.mul_one (N-1)]
      rw [← Nat.mul_add,Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^(k+1)))]
    have wid : width N+1=2*(N-1) := by unfold width; omega
    have u : 2^k*width N+2^k=(N-1)*2^(k+1) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, wid, pow_succ]
      ring
    omega
  rw [Nat.add_mul]
  omega

theorem Setup.long (s : Setup e N) (lev : Level N k b q) (il : i < q) :
    let y := (b+2^k)*width N+(i*2^(k+1)+(2^k-1))
    Hole (stage e) 0 y ∨ ∃ z, y=(stage e).sum+z ∧ Hole (stage e) 0 z := by
  let z := i*2^(k+1)+(2^k-1)
  have two := Nat.pow_le_pow_right (by omega : 0 < (2:ℕ)) lev.kp
  rw [pow_one] at two
  have prod := Nat.mul_le_mul_right (2^(k+1)) (show i+1 ≤ q from il)
  rw [Nat.succ_mul,lev.eq,pow_succ] at prod
  have small : z<N-2 := by unfold z; rw [pow_succ]; omega
  have loc := lev.hi
  dsimp only
  by_cases last : b+2^k ≤ N-2
  · have low := lev.lo
    rw [pow_succ] at low
    have dv : 2^k ∣ z+1 := by
      refine ⟨2*i+1,?_⟩
      unfold z
      rw [pow_succ,show 2^k*(2*i+1)=i*(2^k*2)+2^k by ring]
      omega
    exact .inl (s.left lev.kp (by omega : N ≤ b+2^k+2^k) last small dv)
  · refine .inr ⟨N-1+z,?_,s.first_right small⟩
    have := s.n4
    rw [show b+2^k=N-2+1 by omega,Nat.succ_mul,s.span]
    have dist : width N=2*N-3 := rfl
    unfold z
    omega

theorem Setup.sound (s : Setup e N) (t : Tile (stage e) 0 x g) :
    Hole (stage e) 0 (x+(N-1)*g) ∨
    ∃ z, x+(N-1)*g=(stage e).sum+z ∧ Hole (stage e) 0 z := by
  have n4 := s.n4
  have H : width N=2*N-3 := rfl
  rcases (s.tiles _ _).mp t with ⟨i,il,ex,eg⟩ | ⟨k,b,q,lev,tx⟩
  · have := s.even
    refine .inr ⟨N-1+(2*i+1),?_,s.first_right (by omega : 2*i+1 < N-2)⟩
    rw [eg,s.span]
    omega
  · have d4 := lev.row.d4
    rcases (lev.row.tiles _ _ _).mp tx with
      ⟨i,il,j,jl,ex,eg⟩ | ⟨i,il,ex,eg⟩ | ⟨i,il,ex,eg⟩ | ⟨i,il,ex,eg⟩
    · rw [eg,Nat.mul_one]
      exact .inl ((s.holes _).mpr (.inr ⟨k,b,q,lev,(lev.row.holes _ _).mpr
        (.inr ⟨i,il,j,jl,by omega⟩)⟩))
    · have next := s.next_left lev il
      rw [Nat.succ_mul] at next
      rw [eg,show x+(N-1)*2=b*width N+width N+(i*2^(k+1)+(2^(k+1)-1)) by omega]
      exact .inl next
    · have next := s.next_left lev il
      rw [Nat.succ_mul] at next
      rw [eg,Nat.mul_one,show x+(N-1)=b*width N+width N+(i*2^(k+1)+(2^(k+1)-1)) by omega]
      exact .inl next
    · rw [ex,eg,jump n4 lev.kp]
      exact s.long lev il


/-- Removing factors of two identifies the unique level needed
    to produce a left hole, without generating any of the sequence. -/
theorem odd_part (pos : 0 < m) : ∃ k i : ℕ, m=2^k*(2*i+1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases odd : m%2=1
    · exact ⟨0,m/2,by rw [pow_zero,Nat.one_mul]; omega⟩
    · obtain ⟨k,i,eq⟩ := ih (m/2) (by omega) (by omega)
      exact ⟨k+1,i,by rw [pow_succ,show 2^k*2*(2*i+1)=2*(2^k*(2*i+1)) by ring]; omega⟩

theorem choose_level (dv : 2^r ∣ z+1) :
    ∃ k i : ℕ, r ≤ k ∧ z+1 = i*2^(k+1)+2^k := by
  obtain ⟨m,eq⟩ := dv
  have pos : 0 < m := by
    by_contra fail
    rw [show m=0 by omega,Nat.mul_zero] at eq
    omega
  obtain ⟨u,i,e⟩ := odd_part pos
  refine ⟨r+u,i,by omega,?_⟩
  rw [eq,e,pow_succ,pow_add]
  ring

theorem Setup.fill_left (s : Setup e N) (rp : 1 ≤ r) (level : N ≤ b+2^r)
    (last : b ≤ N-2) (small : z+1 < N) (dv : 2^r ∣ z+1) :
    ∃ x g, Tile (stage e) 0 x g ∧ x+(N-1)*g=b*width N+z := by
  obtain ⟨k,i,le,eq⟩ := choose_level dv
  have monotone := Nat.pow_le_pow_right (by omega : 0 < (2:ℕ)) le
  have pow : 2^(k+1) ≤ N := by
    have exp : k < e := by
      by_contra fail
      have := Nat.pow_le_pow_right (by omega : 0 < (2:ℕ)) (show e ≤ k by omega)
      rw [s.eq] at this
      omega
    rw [← s.eq]
    exact Nat.pow_le_pow_right (by omega : 0 < (2:ℕ)) exp
  obtain ⟨q,qp,prod⟩ := s.split pow
  have back : 2^k ≤ b := by rw [pow_succ] at pow; omega
  have loc : Level N k (b-2^k) q := by
    refine ⟨by omega,qp,prod,?_,by omega⟩
    rw [pow_succ]
    omega
  have il : i < q := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^(k+1)))
    rw [prod]
    omega
  refine ⟨(b-2^k)*width N+(N-2)+i*2^(k+1),2^(k+1)-1,
    (s.tiles _ _).mpr (.inr ⟨k,b-2^k,q,loc,(loc.row.tiles _ _ _).mpr
      (.inr (.inr (.inr ⟨i,il,rfl,rfl⟩)))⟩),?_⟩
  have pos : 0 < (2:ℕ)^k := by positivity
  rw [jump s.n4 loc.kp,Nat.sub_add_cancel back]
  omega

theorem Setup.full (s : Setup e N) (miss : Hole (stage e) 0 y) :
    ∃ x g, Tile (stage e) 0 x g ∧ x+(N-1)*g=y := by
  have := s.n4
  rcases (s.holes _).mp miss with ⟨i,il,eq⟩ | ⟨k,b,q,lev,l⟩
  · rw [eq,Nat.add_assoc]
    apply s.fill_left (r:=1) le_rfl
    · rw [pow_one]; omega
    · exact le_rfl
    · omega
    · exact ⟨i+1,by rw [pow_one]; omega⟩
  · rcases (lev.row.holes _ _).mp l with ⟨i,il,eq⟩ | ⟨i,il,j,jl,eq⟩
    · have := lev.row.d4
      have := lev.small
      have := lev.row.last
      have step := Nat.mul_le_mul_right (2^(k+1)) (show i+1 ≤ q-1 from il)
      rw [Nat.succ_mul] at step
      rw [eq,Nat.add_assoc]
      exact s.fill_left (by omega) lev.lo (by omega) (by omega)
        ⟨i+1,by rw [Nat.mul_comm _ (i+1),Nat.succ_mul]; omega⟩
    · exact ⟨b*width N+i*2^(k+1)+j,1,(s.tiles _ _).mpr
        (.inr ⟨k,b,q,lev,(lev.row.tiles _ _ _).mpr (.inl ⟨i,il,j,jl,rfl,rfl⟩)⟩),
        by rw [Nat.mul_one]; omega⟩


theorem member_tile (mem : g ∈ w) (b : ℕ) : ∃ x, Tile w b x g := by
  induction w generalizing b with
  | nil => simp at mem
  | cons f w ih =>
    rcases List.mem_cons.mp mem with first | later
    · exact ⟨b,by rw [Tile]; exact .inl ⟨rfl,first⟩⟩
    · obtain ⟨x,tx⟩ := ih later (b+f)
      exact ⟨x,by rw [Tile]; exact .inr tx⟩

theorem Setup.pos (s : Setup e N) : Positive (stage e) := by
  intro g mem
  obtain ⟨x,t⟩ := member_tile mem 0
  rcases (s.tiles _ _).mp t with ⟨i,il,ex,eg⟩ | ⟨k,b,q,lev,tx⟩
  · omega
  · have := lev.row.d4
    rcases (lev.row.tiles _ _ _).mp tx with
      ⟨i,il,j,jl,ex,eg⟩ | ⟨i,il,ex,eg⟩ | ⟨i,il,ex,eg⟩ | ⟨i,il,ex,eg⟩ <;> omega

theorem Setup.certificate (s : Setup e N) : Certificate (N-1) (stage e) :=
  ⟨by have := s.n4; omega,s.pos,s.sound,s.full⟩


/- A word read in every successive block gives a shift identity
   at every index, including those strictly inside a block. -/
theorem Reads.split (l : Reads a n (u++v)) : Reads a n u ∧ Reads a (n+u.length) v := by
  induction u generalizing n with
  | nil => simpa [Reads] using l
  | cons f u ih =>
    rw [List.cons_append,Reads] at l
    obtain ⟨p,q⟩ := ih l.2
    rw [Reads,List.length_cons,show n+(u.length+1)=n+1+u.length by omega]
    exact ⟨⟨l.1,p⟩,q⟩

theorem Reads.mem (l : Reads a n w) (lt : i < w.length) : gap a (n+i) ∈ w := by
  induction w generalizing n i with
  | nil => simp at lt
  | cons f w ih =>
    rw [Reads] at l
    cases i with
    | zero => exact List.mem_cons.mpr (.inl l.1)
    | succ i =>
      rw [List.length_cons] at lt
      rw [show n+i.succ=n+1+i by omega]
      exact List.mem_cons.mpr (.inr (ih l.2 (by omega)))

theorem Reads.equal (l : Reads a i w) (r : Reads a j w) (lt : k < w.length) :
    gap a (i+k)=gap a (j+k) := by
  induction w generalizing i j k with
  | nil => simp at lt
  | cons f w ih =>
    rw [Reads] at l r
    cases k with
    | zero => exact l.1.trans r.1.symm
    | succ k =>
      rw [List.length_cons] at lt
      rw [show i+k.succ=i+1+k by omega,show j+k.succ=j+1+k by omega]
      exact ih l.2 r.2 (by omega)

def Period (a : Stream) (p : ℕ) := ∀ i, gap a (i+p)=gap a i

theorem Certificate.period (c : Certificate T w) (run : (pair T c.large).Run a)
    (pos : 0 < w.length) : Period a w.length := by
  intro n
  let k := n / w.length
  let i := n % w.length
  have e : k*w.length+i=n := by
    rw [Nat.add_comm,Nat.mul_comm]; exact Nat.mod_add_div n w.length
  have e' : (k+1)*w.length+i=n+w.length := by rw [Nat.succ_mul]; omega
  have eq := (c.repeated run (k+1)).1.equal (c.repeated run k).1 (k:=i) (Nat.mod_lt n pos)
  rwa [e',e] at eq

theorem Certificate.shift (c : Certificate T w) (run : (pair T c.large).Run a)
    (pos : 0 < w.length) (n : ℕ) : a (n+w.length)=a n+w.sum := by
  induction n with
  | zero =>
    have eq := (c.repeated run 1).2
    rw [Nat.one_mul,Nat.one_mul] at eq
    rw [Nat.zero_add,eq,run.start,Nat.add_comm]
  | succ n ih =>
    rw [show n.succ+w.length=n+w.length+1 by omega,← run.add,ih,c.period run pos n,
      ← run.add n]
    omega


/- The tallest gaps act as markers. In one copy they occur only
   at indices congruent to -1 modulo N-1. -/
theorem Setup.head (s : Setup e N) :
    stage e = copies (2^(e-1)) (ones N (N-1)) ++ tower (e-2) 2 := by
  have := s.e2
  rw [stage,show e-1=e-2+1 by omega,tower,Nat.sub_add_cancel s.e2,s.eq]
  simp [part,copies]

theorem Setup.tail (s : Setup e N) : N-1 ∉ tower (e-2) 2 := by
  have := s.e2
  have := s.n4
  have fr := s.frame
  rw [show e-1=e-2+1 by omega] at fr
  have a : Frame N (e-2) 2 := fr.lower
  intro l
  obtain ⟨x,t⟩ := member_tile l ((N-2^(e-2+1))*width N)
  rcases (a.tiles _ _).mp t with last | ⟨k,b,p,le,c,tx⟩
  · obtain ⟨i,il,ex,eg⟩ := (tail_tiles _ _ _ _).mp last
    omega
  · have sm : 2^(k+1) < N := by
      rw [← s.eq]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    rcases (c.row.tiles _ _ _).mp tx with
      ⟨i,il,j,jl,ex,eg⟩ | ⟨i,il,ex,eg⟩ | ⟨i,il,ex,eg⟩ | ⟨i,il,ex,eg⟩ <;> omega

theorem Reads.markers (large : 4 ≤ N) (small : N-1 ∉ v)
    (l : Reads a n (copies m (ones N (N-1)) ++ v))
    (lt : i < (copies m (ones N (N-1)) ++ v).length) (eq : gap a (n+i)=N-1) :
    N-1 ∣ i+1 := by
  induction m generalizing i n with
  | zero =>
    rw [copies,List.nil_append] at l lt
    exact (small (eq ▸ l.mem lt)).elim
  | succ m ih =>
    rw [copies,List.append_assoc] at l lt
    have len : (ones N (N-1)).length=N-1 := by simp [ones]; omega
    rw [List.length_append,len] at lt
    obtain ⟨u,w⟩ := l.split
    rw [len] at w
    by_cases first : i < N-2
    · rw [ones] at u
      have h := u.split.1.mem (i:=i) (by simpa)
      have f := (List.mem_replicate.mp h).2
      omega
    by_cases atEnd : i = N-2
    · rw [show i+1=N-1 by omega]
    have rest := ih (i:=i-(N-1)) w (by omega) (by rw [show n+(N-1)+(i-(N-1))=n+i by omega,eq])
    rw [show i+1=N-1+(i-(N-1)+1) by omega]
    exact dvd_add (dvd_refl _) rest

theorem Setup.first (s : Setup e N) (l : Reads a 0 (stage e)) : gap a (N-2)=N-1 := by
  rw [s.head] at l
  have u := l.split.1
  obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^(e-1)≠0 by positivity)
  rw [eq,copies] at u
  have v := u.split.1
  rw [ones] at v
  have last := v.split.2
  rw [Nat.zero_add,List.length_replicate,Reads] at last
  exact last.1


theorem Setup.length_pos (s : Setup e N) : 0 < (stage e).length := by
  rw [s.length_eq]; omega

theorem Setup.divides (s : Setup e N) (l : Reads a 0 (stage e))
    (per : Period a (stage e).length) (lt : p < (stage e).length) (h : Period a p) :
    N-1 ∣ p := by
  have mk (i : ℕ) (il : i < (stage e).length) (eq : gap a i=N-1) : N-1 ∣ i+1 := by
    rw [s.head] at l il
    exact l.markers s.n4 s.tail il (by rwa [Nat.zero_add])
  have first := (h (N-2)).trans (s.first l)
  have := s.n4
  by_cases fits : N-2+p < (stage e).length
  · have d := mk _ fits first
    rw [show N-2+p+1=N-1+p by omega] at d
    exact (Nat.dvd_add_right (dvd_refl _)).mp d
  let i := N-2+p-(stage e).length
  have same : gap a i = N-1 := by
    rw [← per i, show i+(stage e).length=N-2+p by unfold i; omega,first]
  have bound : i < N-2 := by unfold i; omega
  have small : i < (stage e).length := by
    have f : N-2 < (stage e).length := by
      rw [s.length_eq]
      have u := Nat.le_mul_of_pos_right (N-2) (show 0<N-1 by omega)
      omega
    omega
  have := Nat.le_of_dvd (Nat.succ_pos i) (mk _ small same)
  omega

theorem exponent_bound (he : 2 ≤ e) : e+2 ≤ 2^e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e _ ih => rw [pow_succ]; omega

theorem Setup.twice (s : Setup e N) :
    2*(stage e).length=(2*(N-2)+(e-2))*(N-1)+e := by
  have := s.e2
  have := s.n4
  have pow : 2*2^(e-1)=N := by
    rw [Nat.mul_comm,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ e),s.eq]
  calc
    _ = 2*(N-2)*(N-1)+(e-2)*(2*2^(e-1))+2 := by rw [s.length_eq]; ring
    _ = 2*(N-2)*(N-1)+(e-2)*((N-1)+1)+2 := by rw [pow,Nat.sub_add_cancel (by omega : 1 ≤ N)]
    _ = (2*(N-2)+(e-2))*(N-1)+(e-2+2) := by ring
    _ = _ := by rw [Nat.sub_add_cancel s.e2]

theorem Setup.primitive (s : Setup e N) (run : (pair (N-1) s.certificate.large).Run a)
    (pos : 0 < p) (h : Period a p) : (stage e).length ≤ p := by
  by_contra! lt
  have l := (s.certificate.repeated run 0).1
  rw [Nat.zero_mul] at l
  have per := s.certificate.period run s.length_pos
  have other : Period a ((stage e).length-p) := by
    intro i
    rw [← h, show i+((stage e).length-p)+p=i+(stage e).length by omega,per i]
  have d := dvd_add (s.divides l per lt h) (s.divides l per (by omega) other)
  rw [Nat.add_sub_of_le lt.le] at d
  have double := dvd_mul_of_dvd_right d 2
  rw [s.twice] at double
  have de : N-1 ∣ e := (Nat.dvd_add_right (dvd_mul_left _ _)).mp double
  have := s.e2
  have := Nat.le_of_dvd (by omega : 0<e) de
  have := exponent_bound s.e2
  have := s.eq
  omega


/-- Integer form of 0 < length/span - 1/2 ≤ 1/(2e). -/
theorem density_bound (e : ℕ) (he : 4 ≤ e) :
    let w := stage e
    0 < w.sum ∧ w.sum < 2*w.length ∧ e*(2*w.length-w.sum) ≤ w.sum := by
  let N := 2^e
  have s : Setup e N := ⟨by omega,rfl⟩
  have he' : 2 ≤ e := by omega
  have sq : e*e ≤ N := by
    clear s he'
    unfold N
    induction e, he using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      have := Nat.mul_self_le_mul_self hk
      nlinarith
  have big : 16 ≤ N := (Nat.mul_self_le_mul_self he).trans sq
  have h : 2*(stage e).length=(stage e).sum+((e-2)*N+2) := by
    rw [s.twice,s.span_eq]
    conv => rhs; rhs; lhs; rhs; rw [show N=N-1+1 by omega]
    have : e=e-2+2 := by omega
    calc
      _ = 2*(N-2)*(N-1)+(e-2)*(N-1)+e := by ring
      _ = _ := by rw [Nat.mul_add,Nat.mul_one]; omega
  have cap : N*N ≤ (stage e).sum := by
    rw [s.span_eq]
    have ht : N = N-2+2 := by omega
    have hu : N-1 = N-2+1 := by omega
    have hn : 14 ≤ N-2 := by omega
    calc
      _ = (N-2+2)*(N-2+2) := by rw [← ht]
      _ ≤ 2*(N-2)*(N-2+1) := by nlinarith
      _ = _ := by rw [hu]
  have more : (e-2)*N+2 ≤ e*N := by
    have f : (e-2)*N+2*N=e*N := by rw [← Nat.add_mul,Nat.sub_add_cancel he']
    omega
  have nn : 0<N*N := by positivity
  refine ⟨nn.trans_le cap,by omega,?_⟩
  calc
    _ ≤ e*(e*N) := Nat.mul_le_mul_left _ (by omega)
    _ = (e*e)*N := (Nat.mul_assoc _ _ _).symm
    _ ≤ N*N := Nat.mul_le_mul_right N sq
    _ ≤ _ := cap

/-- The full word, its span and its least positive gap period. -/
theorem dyadic_conjecture (e : ℕ) (he : 2 ≤ e) :
    let N := 2^e
    let T := N-1
    let t := N-2
    let P := t*T+(e-2)*2^(e-1)+1
    let S := 2*t*T
    let w := stage e
    ∃ ht : 1<T, (∃ a, (pair T ht).Run a) ∧ w.length=P ∧ w.sum=S ∧
      ∀ a, (pair T ht).Run a →
        (∀ k, Reads a (k*P) w ∧ a (k*P)=k*S+1) ∧
        (∀ n, gap a (n+P)=gap a n ∧ a (n+P)=a n+S) ∧
        ∀ p : ℕ, 0<p → Period a p → P≤p := by
  have s : Setup e (2^e) := ⟨he,rfl⟩
  refine ⟨s.certificate.large,⟨_,Forward.Rule.infinite _⟩,s.length_eq,s.span_eq,?_⟩
  intro a run
  rw [← s.length_eq,← s.span_eq]
  exact ⟨s.certificate.repeated run,
    fun n => ⟨s.certificate.period run s.length_pos n,s.certificate.shift run s.length_pos n⟩,
    fun _ pos h => s.primitive run pos h⟩

#print axioms pair_mark
#print axioms Certificate.step
#print axioms Certificate.repeated
#print axioms Setup.sound
#print axioms Setup.full
#print axioms Setup.length_eq
#print axioms Setup.span_eq
#print axioms Setup.certificate
#print axioms Setup.primitive
#print axioms density_bound
#print axioms dyadic_conjecture

end
end Dyadic

