# How many earlier points are visible on a hexagonal spiral?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Looking back from point $n$, what fraction of the $n$ earlier points are visible? The fraction tends to $6/\pi^2$. Even an arbitrary reordering within each ring preserves the limit and the error bound below.

## A moving viewpoint

Let $\omega=e^{2\pi i/3}$ and write $(x,y)$ for the lattice point $x+y\omega$. The program in the entry uses $a+b(1+\omega)$, so $(x,y)=(a+b,b)$. This change preserves the gcd of coordinate differences. Set $P(0)=0$. The hexagon of radius $r$ and its lattice point count are

$$H_r=\{(x,y)\in\mathbb Z^2: \max(|x|,|y|,|x-y|)\le r\},\quad C(r)=3r(r+1)+1.$$

For the first half of ring $r$ in the given spiral, take the following points for $j=1,\ldots,3r$.

$$P(C(r-1)+j-1)=\big(\min(j,r,3r-j),\ \min(j-r,r)\big).$$

The second half takes their negatives in the same order. The first half is exactly the part of the ring with $x>0$ or $x=0<y$. There $j=r+y$ when $y<r$ and $j=3r-x$ otherwise. This inverse shows that every point occurs exactly once.

Fix $n\ge1$. The viewpoint $p=P(n)$ lies on ring $r$, so $C(r-1)\le n<C(r)$. The set $S$ of earlier points contains $H_{r-1}$, lies in $H_r$ and omits $p$. An earlier point is visible exactly when the two coordinate differences from $p$ are coprime. Write $a(n)$ for the visible count.

## Give each congruent point its own tile

For a positive integer $d$, let $N_d$ count earlier points congruent to $p$ in both coordinates modulo $d$. Attach the tile $q+\{0,\ldots,d-1\}^2$ to each such point $q$. The two residues determine the offset within a tile, hence its anchor $q$, so the tiles are disjoint. The diagram shows four tiles for $r=6,d=2$.

Every offset has hexagonal radius less than $d$, so all tiles lie inside $H_{r+d}$. Conversely, if $d<r$, take $z$ in $H_{r-d-1}$. Let $u$ be the coordinatewise least nonnegative residue of $z-p$ modulo $d$. Then $q=z-u$ belongs to a completed inner ring and $q\equiv p\pmod d$. Its tile covers $z$. Thus

$$C(r-d-1)\le d^2 N_d\le C(r+d)\qquad(1\le d<r).$$

The upper bound holds for every $d$. For $d>2r$ both coordinate differences have absolute value at most $2r$ and at least one is nonzero, giving $N_d=0$. For $d\le2r$ the upper bound exceeds $C(r-1)$ by $6rd+3d^2+6r+3d\le21rd$. The lower estimate follows by expansion for $d<r$ and from $n\le6r^2$ for $d\ge r$. Altogether,

$$|d^2N_d-n|\le21rd\qquad(d\ge1).$$

## Sum over common divisors

Each earlier point gives a positive greatest common divisor $g\le2r$. Use $\sum_{d\mid g}\mu(d)=[g=1]$, interchange two finite sums, and apply the tile estimate.

$$a(n)=\sum_{d\le2r}\mu(d)N_d,\qquad \left|a(n)-n\sum_{d\le2r}\frac{\mu(d)}{d^2}\right|\le21r(1+\log(2r)).$$

The full series is $1/\zeta(2)=6/\pi^2$ and its absolute tail is at most $1/(2r)$. Since $r^2\le n$, this gives

$$\left|\frac{a(n)}n-\frac6{\pi^2}\right|\le\frac{43+42\log(2r)}{2r}\longrightarrow0.$$

Only the size of the earlier set, its two bounding hexagons and the location of the viewpoint entered the estimate. In particular, the argument includes partial rings.

## Verification

Extract the project and run lake update. Then run lake build. HexVisibility.spiral_injective, spiral_surjective and hexagon verify the numbering. Theorems tile_count, lower and upper check the tile counts. Theorems visible_error and uniform_limit allow any order within each ring, and A401675 gives the limit for the specified spiral.

## Source and scope

Karan Sharma · 2026-11-01 · [OEIS A401675](https://oeis.org/A401675) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A401/A401675.seq). The question and coordinates come from [A401675](https://oeis.org/A401675#COMMENTS). Planar primitive point density is classical. See [Visible Point](https://mathworld.wolfram.com/VisiblePoint.html) and the [paper of Bárány and coauthors on rational polygons](https://arxiv.org/abs/1509.02201). The proof handles the moving viewpoint and incomplete outer ring directly, independently of error estimates for a fixed polygon. This note has not been peer reviewed and makes no claim of priority.
