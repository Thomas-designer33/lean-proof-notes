# A continued fraction for permutation lists, with its error

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Each block is a nonempty permutation on its own initial interval. Mark total length by $x$ and the number of blocks by $t$. Why does $t$ enter only at the head of the fraction, while the subsequent weights rise in pairs?

## A geometric series marks the blocks

Replace $n!$ temporarily by the rising product $(z)_n=z(z+1)\cdots(z+n-1)$, with empty product 1. Let $F=\sum_{n\ge0}(z)_n x^n$. Column $k$ is $(F-1)^k$, so the row polynomials have generating function

$$A=\sum_{k\ge0}t^k(F-1)^k=\frac{1}{1+t-tF}.$$

Every block takes at least one position, so only the first $n+1$ columns can contribute to degree $n$. The entry is $z=1$.

## Two interlaced families

Use neighboring rising products to define

$$[x^n]G_j=\binom{n+j}{j}(z+j)_n,\qquad [x^n]H_j=\binom{n+j}{j}(z+j+1)_n.$$

Pascal's rule and the absorption identity, applied with the first or last factor of the product removed, give

$$G_0=1+zxH_0,\quad H_j-G_j=(j+1)xG_{j+1},\quad G_{j+1}-H_j=(z+j+1)xH_{j+1}.$$

Set $(f_0,f_1,f_2,\ldots)=(1,G_0,H_0,G_1,H_1,\ldots)$. Then $f_{k+1}=f_k+w_kxf_{k+2}$ with $w_{2j}=z+j$ and $w_{2j+1}=j+1$. Ratios of neighbors give the continued fraction.

## Change only the head

Approximate $H_0/G_0$ by the $h$ levels starting at $w_1$, with bottom value 1, and call the result $p/d$. Replacing $F$ by $d/(d-zxp)$ gives

$$\frac ND=\frac{d-zxp}{d-(1+t)zxp}=1-t+\frac{t}{1-\dfrac{zx}{d/p-tzx}}.$$

At $z=1$, the tail denominator $d/p$ begins $1-x/(1-2x/(1-2x/\cdots))$, giving the proposed head modification. Substitution of the adjacent relations extracts a factor $w_jx$ at each step and keeps the entire error.

$$DA-N=x^{h+2}\,tz\left(\prod_{j=1}^{h+1}w_j\right)f_{h+3}A.$$

Since $D(0)=1$, the coefficients agree through at least degree $h+1$. The derivation works over any commutative ring.

## Verification

Extract the project and run lake update. Then run lake build. The package includes WallFraction. ListFraction.row, ogf, shape and error verify the row coefficients, generating function, head transformation and remainder.

## Source and scope

Peter Bala · 2017-05-27 · [OEIS A090238](https://oeis.org/A090238) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A090/A090238.seq). We use the column definition in the entry. [R. J. Mathar on the Delta transformation](https://oeis.org/A084938/a084938.pdf) already lists A090238 as an example of the geometric sum. The focus here is Bala's continued fraction and its parameterized truncation identity. This note has not been peer reviewed and makes no claim of priority.
