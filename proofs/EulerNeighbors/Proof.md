# Two neighbors eliminate the imaginary unit

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Triangular exponents produce signs in pairs. Adding neighboring weights turns a complex product into a real series.

## A product and a sum

Let $D_0=1$ and $D_n=\prod_{j=1}^n(1-x^j)^{-1}$. Bala conjectured

$$\boxed{\operatorname{Re}\prod_{j\ge1}(1-ix^j)=\frac12\sum_{n\ge0}(-x)^{n(n-1)/2}D_n.}$$

We work coefficientwise. Write $r_k=k(k+1)/2$, $t_k=x^{r_k}D_k$ and $w_k=(-1)^{k(k-1)/2}$.

## Split a term between neighbors

Since $(1-x^{k+1})D_{k+1}=D_k$, the summand of index $k+1$, before division by two, splits as

$$(-x)^{r_k}D_{k+1}=w_{k+1}(t_k+t_{k+1}).$$

Including the initial term, the total weight of $t_k$ is $w_k+w_{k+1}$. This sequence and $i^k+(-i)^k$ both start with $2,0$ and change sign after two steps. Thus

$$\sum_{n\ge0}(-x)^{n(n-1)/2}D_n=E(i)+E(-i),\quad E(z)=\sum_{k\ge0}z^k t_k.$$

## Why Euler’s product appears

The identity $t_{k+1}=x^{k+1}(t_k+t_{k+1})$ gives, by comparison of powers of $z$,

$$E(z)=(1+zx)E(zx)=\prod_{j\ge1}(1+zx^j).$$

The products at $i$ and $-i$ are conjugate, so averaging proves the claim. Through degree $d$ we need only $0\le n\le d+1$ in the sum and $1\le j\le d$ in the product. The extra endpoint after splitting contains $x^{r_{d+1}}$ and contributes to none of the required coefficients.

## Verification

Extract the project and run lake update. Then run lake build. EulerNeighbors.finite proves divisibility of the difference in a commutative ring. EulerNeighbors.bala gives the coefficient identity over every field with a square root of minus one. Over the complex numbers take half the sum of the two conjugate products.

## Source and scope

Seiichi Manyama · 2017-09-08 · Peter Bala · 2021-01-15 · [OEIS A292042](https://oeis.org/A292042) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A292/A292042.seq). The target is the second series expression in the formula section of A292042. The proof includes the needed finite-order version of Euler’s product expansion. This note has not been peer reviewed and makes no claim of priority.
