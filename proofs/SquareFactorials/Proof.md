# Inverting a triangle by reciprocating a series

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The generalized binomial triangle for squares has an inverse described by hyperbolic cosines. Moving the factorial weights to the two sides of the matrix leaves an ordinary convolution.

## Factorials for squares

Set $w_0=1$. For $n\ge1$ multiply the differences between the current square and all earlier squares.

$$w_n=\prod_{j=0}^{n-1}(n^2-j^2)=n!\frac{(2n-1)!}{(n-1)!}=\frac{(2n)!}{2}.$$

The triangle $T(n,k)=w_n/(w_kw_{n-k})$ has ones on both edges and entries $2\binom{2n}{2k}$ in the interior. Put $U=T^{-1}$ and $R_n(u)=\sum_{k=0}^n U(n,k)u^k$.

## A single cancellation

For any nonzero weights $w_n$ and power series $p$, define a lower triangular matrix by

$$M_p(n,k)=\frac{w_n}{w_k}[t^{n-k}]p(t)\qquad(k\le n).$$

In each term of a matrix product, the intermediate weights cancel, leaving a Cauchy product. Thus $M_pM_q=M_{pq}$ and $M_1=I$. Write

$$K_u(t)=\sum_{n\ge0}\frac{u^nt^n}{w_n}.$$

Then $T=M_{K_1}$ and $U=M_{1/K_1}$. Weighting column $k$ of $U$ by $u^k$ and summing across rows gives another convolution.

$$\sum_{n\ge0}R_n(u)\frac{t^n}{w_n}=\frac{K_u(t)}{K_1(t)}.$$

## The exceptional constant term

Put $t=z^2$. Since $w_0=1$ and every positive-index weight carries a factor of $1/2$, we have $K_u(z^2)=2\cosh(\sqrt u\,z)-1$. Returning to denominators $(2n)!$ on the left halves only the nonconstant terms. This gives Bala’s formula.

$$\sum_{n\ge0}R_n(u)\frac{z^{2n}}{(2n)!}=\frac12+\frac12\frac{2\cosh(\sqrt u\,z)-1}{2\cosh z-1}.$$

Here $\cosh(\sqrt u\,z)$ denotes $\sum_n u^nz^{2n}/(2n)!$. The formal proof works for every rational $u$. Each coefficient on either side is a polynomial in $u$, so equality at all rational arguments also gives a polynomial identity.

## Verification

Extract the project and run lake update. Then run lake build. SquareFactorials.square_product proves the product identity. multiply, both and rows cover arbitrary nonzero weights. inverse and A186433 verify the square case.

## Source and scope

Peter Bala · 2011-02-22 · [OEIS A186433](https://oeis.org/A186433) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A186/A186433.seq). The original array is [A186432](https://oeis.org/A186432), also available in the [entry snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A186/A186432.seq). An inclusive upper index $n$ in the product in the comments would introduce a zero. We use the entry’s stated factorial and matrix formulas, taking only $j<n$ in the product. This note has not been peer reviewed and makes no claim of priority.
