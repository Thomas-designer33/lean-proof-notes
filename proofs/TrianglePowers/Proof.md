# Cubes and fourth powers of one recurrence

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Let $T(b)=b(b+1)/2$. List in increasing order from index zero the nonnegative integers $b_n$ for which $T(b_n)+1$ is a square. Set $y_n=\sqrt{T(b_n)+1}$. Two empirical generating functions proposed by Colin Barker have coefficients $y_n^3-y_n$ and $(y_n^2-1)^2$.

## Descent finds all the triangular numbers

Put $p=2b+1$. The equation becomes $p^2+7=8y^2$. Start with $(p,y)=(1,1),(5,2)$. The step forward by two indices is

$$(p,y)\longmapsto(3p+8y,p+3y).$$

The transformation preserves the equation and strict coordinate order. For $y\ge3$ the square relation implies $8y<3p$ and $2y<p<3y$. Thus the inverse $(3p-8y,3y-p)$ is positive and decreases the second coordinate. It must reach a starting pair, proving completeness.

## The sum and product of two outer roots

For $u=y_n,v=y_{n+2},w=y_{n+4}$ we have $u+w=Mv$ and $uw=v^2-K$ with $M=6,K=-7$. Substituting in the power sums gives

$$\begin{aligned}u^2+w^2&=(M^2-2)v^2+2K,\\u^3+w^3&=(M^3-3M)v^3+3MKv,\\u^4+w^4&=(M^4-4M^2+2)v^4+4(M^2-1)Kv^2+2K^2.\end{aligned}$$

Write $D_j=1-jx^2+x^4$. Multiply each line by $x^{n+4}$ and sum. The coefficient $j$ of the highest power supplies the factor $D_j$. Eliminate lower powers with the preceding lines. The boundary terms use only $(y_0,y_1,y_2,y_3)=(1,2,4,11)$.

## Two formal power series

For [A285955](https://oeis.org/A285955), subtract the first power from the third to obtain

$$\sum_{n\ge0}T(b_n)y_nx^n=\frac{6x(1-x)(1+11x+27x^2+11x^3+x^4)}{D_{198}D_6}.$$

For [A285985](https://oeis.org/A285985), expand the square and eliminate the second powers to get

$$\sum_{n\ge0} T(b_n)^2x^n=\frac{9x(1+24x+387x^2+864x^3+387x^4+24x^5+x^6)}{(1-x)D_{1154}D_{34}}.$$

Factoring each $D_j$ into two quadratics recovers the published forms. Every denominator has constant coefficient one.

## Verification

Extract the project and run lake update. Then run lake build. TrianglePowers.increasing and complete prove order and completeness. The two numbered theorems and units verify the identities and invertibility of the denominators.

## Source and scope

Vladimir Pletser · 2017-04-29 · [OEIS A285955](https://oeis.org/A285955) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A285/A285955.seq). Colin Barker proposed both formulas on April 30, 2017. The underlying entries [A006451](https://oeis.org/A006451) and [A006454](https://oeis.org/A006454) list related recurrences. Here the needed recurrence follows from the square condition. This note has not been peer reviewed and makes no claim of priority.
