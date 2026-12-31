# Rounding at the boundary for odd-length triangular numbers

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Set $X=10^m$. For triangular numbers with $2m+1$ digits the least missing positive prefix is exactly $X+d$ as conjectured by Jon E. Schoenfield. The square-root comparison can slip by one at an integer boundary, so that possibility must be excluded.

## Two parameters

Put $u=\sqrt{2(X^2-1)}$ and $q=\lfloor u-1/2\rfloor$. With braces denoting the fractional part, the proposed correction is

$$d=\left\lfloor\frac{\{u-1/2\}}{1-\sqrt{1/2}}\right\rfloor,\qquad 0\le d\le3.$$

Assume first $X\ge10$. The interval lemma in the previous note covers every positive prefix below $X$. In the range starting at $X$ that we need, the width is $X$. We prove

$$T_{q+j}<(X+j)X\iff j\le d,\qquad T_n=n(n+1)/2.$$

## Controlling the rounding error

Set $s=\sqrt{1/2}$, $L=2(q+j)+1$, $R=2u+2js$ and $B=(X+j)X$. By the floor definition, $j\le d$ means $L^2\le R^2$. The squares are

$$L^2=8T_{q+j}+1,\qquad R^2=8B+1+E,\qquad E=2j^2-9-8j(X-us).$$

Since $us=\sqrt{X^2-1}$, we have $0\le X-us<1/10$. For $j>d$ we get $j\ge1$, hence $E>-8$ and $T_{q+j}\ge B$. When $j\le d$ and $j\le2$ we have $E<0$, giving $T_{q+j}<B$ immediately.

## Two obstructions at the third step

Only $j=3\le d$ remains. Here $E\le9$ gives just $T_{q+3}\le B+1$. Yet $X\equiv1\pmod9$. If $T=B$, then $8T+1\equiv6\pmod9$, whereas a square divisible by three is divisible by nine. If $T=B+1$, then $8T+1\equiv2\pmod3$, also impossible for a square. This completes the equivalence.

## From the boundary to minimality

We also need a starting point. Since $q+3/2>u$, we have $T_{q+1}\ge X^2-1$. Equality would make the square $8T_{q+1}+1$ equal to three modulo five, so $T_{q+1}\ge X^2$. As $q\ge X$, the increments are at least $X$. Thus $T_{q+j+1}$ realizes the prefix $X+j$ for every $0\le j<d$.

At $j=d$, the term $T_{q+d}$ is below the interval while the next term reaches or exceeds its upper endpoint. This makes $X+d$ the first missing prefix. For one digit the neighboring triangular numbers 1 and 3 directly give the answer 2.

## Verification

Extract the project and run lake update. Then run lake build. OddPrefix.obstruction and five rule out boundary values. Theorems threshold and oddLength establish the equivalence and the original radical formula for all odd lengths. TrianglePrefix is included.

## Source and scope

Jon E. Schoenfield · 2015-05-03 · [OEIS A254313](https://oeis.org/A254313) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A254/A254313.seq). The conjecture comes from [A254313](https://oeis.org/A254313#FORMULA). Together with the [even-length proof](https://power-series-lean-notes.sparseridge256.chatgpt.site/TrianglePrefix-en.html), the two results cover every positive length. This note has not been peer reviewed and makes no claim of priority.
