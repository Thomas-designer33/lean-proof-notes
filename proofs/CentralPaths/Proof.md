# A two-step correction at the centre

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

For even rows of the [modified Pascal triangle](https://power-series-lean-notes.sparseridge256.chatgpt.site/PascalEdges-en.html), put $\delta_n=T(2n,n+1)-T(2n,n)$. The conjecture identifies it with term $p_n$ of [A026671](https://oeis.org/A026671). In fact $\delta_1=1$ and $\delta_n=p_{n-2}$ for $n\ge2$. The zero-based sequence $p_n$ increases strictly, so the proposed value is always too large.

## Eliminate the distant diagonals

Take $g=x+g^2$ with $g(0)=0$ and put $B=1-2g,\ A=B-x=1-3g+g^2$. Then $B^2=1-4x$, and $P=1/A$ generates $p_n$. Define the diagonals

$$L_d=\sum_{i\ge0}T(2i+d+1,i+1)x^i,\quad R_d=\sum_{i\ge0}T(2i+d+1,i+d+1)x^i.$$

On either side $D$, Pascal addition gives $D_{j+1}=D_j+xD_{j+2}+u_j$, where $u_j$ is the border increment. Put $H_j=D_j-(1-g)D_{j+1}$ and use $x=g(1-g)$ to get

$$H_j=gH_{j+1}-u_j.$$

Starting at $j=1$, both increments satisfy $u_{j+2}=3u_{j+1}-u_j$. Thus $E_j=AH_j+u_j+g(u_{j+1}-3u_j)$ satisfies $E_j=gE_{j+1}$. Iterating makes it divisible by every power of $x$, so it vanishes.

## Join the sides at the centre

The first three increments are $(0,3,7)$ on the left and $(1,3,8)$ on the right. Substituting $E_1=0$ gives $AH_0=g(-3+2g)$ on the left and $-1$ on the right. Using $L_0=R_0=1+x(L_1+R_1)$ now yields

$$L_0=1+3(P-1/B),\qquad R_1-L_1=1+xP.$$

The first identity proves the odd-row centre conjecture since $P-1/B$ generates [A054441](https://oeis.org/A054441). In the second identity $\delta_n$ is the coefficient of $x^{n-1}$. The equation $P=1+xP+2gP$ gives $p_{n+1}>p_n$ by induction, since $g$ has nonnegative coefficients and linear coefficient one.

## Two divisibility laws nearby

Put $V=P/B$ and $K=(1-g)P$. Successive substitutions give $L_1=(1+2x)V$ and $xL_3=L_1+2K-3$. The latter verifies the difference involving [A026726](https://oeis.org/A026726). We also get

$$R_1=2+4x(2-g)V,\quad x^3L_5=2\big((1-x)(xV+K)-1-2x-9x^2\big).$$

All series have integer coefficients. It follows that $4\mid T(2n,n+1)$ for $n\ge2$ and $2\mid T(2n,n-2)$ for $n\ge3$.

## Verification

Extract the project and run lake update. Then run lake build. CentralPaths.centerEntry, corrected and proposedTooLarge verify the centre, the corrected formula and the strict refutation. Theorems offsetTwo, rightFour and outerEven cover the neighbouring entries.

## Source and scope

Yuriy Sibirmovsky · 2016-09-12 · [OEIS A276472](https://oeis.org/A276472) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A276/A276472.seq). The [original triangle A276472](https://oeis.org/A276472#FORMULA) starts at row one. Sequence identifications use the generating functions in the entries. Lean derives formal series identities and coefficient results from the array recurrence. This note has not been peer reviewed and makes no claim of priority.
