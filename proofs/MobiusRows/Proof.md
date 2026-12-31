# Two evaluations of a Möbius row

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

One triangle records a weighted Möbius sum and vanishing alternating moments. Geometric sums of monomials explain both features.

## A polynomial for each row

Write $[m]=1+x+\cdots+x^{m-1}$ and $F_m=\prod_{i=1}^m[i]$. Thus $F_m$ is the Mahonian row polynomial. Write $P_n=\sum_j a(n,j)x^j$. Hmayakyan’s polynomial recurrence starts with an auxiliary row $P_2=-1$.

$$P_{n+1}=[n]P_n-\mu(n)x F_{n-1}\qquad(n\ge2).$$

Multiplication by $1-x$ gives the adjacent-column differences in the entry. The last allowed index is $\nu(n)=(n-2)(n-3)/2$ and its coefficient is $\mu(n)$. We verify this boundary independently below.

## Evaluation at one

Since $[n](1)=n$ and $F_{n-1}(1)=(n-1)!$, division by a factorial turns the recurrence into a running sum.

$$\frac{P_{n+1}(1)}{n!}=\frac{P_n(1)}{(n-1)!}-\frac{\mu(n)}n.$$

This proves the first conjecture.

$$\sum_{j=0}^{\nu(n)}a(n,j)=-(n-1)!\sum_{i=1}^{n-1}\frac{\mu(i)}i.$$

## How many moments vanish?

For any $m\ge2$, every $m$th factor $[i]$ is divisible by $[m]$. On expanding the recurrence, each product omits at most one factor of $F_{n-1}$. Thus

$$[m]^b\mid P_n\qquad\text{whenever}\quad m(b+1)\le n-1.$$

Each application of $\theta=x\,d/dx$ costs at most one copy of the factor and multiplies column $j$ by $j$. Hence $[m]$ still divides $\theta^kP_n$ if $m(k+2)\le n-1$. Taking $m=2$ and $x=-1$ proves the second conjecture.

$$\sum_{j=0}^{\nu(n)}(-1)^j j^k a(n,j)=0\qquad(n>2k+4).$$

## Why the row ends here

Let $D=(n-1)(n-2)/2$, the degree of $F_{n-1}$. Reverse the polynomials in the recurrence. The symmetry of $[m]$ gives the following identity by induction. Every denominator has constant coefficient one.

$$x^{D+2}P_n(1/x)=F_{n-1}(x)(1-x)\left(x-\sum_{j=1}^{n-1}\mu(j)\frac{x^j}{1-x^j}\right).$$

For $1\le s<n$, the coefficient of $x^s$ in parentheses is $\mathbf{1}_{s=1}-\sum_{j\mid s}\mu(j)=0$. At $s=n$ the divisor sum lacks exactly $\mu(n)$. The prefactor has constant term one, so $P_n$ vanishes above degree $D+2-n=\nu(n)$, with boundary coefficient $\mu(n)$, possibly zero.

## Verification

Extract the project and run lake update. Then run lake build. Code indices use $r=n-2$. MobiusRows.edge, initial and step check the row definition. rowSum and alternatingMoments prove the two claims. rowFactors and weightedFactors cover arbitrary $m$.

## Source and scope

Gevorg Hmayakyan · 2015-12-28 · [OEIS A266378](https://oeis.org/A266378) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A266/A266378.seq). The recurrence and boundary come from [Hmayakyan’s 2009 paper](https://ghmath.files.wordpress.com/2010/06/mobius.pdf), page 4, formula (***). Here the boundary is checked by formal power series. The row sum uses [A068337](https://oeis.org/A068337). This note has not been peer reviewed and makes no claim of priority.
