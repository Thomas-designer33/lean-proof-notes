# Base-four digits in a hypergeometric square

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The coefficients of A395125 show patterns modulo both 2 and 3. Cubing an auxiliary series both clears the way to integrality and identifies every odd coefficient.

## Separate the two squares

Write $r_n=(1/3)_n/n!$ using the rising factorial. The series in the question is

$$A(x)=B\left(\frac{x}{(1-4x)^3}\right)^2,\qquad B(x)=\sum_{n\ge0}b_n x^n,\quad b_n=27^n r_n^2.$$

Take $p_n=9^n r_n$ and $P=\sum p_n x^n$. The ratio of adjacent coefficients gives $(1-9x)P'=3P$. Thus $(1-9x)P^3$ has zero derivative and constant term 1. The two useful identities are

$$(1-9x)P^3=1,\qquad 3^n b_n=p_n^2.$$

## A factor of three every two degrees

Write $P=1+3xU$ over the rationals. Substituting into the cubic gives

$$U=\frac1{1-9x}-3xU^2-3x^2U^3.$$

Inductively $[x^j]U$ is an integer multiple of $3^{\lceil j/2\rceil}$. The sum of the rounded-up half degrees in a product is at least the rounded-up half total. The extra 3 pays for a shift by one or two degrees, and only lower unknown coefficients occur.

For $n>0$, the coefficient $p_n$ therefore contains a factor $3^{1+\lfloor n/2\rfloor}$. Squaring and dividing by $3^n$ leaves at least one 3. This proves integrality and divisibility by 3 in positive degrees. The inner substitution is integral with zero constant term, so $A\equiv1\pmod3$.

## Reading all odd positions from one equation

Work now over the two-element field. The identity $3^nb_n=p_n^2$ gives $B=P$, and the substitution reduces to $x$. Writing $F$ for the reduction of $P$, the cubic yields

$$F=(1+x)F^4=(1+x)F(x^4),\qquad A=F^2=F(x^2).$$

Thus the support of $F$ consists exactly of integers whose base-four digits are 0 or 1. Let $D(m)$ read the binary digits of $m$ in base four. Separating the last digit gives

$$[x^n]A\ \text{odd}\iff n=8D(m)\ \text{or}\ 8D(m)+2\quad\text{for some }m\ge0.$$

The midpoints $8D(m)+1$ form [A145849](https://oeis.org/A145849). The equivalence rules out all additional odd positions.

## Verification

Extract the project and run lake update. Then run lake build. CubicDigits.integral maps the integral series back to the rational expansion, multiple handles divisibility by 3, and oddPositions gives the parity equivalence.

## Source and scope

M. F. Hasler · 2026-04-13 · [OEIS A395125](https://oeis.org/A395125) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A395/A395125.seq). We use Alex Shvets's entry and Hasler's comment. The binary description of [A145812](https://oeis.org/A145812) gives $8D(m)+1$ on restricting to odd indices. The Lean statement uses this digit set directly. This note has not been peer reviewed and makes no claim of priority.
