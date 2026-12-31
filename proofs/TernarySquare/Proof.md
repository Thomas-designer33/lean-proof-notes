# Two residue laws from a single square

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Reduce the composition equation modulo three. The quotient becomes the inverse of a cubic, and the coefficients come from squaring a series supported on powers of three.

## Two equivalences

Take $A(x)=\sum_{n\ge1}a(n)x^n$ with $a(1)=1$ satisfying the original equation after clearing the denominator.

$$A(x)A(x^2+4xA(x)^2)=A(x^3+6xA(x)^3).$$

The two proposed laws are

$$\begin{aligned}a(n)\equiv1\pmod3&\iff n=3^i\quad(i\ge0),\\a(n)\equiv2\pmod3&\iff 2n=3^i+3^j\quad(0\le i<j).\end{aligned}$$

Work in $\mathbb F_3[[x]]$ and write $f$ for the reduction of $A$. Since $f(x^3)=f(x)^3$, cancel the nonzero series $f$ to get

$$W=x^2+xf^2,\qquad f(W)=f^2.$$

## The first possible error

Choose $P(y)=y(1-y)^2$ because in characteristic three it satisfies

$$P(y^2)=P(y)^2+y^2P(y).$$

Set $E=P(f)-x$. Substituting the two preceding identities gives

$$E(W)=P(f^2)-W=E\cdot\bigl(P(f)+x+f^2\bigr).$$

The right side is a product. If $E$ is nonzero its first degree $m$ is at least two. The left side starts in degree $2m$. The parenthesized factor starts with $2x$, so the right side starts in degree $m+1$. This contradiction proves $P(f)=x$.

## Double the exponents

Let $B=x+x^3+x^9+\cdots$. Cubing triples every exponent, so $B-B^3=x$. It follows that

$$P(B^2)=(B-B^3)^2=x^2=P(f(x^2)).$$

For $u,v$ with zero constant coefficient, $P(u)-P(v)$ equals $u-v$ times a unit with constant coefficient one. Hence

$$f(x^2)=\left(\sum_{i\ge0}x^{3^i}\right)^2.$$

For $i\le j$ we have $3^j\le3^i+3^j<3^{j+1}$. The sum determines $j$, then $i$. Equal powers give one ordered pair and unequal powers give two. This proves both equivalences.

## Verification

Extract the project and run lake update. Then run lake build. TernarySquare.A376226 proves both equivalences. Lean uses the first L summands only. When $3^L>2n$, square_coeff is already exact.

## Source and scope

Paul D. Hanna · 2024-10-04 · [OEIS A376226](https://oeis.org/A376226) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A376/A376226.seq). An [earlier proof](https://github.com/the-omega-institute/trureturing/issues/18804) derives both laws using the inverse polynomial and the square of a series. See also the [subsequent review](https://github.com/the-omega-institute/trureturing/issues/19828). This Lean formalization covers any integral series satisfying the equation and initial conditions. This note has not been peer reviewed and makes no claim of priority.
