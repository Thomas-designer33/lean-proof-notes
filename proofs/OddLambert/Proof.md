# One odd divisor, three Lambert series

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A113411 separates the positive divisors of $2m+1$ into two groups modulo eight and takes the difference in their sizes. Each of three series records every divisor exactly once.

## Start with one denominator

Let $\chi(d)=(-1)^{\lfloor d/4\rfloor}$. On odd inputs this is positive one in residue classes one and three modulo eight, and negative one in classes five and seven. Thus $a(m)=\sum_{d\mid 2m+1}\chi(d)$. Where does a given divisor appear?

$$F_i(x)=\frac{x^i}{1-x^{2i+1}},\qquad m=i+(2i+1)j\iff 2m+1=(2i+1)(2j+1).$$

The divisor and its complementary divisor are positive odd integers. Hence $[x^m]F_i$ is the indicator of $2i+1\mid 2m+1$. In fact, every integer weight $w$ satisfies

$$[x^m]\sum_{i\ge0} w(2i+1)F_i(x)=\sum_{d\mid 2m+1} w(d).$$

## Why triangular numbers appear

The numbers $\binom i2$ and $\lfloor i/2\rfloor$ have the same parity. On increasing $i$ by one the first increments by $i$ and the second increments by one precisely when $i$ is odd. Both start at zero. Taking $w=\chi$ gives the generating function

$$A(x)=\sum_{i\ge0}(-1)^{\binom i2}\frac{x^i}{1-x^{2i+1}}.$$

## Negative indices supply the other half

Extend $F$ to integer indices. Clear negative exponents before expanding at zero to get

$$F_{-s-1}(x)=-F_s(x)\qquad(s\ge0).$$

For $c=0,1$, pair $j$ with $-j-1$. The two minus signs from the negative index cancel. Each pair supplies an even and an odd index, with their order determined by $c$.

$$\begin{aligned}\sum_{n\in\mathbb Z}(-1)^n F_{2n+c}(x)&=\sum_{j\ge0}(-1)^j\bigl(F_{2j}(x)+F_{2j+1}(x)\bigr)\\&=A(x).\end{aligned}$$

These are the two bilateral sums with denominator exponents $4n+1$ and $4n+3$. For the coefficient at $x^m$ one may take $N$ terms starting at zero and $M$ negative terms independently, subject only to $2N>m$ and $2M>m$.

## Verification

Extract the project and run lake update. Then run lake build. OddLambert.denominator and negativeDenominator check both denominator conventions, weighted handles arbitrary integer weights, and A113411 proves all three coefficient statements together.

## Source and scope

Peter Bala · 2021-01-07 · [OEIS A113411](https://oeis.org/A113411) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A113/A113411.seq). This concerns the three formal generating functions marked conjectural in the [entry](https://oeis.org/A113411/internal). The proof uses no analytic continuation and does not address the separate numerical expression involving gamma functions. This note has not been peer reviewed and makes no claim of priority.
