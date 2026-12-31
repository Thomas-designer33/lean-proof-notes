# When exactly one small divisor fails the square test

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

For a positive integer $n$, let $a(n)$ count positive divisors $d$ with $d^2<n$ but $d^2\nmid n$. Robert Israel gave a family with count one and asked whether the converse holds.

## Pair divisors and subtract square divisors

Write $n=\prod p^{e_p}$ over its prime divisors. Pairing by $d\leftrightarrow n/d$ leaves at most one fixed point. Thus $\lceil T/2\rceil$ divisors satisfy $d^2\le n$, with $T=\prod(e_p+1)$.

If $d^2\mid n$, the exponent of $p$ in $d$ is at most $\lfloor e_p/2\rfloor$. Subtracting these divisors also removes the possible fixed point, so

$$a(n)=\left\lceil T/2\right\rceil-S,\qquad S=\prod_p(\lfloor e_p/2\rfloor+1).$$

## An exact formula for two primes

One prime factor gives zero, as does $n=1$. For $n=p^i q^j$ with distinct primes, set $r_i=\lceil i/2\rceil$ and $\epsilon_i=(i+1)\bmod2$. Expanding with $i+1=2r_i+\epsilon_i$ and $\lfloor i/2\rfloor+1=r_i+\epsilon_i$ gives $T-2S=2r_i r_j-\epsilon_i\epsilon_j$. Consequently

$$a(p^i q^j)=\lceil i/2\rceil\,\lceil j/2\rceil.$$

## Three primes already give too many

Every positive exponent satisfies $2(e+1)\ge3(\lfloor e/2\rfloor+1)$. With at least three distinct primes, multiplication gives $8T\ge27S$ and we also have $T\ge8$. Thus $a(n)\ge T/2-S\ge11T/54>1$.

It follows that the count is one precisely for $n=p^i q^j$ with distinct primes $p,q$ and $1\le i,j\le2$.

## Verification

Extract the project and run lake update. Then run lake build. UnpairedSquares.formula is the general count, twoFactors and many handle two and at least three distinct primes, and classification proves the equivalence.

## Source and scope

Juri-Stepan Gerasimov · 2015-09-15 · [OEIS A262202](https://oeis.org/A262202) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A262/A262202.seq). See Israel’s proposed converse dated 22 October 2015 in [A262202](https://oeis.org/A262202#COMMENTS). This note has not been peer reviewed and makes no claim of priority.
