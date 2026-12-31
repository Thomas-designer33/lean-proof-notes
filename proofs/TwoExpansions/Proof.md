# One denominator, two binomial sums

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Why does an alternating half-length sum equal a longer positive sum? Two groupings of the same quadratic explain both the signs and the summation limits.

## Keep one free parameter

For $m\ge1,n\ge0$, consider the coefficient

$$[x^n]\frac{(1-x)^{-m-n}}{1-x+x^2}.$$

First write $1-x+x^2=(1-x)(1+x^2/(1-x))$. The geometric expansion of the second reciprocal gains two degrees per step, so it stops at $\lfloor n/2\rfloor$ for our coefficient.

$$\sum_{k=0}^{\lfloor n/2\rfloor}(-1)^k[x^{n-2k}](1-x)^{-m-n-1-k}=\sum_{k=0}^{\lfloor n/2\rfloor}(-1)^k\binom{m+2n-k}{n-2k}.$$

## Read the other sum backwards

Instead use $1-x+x^2=1-x(1-x)$. Each step gains only one degree. Set $k=n-j$ to get

$$\sum_{j=0}^{n}[x^{n-j}](1-x)^{-m-n+j}=\sum_{k=0}^{n}[x^k](1-x)^{-m-k}=\sum_{k=0}^{n}\binom{m+2k-1}{k}.$$

Both computations are finite identities. After multiplying the truncations by the quadratic, both remainders are divisible by $x^{n+1}$. The quadratic cancels because its constant term is 1.

## Recover the original identity

Setting $m=3n$ proves Bala's identity. At $n=0$ both sides are 1 with natural-number indices.

$$\sum_{k=0}^{\lfloor n/2\rfloor}(-1)^k\binom{5n-k}{n-2k}=\sum_{k=0}^{n}\binom{3n+2k-1}{k}.$$

## Verification

Extract the project and run lake update. Then run lake build. TwoExpansions.same checks coefficient preservation, positive is the two-parameter identity, and conjecture is the original instance.

## Source and scope

Peter Bala · 2024-06-04 · [OEIS A371787](https://oeis.org/A371787) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A371/A371787.seq). Seiichi Manyama's entry gives the alternating sum and a coefficient formula. Bala proposed the positive sum. Here both sums are derived from a common coefficient. This note has not been peer reviewed and makes no claim of priority.
