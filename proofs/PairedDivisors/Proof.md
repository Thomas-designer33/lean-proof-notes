# Two bilateral series, one divisor pair

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Write $\sigma(N)$ for the sum of the positive divisors. A single complementary pair explains why both series have coefficient $\sigma(3m+2)/3$ at degree $m$.

## Turn the negative tail around

Let $A(x)=\sum_{m\ge0}\sigma(3m+2)x^m/3$. The proposed identities are

$$A(x)=\sum_{k\in\mathbb Z}\frac{x^k}{(1-x^{3k+2})^2}=\sum_{k\in\mathbb Z}\frac{x^{5k+1}}{(1-x^{3k+1})^2}.$$

Set $k=-j-1$ in the first sum. Multiply top and bottom by $x^{2(3j+1)}$ and the term becomes the one at index $j$ in the second sum. The converse works as well. Both sums reduce to

$$\sum_{i\ge0}\frac{x^i}{(1-x^{3i+2})^2}+\sum_{j\ge0}\frac{x^{5j+1}}{(1-x^{3j+1})^2}.$$

## The two corrections cancel

Fix $N=3m+2$. In each complementary pair, one divisor is $2$ modulo $3$ and the other is $1$. Write $N=de$ uniquely in this order, with $d=3i+2$ and $e=3j+1$. Expanding the product gives

$$m=i+dj=5j+1+e(i-1).$$

Since $(1-z)^{-2}=\sum_{r\ge0}(r+1)z^r$, this pair contributes $j+1$ on the first side and $i$ on the second. If $i=0$ the second term starts too late to contribute, as required. Reading either equality backwards recovers the unique pair for each contribution.

$$(j+1)+i=\frac{e+2}{3}+\frac{d-2}{3}=\frac{d+e}{3}.$$

Sum over the pairs. Even the finite interval from $-M$ to $L-1$ suffices whenever $L,M>m$. Every omitted term starts above degree $m$, so the order of bilateral summation is immaterial.

## Verification

Extract the project and run lake update. Then run lake build. PairedDivisors.A033686 proves both formulas at every degree with independent cutoffs. The lemmas clear, balance and total verify the denominator and the divisor pairing.

## Source and scope

Peter Bala · 2021-01-07 · [OEIS A033686](https://oeis.org/A033686) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A033/A033686.seq). The proof starts from Vladeta Jovovic’s 2004 divisor sum in [A033686](https://oeis.org/A033686) and treats the final pair marked conjectural by Peter Bala in 2021. The equivalence with the lattice definition is outside the formalization. This note has not been peer reviewed and makes no claim of priority.
