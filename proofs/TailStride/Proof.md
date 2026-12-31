# How many more terms to halve the tolerance?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Sum the reciprocals of the Fibonacci numbers, or of the largest binomial coefficient in each row. Halving the tolerance advances either cutoff by exactly one or two terms. This proves the first observation and corrects the proposed steps $2,3$ in the second.

## From denominators to tails

Let $d_i$ denote the positive denominator at position $i+1$, with $d_0=1$. Assume that it at most doubles in one step and at least doubles in two. Each parity class is bounded by a geometric progression, giving convergence.

$$d_{i+1}\le 2d_i\le d_{i+2},\qquad R_k=\sum_{i\ge k}\frac1{d_i},\qquad R_{k+2}\le \tfrac12 R_k\le R_{k+1}.$$

Let $k$ be the first index with $R_k<2^{-n}$. Two steps later the new tolerance is met. Conversely, if $j$ first meets that new tolerance, $R_{j-1}\le 2R_j$ shows that the old tolerance was met a step earlier. Thus $k+1\le j\le k+2$.

## Two denominators, one argument

The Fibonacci recurrence and monotonicity give both inequalities. In Pascal's triangle each entry is a sum of at most two entries from the preceding row. Two rows later the old middle entry contributes twice to the new middle entry along two paths.

For the binomial series beginning with row zero, the initial one cancels between the total and partial sums. The Fibonacci tolerance $2^{-(n+1)}$ just shifts the index by one.

## A counterexample with exact bounds

Splitting off one or two terms gives the bounds below. For the binomial series, $R_1\ge 1$ and $R_4\le 2(1/10+1/20)=3/10$. Hence $R_3\le 1/6+3/10<1/2$ and $R_2\le 1/3+R_3<1$. The step theorem now gives the first two cutoffs as 2 and 3, a difference of one.

$$\frac{2}{d_k}\le R_k\le 2\left(\frac1{d_k}+\frac1{d_{k+1}}\right).$$

## Verification

Extract the project and run lake update. Then run lake build. TailStride.stride is the general theorem, fibonacci and middle are its two applications, and start certifies the exact counterexample.

## Source and scope

Clark Kimberling · 2014-10-04 · [OEIS A248182](https://oeis.org/A248182) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A248/A248182.seq). Both observations are due to Clark Kimberling. See [A248178](https://oeis.org/A248178#COMMENTS) and [A248182](https://oeis.org/A248182#COMMENTS). For A248182 we sum over all rows, following its definition. The example in the cited snapshot writes a sum over odd rows only. Its numerical data agree with the all-row definition. This note has not been peer reviewed and makes no claim of priority.
