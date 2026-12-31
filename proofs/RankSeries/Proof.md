# Two limits and a misplaced digit

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A295061 suggests two limits for the ratio of consecutive terms. Both parity classes do converge, but one limit begins with $1.90$. A geometric series identity gives rigorous intervals.

## Counting the holes in a complementary sequence

Let $a,b$ be strictly increasing and partition the positive integers, with $a_0=1,a_1=3$ and $a_{n+2}=4a_n+b_{n+1}$. Index from zero. We have $a_i\le i+t+1$ precisely when $b_t>i+t+1$. Among the first $i+t+1$ positive integers at least $i+1$ belong to $a$ exactly when at most $t$ belong to $b$.

$$b_t=t+1+\sum_{i\ge0}[a_i\le i+t+1].$$

Put $z=1/4$ and $W_t=\sum_{n\ge0} b_{t+2n}z^n$. Each hole $i$ contributes one from index $K_i$ onwards, for a total weight $z^{K_i}/(1-z)$.

$$K_i=\max\left(0,\left\lceil \frac{a_i-i-t-1}{2}\right\rceil\right).$$

## A formula with a controlled remainder

Retain the first $J$ holes and put

$$H_t=\frac{t+1}{1-z}+\frac{2z}{(1-z)^2}+\frac{\sum_{i<J}z^{K_i}}{1-z}.$$

If $a_J\ge J+t+1$ and subsequent gaps in $a$ are at least two, the thresholds $a_i-i-1$ grow by at least one per step. Starting at $K_J$, the number of omitted holes contributing at step $n$ is at most $2(n-K_J+1)$. Summing this linear majorant gives

$$H_t\le W_t\le H_t+\frac{2z^{K_J}}{(1-z)^2}.$$

Take $J=4$. Complementarity gives $b_1=4$, hence $a_2=8$, then $b_2=5,b_3=6$, so $a_3=17,a_4=38$. The recurrence forces gaps of at least five from $a_2$ onwards.

## Telescoping to the limits

Multiply the recurrence along each parity class by $z^{n+1}$ and telescope. Then $a_{2n}z^n$ and $a_{2n+1}z^n$ tend to $X=1+zW_1$ and $Y=3+zW_2$ respectively. Both are positive. The bounds give

$$1.9056<\frac YX<1.9057,\qquad 2.0990<\frac{4X}Y<2.0991.$$

These are the even and odd limits of $a_{n+1}/a_n$, with product four. Any convergent subsequence contains infinitely many terms of one parity, ruling out a further limit beginning with $1.09$.

## Verification

Extract the project and run lake update. Then run lake build. RankSeries.estimate bounds the remainder, A295061 proves the two rational enclosures and the product, and onlyTwo excludes other subsequential limits.

## Source and scope

Clark Kimberling · 2017-11-18 · [OEIS A295061](https://oeis.org/A295061) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A295/A295061.seq). The [decimals in the source entry](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A295/A295061.seq) are read as decimal prefixes. The proof assumes the specified increasing complementary solution. This note has not been peer reviewed and makes no claim of priority.
