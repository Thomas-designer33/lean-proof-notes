# Why a greedy permutation follows two rays

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Start with 1, 2, 4, 6, 8, 3, 10, 12, 5, …, always choosing the least available integer. Why does 3 have to wait until position six, and 5 until position nine? Their positions come from a pair of complementary floor sequences.

## The rule and the formula

Starting at position 1, choose the least unused positive integer that preserves the following condition. For each k, once k and k+1 have appeared, their positions differ by at least k, whichever came first. We set a(0)=0 outside the selection process.

Let r be the positive square root of two. Index both position sequences starting at zero.

$$U_i=\lfloor(i+1/2)r\rfloor+1,\qquad V_i=U_i+2i+1.$$

The first two positions keep 1 and 2. For every i ≥ 1 we prove

$$a(U_i)=2i+2,\qquad a(V_i)=2i+1.$$

## Each position occurs once

The following counters track how many terms of each sequence have appeared by position n.

$$L(n)=\left\lfloor\frac{nr+1}{2}\right\rfloor,\qquad H(n)=n-L(n).$$

Solving the two floor inequalities using r²=2 gives

$$U_i\le n\iff i<L(n),\qquad V_i\le n\iff i<H(n).$$

For the first equivalence, nr cannot be an odd integer. For the second, use the alternate expression for V below. At every step L stays put or rises by one, and H makes the complementary change.

$$V_i=\lfloor(2+r)(i+1)-r/2\rfloor.$$

Thus U and V are strictly increasing, disjoint, and cover every positive position. Their first positions are 1 and 2. Exchanging the labels in this pair preserves the permutation.

## Why each choice is legal

Write P(k) for the position of label k. Each odd k ≥ 3 occurs exactly k steps after k+1. The preceding even label k−1 is still farther away because the evens occur in order. Labels 1 and 2 are exactly one step apart. This checks all required separations.

$$P(k)=P(k+1)+k\qquad(k\ge3,\ k\text{ odd}).$$

## Which neighbour rules out a smaller choice?

Suppose the proposed label at t is larger than k and k has yet to appear. Each even label precedes every larger one. Hence k is odd and at least 3, and k−1 has already appeared. If t is past the position of k+1, the distance from k+1 is still too small.

$$P(k+1)<t<P(k+1)+k.$$

Otherwise t is at or before the position of k+1. Write k=2i+1. Since r is less than two, U_i is at most k. The position of k−1 is at least 2. This time the other neighbour rules out k.

$$t\le P(k+1)=U_i\le k<P(k-1)+(k-1).$$

Every smaller unused label therefore has a specific obstruction. Choosing the least legal label at every step forces uniqueness.

## Exact slopes and direct evaluation

The floor errors give fixed bounds on the vertical deviation from each ray. For i ≥ 1,

$$1-r\le a(U_i)-rU_i<1,\qquad r-2\le a(V_i)-(2-r)V_i<0.$$

The sparse ray has exact slope 2−√2, about 0.585786, and its gaps are three or four. We can also evaluate any term directly. For n ≥ 3, if L(n) exceeds L(n−1), then a(n)=2L(n). Otherwise a(n)=2H(n)−1.

## Verification

Extract the project and run lake update. Then run lake build. Theorems cover and disjoint verify complementarity. Theorem blocked supplies the obstruction, greedy and determined establish the rule and uniqueness, and A355506, direct, gaps and rays give the conclusions.

## Source and scope

Ali Sada · 2022-07-04 · [OEIS A355506](https://oeis.org/A355506) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A355/A355506.seq). M. F. Hasler recorded the position conjecture on 4 July 2022 and the graphical observation on 9 May 2025. We use the known floor formulas in [A136119](https://oeis.org/A136119) and [A184119](https://oeis.org/A184119). The inverse permutation is [A353592](https://oeis.org/A353592). We count this as one problem. This note has not been peer reviewed and makes no claim of priority.
