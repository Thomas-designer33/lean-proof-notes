# How many pieces does the remainder graph need?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Plot the remainder n mod k against each positive integer k. With integer breakpoints the minimum number of pieces is strictly below √(8n) for positive n, and the ratio tends to one. A quotient difference over two steps explains the constant.

## An unexpected straight line

Fix a positive integer n and put yₖ=n mod k and qₖ=⌊n/k⌋. Let a(n) count the fewest pieces starting at k=1, including the constant ray beyond n. Adjacent unit intervals can be merged exactly when their slopes agree.

$$s_k=y_{k+1}-y_k=kq_k-(k+1)q_{k+1}.$$

Thus a(n) is one plus the number of slope changes. If qₖ=qₖ₊₂ then all three quotients agree, so the slope stays fixed. Call k a candidate if qₖ>qₖ₊₂, and let E count the candidates where the slopes still agree.

For n=5 the first three remainders are 0, 1, 2. The quotient falls from five to one but the points are collinear. There are four candidates. Subtract this one cancellation and add one to get four pieces.

## Where to split the sum

Put m=⌊√(2n+1)⌋. Compare the fractions two steps apart.

$$\frac nk-\frac{n}{k+2}=\frac{2n}{k(k+2)}.$$

For k<m the difference is at least one, making all first m−1 positions candidates. For k≥m the difference is below one, so the quotient drop is zero or one. The remaining candidate count is just a telescoping sum.

$$\sum_{k=m}^{n}(q_k-q_{k+2})=q_m+q_{m+1},\qquad a(n)+E=m+q_m+q_{m+1}.$$

## Cancellations are confined to the beginning

Suppose a candidate gives no bend. Write A=qₖ−qₖ₊₁ and B=qₖ₊₁−qₖ₊₂. Equating the two slopes gives

$$kA=(k+2)B,\qquad k(A-B)=2B.$$

As A+B>0, we have B>0 and the integer A−B is at least one. The second drop is therefore large.

$$k\le2B<2+\frac{2n}{(k+1)(k+2)}.$$

For k>2 this immediately gives (k−2)³<2n. Every cancellation is therefore in a short initial interval.

$$E\le 2+\sqrt[3]{2n}.$$

## A strict bound and the limit

Write x=√(2n). We only need to bound H=m+qₘ+qₘ₊₁. First use ⌊z⌋>z−1 and complete a square.

$$H>m-2+\frac{x^2}{m+1}=2x-3+\frac{(m+1-x)^2}{m+1}.$$

Keep the two distinct denominators for the upper bound. We have |m−x|(m+1)<x. For m≤x this follows from x<m+1. For m>x the left side is at most m²−x²≤1<x.

Hence (m−x)²(m+1)<x²/(m+1)≤n, giving

$$H-2x\le m+\frac nm+\frac n{m+1}-2x=\frac{(m-x)^2(m+1)-n}{m(m+1)}<0.$$

Subtract the cancellation count and divide by √(8n) to obtain the limit.

$$\sqrt{8n}-5-\sqrt[3]{2n}<a(n)<\sqrt{8n},\qquad \lim_{n\to\infty}\frac{a(n)}{\sqrt{8n}}=1.$$

## Verification

Extract the project and run lake update. Then run lake build. Theorems fits and minimal show that the bends are necessary and sufficient. Theorem count is the exact formula. Theorem loss bounds the cube of the excess loss in integers. Theorems upper and asymptotic check the strict inequality and limit.

## Source and scope

Luc Rousseau · 2018-08-18 · [OEIS A318126](https://oeis.org/A318126) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A318/A318126.seq). We use the integer breakpoints specified in the entry. The Lean predicate Fits requires one affine formula on each sampled interval without an interior cut. Slopes and intercepts can be integers since adjacent sample indices differ by one. Neighbouring pieces agree at their shared endpoint. This note has not been peer reviewed and makes no claim of priority.
