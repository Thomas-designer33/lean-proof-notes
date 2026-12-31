# When the continued fraction overtakes the sine recurrence

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Let $a_n$ be the sine recurrence and $b_n$ the comparison sequence allowing part sizes 1, 2 or 3 modulo 6 from the preceding note. Write $c_n$ for the continued-fraction coefficients of A088353. Then $a_n\le b_n\le c_n$, with $a_n=c_n$ precisely for $0\le n\le10$.

## Define the fraction level by level

Index the levels by $d$ starting outside at zero. The required series is $T_0$. Each level describes ordered sequences of allowed parts. Multiplying out the denominator gives a convolution with nonnegative weights.

$$T_d=\frac{1}{1-x^{3d+1}-x^{3d+2}-x^{3d+3}T_{d+1}}.$$

Replace deeper levels temporarily by one. At depth $r$ every coefficient through degree $r$ has stabilized, since descending a level consumes at least one degree. This gives a coefficientwise definition of the infinite fraction.

## A periodic lower bound from the inner level

Write $t_j=[x^j]T_1$. At the outside level sizes 1 and 2 have unit weight, and each size $k\ge3$ has weight $t_{k-3}$. The inner level starts at size 4, so a degree below 8 uses at most one nonempty part. Its support there is exactly $0,4,5,6$ with unit coefficients, since the next level starts at size 7.

This matches the first ten sizes exactly. Appending a part of size 6 at the inner level gives $t_{j+6}\ge t_j$, propagating the periodic lower bound to all sizes.

## After the first strict gap

Two parts of size 4 give 8, so size 11 has outer weight at least one and periodic weight zero. At every $n\ge11$ the remaining $n-11$ can be filled with ones, keeping the inequality strict. The previous equality $a_n=b_n$ through 24 completes the argument.

## Verification

Extract the project and run lake update. Then run lake build. SineFraction.stable and equation define the continued fraction, major and compare give the weight and coefficient bounds, and answer gives the equality range. SineBound is included.

## Source and scope

Griffin N. Macris · 2016-04-06 · [OEIS A265826](https://oeis.org/A265826) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A265/A265826.seq). The first conjecture is in [A265826](https://oeis.org/A265826#COMMENTS), with the fraction from [A088353](https://oeis.org/A088353). The [preceding note](https://power-series-lean-notes.sparseridge256.chatgpt.site/SineBound-en.html) treats the other conjecture. This note has not been peer reviewed and makes no claim of priority.
