# Eliminating the Catalan series leaves a fourth power

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Let $C=x+C^2$ be the Catalan series with zero constant term and let $xA+x^2A^2=C^2$. Paul D. Hanna observed that coefficient $n$ of $A$ is odd exactly when $n=2\cdot4^j-1$. One elimination explains the sparse pattern.

## Add the equation to its square

Reduce coefficients modulo two and write $B=xA$. Squaring preserves addition in characteristic two. Adding the next two equations cancels the middle term $B^2$.

$$B+B^2=C^2,\qquad B^2+B^4=C^4.$$

Since $C+C^2=x$, the sum of the right sides is its square. Hence

$$B+B^4=x^2.$$

## Divide the index by four

Put $b_m=[x^m]B$. Taking fourth powers multiplies each index by four and leaves its coefficient unchanged. For $m>0$ we have

$$b_m=\mathbf{1}_{m=2}+\begin{cases}b_{m/4}&4\mid m,\\0&4\nmid m.\end{cases}$$

Stripping off factors of four yields a one precisely when the remaining index is two. The nonzero terms of $B$ are exactly $x^{2\cdot4^j}$. Undoing the shift $B=xA$ gives

$$A(x)\equiv\sum_{j\ge0}x^{2\cdot4^j-1}\pmod 2.$$

## Verification

Extract the project and run lake update. Then run lake build. FourthPowers.eliminate and reduce verify elimination and reduction. Theorems coeffRule, hits and misses cover every positive index, and Hanna gives the equivalence.

## Source and scope

Paul D. Hanna · 2016-06-10 · [OEIS A273958](https://oeis.org/A273958) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A273/A273958.seq). The [original sequence A273958](https://oeis.org/A273958#COMMENTS) starts at index one. The Lean result applies to all integer formal series satisfying the two equations, with no analytic convergence assumption. This note has not been peer reviewed and makes no claim of priority.
