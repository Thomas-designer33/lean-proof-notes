# Which way to round on a sine wave

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Sort $i=1,\ldots,n$ by increasing $\sin(2\pi i/(n+1))$, placing the smaller index first in a tie. Robert G. Wilson v observed two floor sequences at the ends. Finding the sample nearest a quarter period determines both.

## Rounding up at the peak

Put $N=n+1$. On the first half of the period the sine value can be written as

$$\sin\frac{2\pi i}{N}=\cos\left(\frac{\pi}{2N}|4i-N|\right).$$

The cosine argument lies in $[0,\pi/2]$, where a smaller argument means a greater height. The interior of the second half has negative sine. Thus the maximum is attained nearest $N/4$. In a tie the larger index is last.

$$L(n)=\left\lfloor\frac{N+2}{4}\right\rfloor=\left\lfloor\frac{n+3}{4}\right\rfloor.$$

More precisely, $t=L(n)$ satisfies $-2<4t-N\le2$. A larger index has distance strictly above 2 and a smaller one has distance at least 2. This settles the tie convention too.

## Reflection gives the trough

Reflection $i\mapsto N-i$ reverses both the heights and the index order, since

$$\sin\frac{2\pi(N-i)}{N}=-\sin\frac{2\pi i}{N}.$$

The last index therefore reflects to the first one, including all ties.

$$F(n)=N-L(n)=\left\lfloor\frac{3n+4}{4}\right\rfloor.$$

Thus the first index is [A037915](https://oeis.org/A037915) at $n$ and the last is [A002265](https://oeis.org/A002265) at $n+3$. The first formula also occurs in [Note 113](https://power-series-lean-notes.sparseridge256.chatgpt.site/FloorSquares-en.html#question), where the square-floor interpretation requires $n\ge2$. The sine result includes $n=1$.

## Verification

Extract the project and run lake update. Then run lake build. SineEndpoints.nearest and maximum handle proximity and equal heights. Theorems last and first give the exact indices.

## Source and scope

Robert G. Wilson v · 2016-11-26 · [OEIS A278703](https://oeis.org/A278703) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A278/A278703.seq). Following [the program for A278703](https://oeis.org/A278703#MATHEMATICA), the denominator is $n+1$ and sorting uses the value followed by the index. The proof compares exact real sines and makes no assumption about floating point rounding. This note has not been peer reviewed and makes no claim of priority.
