# One threshold for the floors of squares

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Samuel Vodovoz suggested that the number of distinct values of $\lfloor i^2/n\rfloor$ for $0\le i\le n$ is $\lfloor(3n+4)/4\rfloor$. This is true for every $n\ge2$. The only positive exception is $n=1$, where 0 and 1 give two values but the formula gives one.

## First no gaps, then no repeats

Set $f(i)=\lfloor i^2/n\rfloor$ and $t=\lceil n/2\rceil$. The gap between consecutive squares is $2i+1$. For $i<t$ it is at most $n$, so the floor increases by at most one. No integer from 0 through $f(t)$ is missed.

For $i\ge t$ the gap is at least $n$. Each of the remaining $n-t$ steps contributes exactly one new value. The total is therefore

$$D(n)=f(t)+1+n-t=1+\left\lfloor\frac{3n}{4}+\frac{(2t-n)^2}{4n}\right\rfloor.$$

## A remainder too small to cross the boundary

Since $2t-n$ is zero or one, the correction is at most $1/8$ for $n\ge2$. The next strictly larger integer is at least $1/4$ above $3n/4$. Thus the correction has no effect on the floor, giving

$$D(n)=1+\left\lfloor\frac{3n}{4}\right\rfloor=\left\lfloor\frac{3n+4}{4}\right\rfloor.$$

For $n=1$ the correction is exactly $1/4$ and reaches the next integer. This explains the exception.

## Verification

Extract the project and run lake update. Then run lake build. FloorSquares.pivot proves the counting principle for monotone functions. Theorems countAtMid and count apply it to squares, and exception verifies the boundary correction.

## Source and scope

N. J. A. Sloane · [OEIS A037915](https://oeis.org/A037915) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A037/A037915.seq). [Samuel Vodovoz's observation of June 15, 2015](https://oeis.org/A037915#COMMENTS) concerns a positive denominator. The correction concerns the range of this interpretation. The definition of A037915 itself is unchanged. This note has not been peer reviewed and makes no claim of priority.
