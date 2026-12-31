# Why one adjacent zero pair gives a Fibonacci convolution

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A binary word of length $N$ starts with one and has exactly one adjacent zero pair. Group the words by the number of adjacent one pairs. Omar E. Pol observed that the row sums form a Fibonacci self-convolution. Allowing any number of zero pairs explains the square.

## Remember the preceding bit

The coefficient of $x^n$ in $F_k$ or $G_k$ counts extensions of length $n$ after a one or a zero, respectively, creating exactly $k$ adjacent zero pairs. Overlaps count, so three consecutive zeros give two pairs. Split by the next bit to get

$$F_0=1+x(F_0+G_0),\qquad G_0=1+xF_0,$$

$$F_{k+1}=x(F_{k+1}+G_{k+1}),\qquad G_{k+1}=x(F_{k+1}+G_k).$$

Write $D=1-x-x^2$. Elimination gives $DG_0=1$, $DG_{k+1}=x(1-x)G_k$ and $DF_{k+1}=x^2G_k$. Consequently

$$F_{k+1}=\frac{x^2[x(1-x)]^k}{(1-x-x^2)^{k+2}}.$$

## Where the row index goes

Setting $k=0$ gives $F_1=(x/D)^2$. The initial one takes up one position, so extract the coefficient of $x^{N-1}$. There must be a change from a one to a zero. Removing that transition and the unique zero pair leaves at most $N-3$ adjacent one pairs. Thus the columns capture every word.

$$\sum_{j=0}^{N-3} T(N,j)=\sum_{i+\ell=N-1}\mathrm{Fib}_i\,\mathrm{Fib}_{\ell},\qquad N\ge3.$$

## Verification

Extract the project and run lake update. Then run lake build. MarkedPairs.allHits proves the formula for arbitrary counts, squareGF derives the square, transition checks the column range, and rowSum takes the word counts to the convolution.

## Source and scope

Jeremy Dover · 2016-07-04 · [OEIS A274742](https://oeis.org/A274742) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A274/A274742.seq). The [A274742 observation](https://oeis.org/A274742#COMMENTS) also follows from George J. Schaeffer’s 2004 interpretation of [A001629](https://oeis.org/A001629#COMMENTS) by deleting the leading one and complementing the remaining bits. The present argument also proves the generating function for arbitrary pair counts. This note has not been peer reviewed and makes no claim of priority.
