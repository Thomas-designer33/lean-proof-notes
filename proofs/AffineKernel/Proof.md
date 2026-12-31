# Exactly two rows of states

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

How many states generate the periodic word $1,2,\ldots,n,1,\ldots$ from indices read least significant digit first in base $n-1$? The answer is exactly $2n$ for every $n\ge3$.

## Two parameters determine the residual word

Relabel the outputs from zero through $n-1$. After $e$ digits in base $b$, let the low digits encode $r$ and the remaining input encode $t$. Each state is a function as below. Distinct residual words must occupy different states, and using these words as states suffices for the digit transitions.

$$t\longmapsto b^e t+r\pmod n,\qquad 0\le r<b^e.$$

For $b=n-1$ the slopes are just one and minus one. Read the intercept at $t=0$ and recover the slope at $t=1$. These two slopes differ because $n\ge3$.

## All states are reachable

Lengths two and three realize the positive and negative slopes respectively. Since $(n-1)^2\ge n$, each length provides every residue as intercept. Thus both rows have $n$ states. Base $n+1$ gives only one row.

More generally, for $b\ge n$ every positive length admits all intercepts. The count then depends only on $b\bmod n$, giving an explicit threshold for eventual periodicity in each row.

## Verification

Extract the project and run lake update. Then run lake build. AffineKernel.description identifies the residual words. Theorems neder and plus count them, and periodic proves eventual periodicity in the base.

## Source and scope

Charlie Neder · 2019-03-02 · [OEIS A306640](https://oeis.org/A306640) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A306/A306640.seq). For the identification of minimal reverse-reading automata with decimation kernels see [Sutner and Tetruashvili, page 4](https://www.cs.cmu.edu/~sutner/papers/auto-seq.pdf#page=4). Lean counts distinct functions in the decimation kernel. This note has not been peer reviewed and makes no claim of priority.
