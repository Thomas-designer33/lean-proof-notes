# When does a leftmost digit walk need a new place?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Five permutation questions in different radices have the same answer. Give priority to the leftmost available digit. The first time one must add another place, every integer of the previous width has already occurred.

## A separate radix at each place

Number the places from the right, starting at zero, and give place $i$ radix $b_i\ge2$. Start at zero and change just one digit without repeating a number. Prefer the leftmost position within the current width that can give a new value. Extend the width only if none is available. Ties within a position may be broken arbitrarily.

$$W_0=1,\qquad W_{k+1}=b_k W_k,\qquad a(n)<W_k\ \Longleftrightarrow\ n<W_k.$$

Thus each initial interval $[0,W_k)$ maps onto itself. Every nonnegative integer belongs to some such interval.

## Use the last match

Let $T_k$ be the first time a value reaches or exceeds $W_k$. It exists since a finite interval cannot hold infinitely many distinct terms. At most one new place can be added, so $T_k<T_{k+1}$. Suppose by induction all shorter numbers are exhausted before $T_k$. Every term from $T_k$ up to $T_{k+1}$ then has exactly $k+1$ digits.

Fix a target of that width. Suppose a term in the segment agrees with its last $i$ digits. Take the last such match. The next step must change a place strictly to the right of place $i$ or increase the width. Otherwise the match would persist inside the segment.

Consequently the number obtained by setting place $i$ to its target digit has already appeared. Its width is still $k+1$, so it too lies in this segment. Starting with the empty suffix, extend the match to the entire target. Injectivity now gives $T_k=W_k$.

## Verification

Extract the project and run lake update. Then run lake build. LastSuffix.longer extends a suffix, permutation proves bijectivity, and exactTime and interval give the first exit and the interval equivalence.

## Source and scope

Rémy Sigrist · 2021-01-02 · [OEIS A340250](https://oeis.org/A340250) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A340/A340250.seq). Radices 2, 3 and 10 give A340250, [A340253](https://oeis.org/A340253) and [A340254](https://oeis.org/A340254). Successive integers starting at two or successive primes give [A340255](https://oeis.org/A340255) and [A340256](https://oeis.org/A340256). We read the wording and examples as a left-to-right search within the current width. The attached programs were not independently checked. Lean covers any infinite walk obeying this rule. This note has not been peer reviewed and makes no claim of priority.
