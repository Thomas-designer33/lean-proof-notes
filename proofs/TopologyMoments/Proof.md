# One geometric series in two halves

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A proposed formula for a finite topology count contains both a Lerch transcendent and a polylogarithm. Putting the odd and even indices back together explains the pair.

## Read the weights from the recurrence

A122835 counts labeled topologies in which every pair of open sets is comparable or disjoint. Take the recurrence in the entry, with $a_0=1$ and, for $n>0$,

$$a_n=2^{n-1}-1+\sum_{k=0}^{n-1}\binom nk a_k.$$

Set $M_n=\sum_{j\ge0}j^n/2^j$, using $0^0=1$, so $M_0=2$. For $n>0$, shift the index and expand to get

$$2M_n=\sum_{j\ge0}\frac{(j+1)^n}{2^j}=\sum_{k=0}^n\binom nk M_k.$$

Removing the last term leaves the binomial transform of the lower moments. Substitution and $\sum_{k<n}\binom nk=2^n-1$ give by induction

$$a_n=\frac34 M_n-\frac12.$$

## Odd indices supply the half shift

For positive $n$, index zero contributes nothing. Separating $j=2r$ from $j=2r+1$ gives

$$M_n=2^n\sum_{r\ge1}\frac{r^n}{4^r}+2^{n-1}\sum_{r\ge0}\frac{(r+1/2)^n}{4^r}.$$

The first series is a polylogarithm and the second a Lerch transcendent. Using their definitions gives the proposed expression, with the original $k$ and $n$ read as the same index.

$$a_n=\frac{3\cdot2^n}{8}\left(\Phi(1/4,-n,1/2)+2\operatorname{Li}_{-n}(1/4)\right)-\frac12.$$

Both series converge absolutely. The factor $2^n/8$ also avoids negative natural-number exponents at $n=1,2$.

## Verification

Extract the project and run lake update. Then run lake build. TopologyMoments.moment verifies the moments, polyConv and lerchConv verify convergence, and conjecture checks the closed form.

## Source and scope

Vladimir Reshetnikov · 2011-01-07 · [OEIS A122835](https://oeis.org/A122835) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A122/A122835.seq). The starting point is the entry's binomial recurrence. Michael Somos gave an equivalent exponential generating function on the same date. This proof derives the special-function expression directly from the recurrence and does not re-formalize the topological classification. This note has not been peer reviewed and makes no claim of priority.
