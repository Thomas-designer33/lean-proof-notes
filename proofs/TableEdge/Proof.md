# The right edge of divisor difference tables

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

List the positive divisors in increasing order. Take successive differences, aligned at the left, until one entry remains. In the second table take absolute values after each difference. Two observations by Omar E. Pol say that for $n>1$ the last two column sums in each table are both $n$.

## A third common column sum

The last column contains only $n$. With $y$ the penultimate divisor, the preceding column sums to $y+(n-y)=n$. If a divisor $x$ precedes $y$, use the fact that the proper divisor $y$ satisfies $2y\le n$.

Now $n-y\ge y-x$, so neither difference needs a sign change. The third column from the right has the same sum in both tables and falls strictly short of $n$.

$$x+(y-x)+\big((n-y)-(y-x)\big)=n-y+x<n.$$

## Separation in the fourth column

Take $n=2p$ with $p\ge7$ prime. Its divisors are $1,2,p,2p$. The first differences are $1,p-2,p$ and the second differences are $p-3,2$, leaving a final signed difference of $5-p$.

The fourth column from the right sums to four in the ordinary table and $2p-6$ in the absolute table. The three common columns therefore give the longest uniformly guaranteed ending for rows of sufficient length.

$$1+1+(p-3)+(5-p)=4,\qquad 1+1+(p-3)+(p-5)=2p-6.$$

## Verification

Extract the project and run lake update. Then run lake build. TableEdge.lastTwo and third verify the common columns. The theorem fourth gives the separating prime family. The code counts from the right, starting at zero.

## Source and scope

Omar E. Pol · 2016-05-22 · [OEIS A273263](https://oeis.org/A273263) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A273/A273263.seq). See both original observations at [A273263](https://oeis.org/A273263#COMMENTS) and [A274533](https://oeis.org/A274533#COMMENTS). When there are only two divisors, only the two-column claim applies. This note has not been peer reviewed and makes no claim of priority.
