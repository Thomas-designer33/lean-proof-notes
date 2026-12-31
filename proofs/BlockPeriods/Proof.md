# Prime periods for noncrossing partitions

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Partition cyclically ordered points into noncrossing blocks of distinct sizes. Why does the count repeat every 4 steps modulo 2 and every 18 steps modulo 3? One formula explains both.

## A common period formula

Let $a(n)$ be the count with $a(0)=1$. For every prime $p$ and every positive common multiple $L$ of $1,\ldots,p$ we have the following period. Taking $L=2$ or $6$ gives the two proposed congruences. Minimality is not asserted.

$$a(n+pL)\equiv a(n)\pmod p.$$

## Only the small block counts matter

Write $Q_b(n)$ for the number of unordered decompositions of $n$ into $b$ distinct positive parts. For each such set of sizes, Kreweras's type formula gives $(b-1)!\binom{n}{b-1}$ noncrossing partitions, as in [Kim, equation (5)](https://arxiv.org/pdf/0908.2641#page=3). Thus for $n>0$,

$$a(n)=\sum_{b=1}^{n}n^{\underline{b-1}}Q_b(n).$$

From $b=p+1$ on, the factorial kills the weight modulo $p$. The other weights are integral polynomials in $n$ and are unchanged modulo $p$ by a shift of $pL$. Only $Q_b$ for $b\le p$ remain.

## Enlarging the step of a difference

Write $\Delta_h f(n)=f(n+h)-f(n)$. Subtract one from every part, deleting the zero if present. For $n\ge1$ and $b\ge2$ this gives

$$\Delta_b Q_b=Q_{b-1},\qquad Q_1=1.$$

Suppose $\Delta_L^{b-1} Q_{b-1}=0$. Differences commute, so $\Delta_L^{b-1} Q_b$ has period $b$ and hence period $L$. One more difference kills it. Modulo $p$ the binomial theorem now gives

$$\Delta_{pL}Q_b=\Delta_L^p Q_b=0\qquad(1\le b\le p).$$

At $n=pL$ only the single block survives, with weight one. This matches the empty partition.

## Verification

Extract the project and run lake update. Then run lake build. BlockPeriods.general proves the common period theorem. Theorems four and eighteen specialize it.

## Source and scope

Peter Kildeager · 2023-03-14 · [OEIS A361529](https://oeis.org/A361529) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A361/A361529.seq). Lean starts with the integer sequence defined by the distinct-part recurrence and the Kreweras sum, including index zero. Its interpretation uses the cited type formula and the subtraction bijection above. The project does not reprove the classical enumeration theorem. This note has not been peer reviewed and makes no claim of priority.
