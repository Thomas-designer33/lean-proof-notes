# A carry saves two coins

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The denominations are $C_j=j\cdot j!$, beginning $1,4,18,96,\ldots$. Does taking the largest affordable coin always minimize the count? Antti Karttunen raised this question in [A276328](https://oeis.org/A276328). The answer is yes.

## The cost of adding one coin

Write $G_j(x)$ for the greedy count using the first $j$ denominations. We prove by induction on $j$ that whenever $i\le j$,

$$G_j(x+C_i)\le G_j(x)+1.$$

With only units this is equality. Introduce $D=C_{j+1}$ and write $x=qD+r$ with $0\le r<D$. Adding $D$ costs exactly one more coin. Adding an older $C_i$ with $r+C_i<D$ is covered by induction. The key step is reaching or crossing $D$.

## A factorial identity

Put $u=r+C_i-D$. The definition of the coins gives

$$D+jC_{j-1}=(j+3)C_j,\qquad u+(j+3)C_j=r+C_i+jC_{j-1}.$$

For the old system, the left side contributes exactly $j+3$ extra largest coins. On the right, start at $r$ and apply the inductive bound for each added coin. With $C_0=0$ this gives

$$G_j(u)+j+3\le G_j(r)+1+j.$$

Thus $G_j(u)\le G_j(r)-2$. Even after counting the new denomination from the carry, the total is at least one below the original $G_j(r)$. This completes the induction.

## Comparing two strategies

Build any representation by adding its coins one at a time from zero. After $s$ additions the greedy count is at most $s$, and the greedy algorithm realizes its own count. It is therefore optimal. In particular, the rule taking the largest denomination dividing the current remainder produces a representation, proving the second prediction

$$\mathrm{A276328}(n)\le\mathrm{A276332}(n).$$

## Verification

Extract the project and run lake update. Then run lake build. FactorialCoins.oneMore handles adding a coin and carrying. Theorem greedy verifies the one-coin recurrence, least and achieved establish optimality and attainment, and divisors covers the divisor rule.

## Source and scope

Antti Karttunen · 2016-08-30 · [OEIS A276328](https://oeis.org/A276328) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A276/A276328.seq). See [A001563](https://oeis.org/A001563) for the denominations and [A276332](https://oeis.org/A276332) for the divisor rule. For general background on extending coin systems see [Combinatorics of the change-making problem](https://arxiv.org/abs/0801.0120). The inequality here is proved directly. This note has not been peer reviewed and makes no claim of priority.
