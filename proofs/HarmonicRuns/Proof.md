# Why the denominators jump by 26 or 28

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Rearrange the alternating harmonic series to approach 2. Add positive terms until the sum passes 2, then take negative terms until it falls below 2. The first run ends at denominator 15. Each later run takes exactly 13 or 14 positive terms. About 64.95% of these runs are long.

## Writing down a crossing

Take the positive and negative terms in their respective original orders. Write P for the total added and Q for the total subtracted.

$$P_m=\sum_{j=0}^{m-1}\frac1{2j+1},\qquad Q_n=\sum_{j=1}^n\frac1{2j}.$$

With n negative terms taken, let m=m(n) be the cumulative number of positive terms needed for the first crossing. Write D(n) for the final positive denominator of run n+1.

$$P_{m-1}<2+Q_n<P_m,\qquad D(n)=2m-1.$$

The first crossings occur at m(0)=8, m(1)=21 and m(2)=35. Direct rational comparison at the two endpoints m−1 and m proves each assertion. The resulting denominators are 15, 41 and 69.

## Why equality cannot intervene

Numbers representable with an odd denominator are closed under addition and subtraction and include every P. Splitting the harmonic sum into odd and even indices gives

$$2Q_n=P_{\lfloor(n+1)/2\rfloor}+Q_{\lfloor n/2\rfloor}.$$

If some Q with positive index admitted an odd denominator, repeatedly halving the index and rounding down to 1 would make Q(1)=1/2 admit one as well. This is impossible. At n=0 the strict inequalities for the first run already rule out equality.

## Pairing opposite ends

For n ≥ 2 maintain the following two bounds together. Both are 35 at n=2.

$$13n+9\le m(n)\le14n+7.$$

Pair each denominator with its reflection in a block. This counts the block twice, including the middle term when the length is odd. For positive x, y and v the comparison rests on

$$\frac1x+\frac1y-\frac2v=\frac{(x-y)^2-(x+y)(x+y-2v)}{2xyv}.$$

Take 13 terms starting at the m-th positive term, including the one that just crossed the target and 12 new terms. Put v=26(n+1). Paired denominators differ by at most 24 and satisfy x+y=4m+22 ≥ 2v+6. The numerator is bounded above by 24²−6(2v+6), which is negative.

$$P_{m+12}-P_{m-1}\le\frac{13}{26(n+1)}=Q_{n+1}-Q_n.$$

Now take 14 entirely new terms and put v=28(n+1). Here x+y=4m+28 ≤ 2v, so the right side of the identity is nonnegative.

$$P_{m+14}-P_m\ge\frac{14}{28(n+1)}=Q_{n+1}-Q_n.$$

## Advancing both bounds

The first inequality keeps 12 new terms below the new threshold. The second puts 14 new terms above it. Thus the next run has 13 or 14 positive terms. The lower bound advances by 13 and the upper bound by 14, closing the induction.

$$m(n+1)-m(n)\in\{13,14\},\qquad D(n+1)-D(n)\in\{26,28\}.$$

Because m increases each time, a single negative term always returns the sum below 2. Every intermediate sum of the next run differs from 2 by less than 1/(2n+2). This gives convergence of the whole rearrangement.

## How often the jump is 28

Write H for the harmonic numbers. The sum at each crest tends to 2, with P(m)=H(2m)−H(m)/2 and Q(n)=H(n)/2. In the harmonic asymptotic expansion the three constant contributions cancel.

$$4+o(1)=2H_{2m}-H_m-H_n=\log(4m/n)+o(1).$$

Let L(n) count jumps of 28 among the first n transitions. Then m(n)=8+13n+L(n), so

$$\lim_{n\to\infty}\frac{L(n)}n=\frac{e^4}4-13,\qquad \lim_{n\to\infty}\frac{n-L(n)}n=14-\frac{e^4}4.$$

## Verification

Extract the project and run lake update. Then run lake build. Theorems short, long and advance give the block bounds and induction. Theorem A350133 proves the jumps. Theorems one_negative, window and convergence cover the rearrangement, while long_frequency and short_frequency establish the limiting proportions.

## Source and scope

Greg Dresden · 2022-01-07 · [OEIS A350133](https://oeis.org/A350133) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A350/A350133.seq). We use the greedy prescription in the entry. The negative-term count starts at zero, so D(0) is term 1 of the original sequence. The frequency argument uses Real.tendsto_harmonic_sub_log from Mathlib. This note has not been peer reviewed and makes no claim of priority.
