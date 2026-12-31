# The missing step of size 25

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Let $a_0=1$ and $a_n=\sum_{k=1}^n \lceil\sin k\rceil a_{n-k}$, in radians. The second upper bound proposed by Macris, $a_n\le\mathrm{A059633}(n+2)$, holds for every $n\ge1$. Equality occurs precisely for $1\le n\le24$.

## Turn the bound into a positive recurrence

Set $g_k=1$ on residues 1, 2 and 3 modulo 6, and zero otherwise. Start with $b_0=1$ and replace the sine weights by $g_k$. Since $g_{k+3}+g_k=1$, two convolutions three steps apart combine to a full partial sum.

$$b_{n+4}+b_{n+1}=\sum_{j=0}^{n+3}b_j,\qquad b_{n+5}+b_{n+2}=2b_{n+4}+b_{n+1}.$$

The second identity follows by subtraction. Together with $b_1,b_2,b_3,b_4=1,2,4,7$, it uniquely determines the shifted A059633. The extra $b_0$ is only a starting value.

## One angle bound covers four blocks

Write $k=6q+r$ with $0\le q\le3$ and $1\le r\le6$. From $3.14<\pi<3.1416$ we get $0\le 2q\pi-6q<1$ and $(2q+1)\pi<6q+4$. Thus in the first 24 steps sine is positive for $r\le3$ and nonpositive for $r\ge4$. On the other hand, $7\pi<25<8\pi$.

The weights agree through size 24, but the sine weight at 25 vanishes. Sine cannot be minus one at a positive integer argument, since the double angle would have zero sine, contradicting irrationality of pi.

## One gap controls the tail

The first two weights in the periodic sequence equal one. Hence $b_{j+2}\ge b_{j+1}+b_j$, giving $\sum_{i<j}b_i<b_{j+1}$ by induction. At $n=25+m$, replace earlier $a$ values by $b$ using the induction hypothesis. For $m\ge1$ the entire sine contribution from size 25 onward is at most

$$\sum_{i<m}b_i=b_{m-1}+\sum_{i<m-1}b_i<b_{m-1}+b_m.$$

The right side uses only sizes 26 and 25 of the periodic recurrence. For $m=0$ compare zero with $b_0$. The strict gap therefore persists forever.

## Verification

Extract the project and run lake update. Then run lake build. SineBound.ceiling checks rounding, window handles the angles, first, recurrence and unique identify the comparison sequence, and bound gives the inequality and equality range.

## Source and scope

Griffin N. Macris · 2016-04-06 · [OEIS A265826](https://oeis.org/A265826) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A265/A265826.seq). See the second observation in [A265826](https://oeis.org/A265826#COMMENTS) and the recurrence and offset of [A059633](https://oeis.org/A059633#FORMULA). Comparison starts at $n=1$ since the latter entry starts at index 3. This note has not been peer reviewed and makes no claim of priority.
