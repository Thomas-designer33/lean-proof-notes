# A minimizing order for the Hessenberg permanent

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

How should we assign $1,\ldots,n+1$ to the diagonals to minimize the permanent? From order two on, a minimizing assignment reads upwards in increasing order, starting with the subdiagonal.

## Start with the first column

An upper Hessenberg–Toeplitz matrix has subdiagonal $s$, first row $f_0,\dots,f_{n-1}$ and zeros below the subdiagonal. The $n+1$ labels occur once each. Let $P_m$ denote the permanent of its leading block of order $m$, with $P_0=1$.

$$P_{m+1}=\sum_{i=0}^m w_i P_{m-i},\qquad w_i=s^i f_i.$$

The first column uses either row one or row two. Taking row two contributes a factor of $s$ and shifts the first row one place to the left. Repeat until the first row is used. This gives the displayed identity.

## A comparison by partial sums

Choose $s=1$ and $f_i=i+2$ and call the resulting permanent $Q_m$. The weights $u_i=i+2$ make $Q_m$ increasing. Suppose first that $f_0\ge2$. For $2\le k\le n$, the $k+1$ distinct positive labels comprising $s$ and the first $k$ entries give

$$s+\sum_{i<k}f_i\ \ge\ 1+\sum_{i<k}(i+2).$$

Passing from $f_i$ to $w_i$ adds at least $(s-1)f_1\ge s-1$ in the second term alone. This covers the entire possible shortfall. The one-term inequality is precisely $f_0\ge2$, so every partial sum of $w$ dominates its counterpart for $u$.

Since $Q_{m-i}$ decreases with $i$, summation by parts preserves the comparison under these weights. Induction now gives

$$P_{m+1}\ge\sum_{i=0}^m w_i Q_{m-i}\ge\sum_{i=0}^m u_i Q_{m-i}=Q_{m+1}.$$

## When the main diagonal is one

It remains to handle $f_0=1$. Now $s\ge2$ and, for $i\ge1$, the two distinct integers $s,f_i$ are both at least two. Thus $sf_i\ge6$ and $w_i\ge3\cdot2^i$. Use weight one at index zero and these lower bounds thereafter. The resulting sequence $R_m$ satisfies $P_m\ge R_m$.

Shift each convolution and eliminate its arithmetic or geometric tail to get

$$\begin{aligned}Q_m&=4Q_{m-1}-2Q_{m-2} &&(m\ge3),\\ R_m&=3R_{m-1}+4R_{m-2} &&(m\ge2).\end{aligned}$$

We have $R_2=Q_2=7$ and $R_3=25>24=Q_3$. For $m\ge4$ use $Q_{m-1}\le4Q_{m-2}$ to obtain

$$Q_m\le3Q_{m-1}+4Q_{m-2}\le3R_{m-1}+4R_{m-2}=R_m.$$

This completes the induction. The minimum is $Q_m$ from order two on. At order one we may put one on the diagonal. Hence the conjectured recurrence starts at order four, with initial values $1,1,7,24$ beginning at order zero.

## Verification

Extract the project and run lake update. Run lake build. LeastPerm.first expands Mathlib’s Matrix.permanent. LeastPerm.A403329 proves attainment and minimality, the four initial values and the recurrence for all later terms.

## Source and scope

Stefano Spezia · Fatih Sik · 2026-12-10 · [OEIS A403329](https://oeis.org/A403329) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A403/A403329.seq). The matrix convention follows [Fatih Sik’s description](https://github.com/FatihSik/oeis/tree/main/A403325-hessenberg-toeplitz). The result concerns the minimum permanent only. This note has not been peer reviewed and makes no claim of priority.
