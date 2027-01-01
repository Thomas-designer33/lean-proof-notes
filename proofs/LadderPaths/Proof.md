# When a path gets stuck on a two-row grid

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Record one symbol per visited column. Two local conditions determine the path and give a finite formula for A213274, the exact onset of column stability and the last entry of every row.

## Read backwards from the terminal vertex

On a grid of two rows and n columns, a directed path joins horizontal or vertical neighbors. Vertices cannot repeat, and nonconsecutive vertices cannot be neighbors. A path is complete if no legal vertex can be appended at its terminal end. As in the table, k counts vertices and T(n,k) is half the number of such directed paths. We take n ≥ 2 and k ≥ 3.

Horizontal travel cannot reverse. At most one vertical step separates consecutive horizontal moves. Reversing would revisit a vertex or trace three edges of a unit square, leaving its fourth edge as a forbidden chord.

The terminal vertex must therefore be on the left or right boundary, or one more outward step would be possible. Reflect horizontally if necessary to put the terminal vertex on the left. Reading backwards, write 0 for a column visited once and 1 for a column visited twice.

## Two rules

Consecutive ones are forbidden because they create a square with a chord. Conversely, nonadjacent columns cannot touch, and adjacent columns have an extra horizontal contact only when both are filled.

One of the first two symbols must be 1. With 00 the terminal vertex allows another vertical step. With 01 or 10 every extension would repeat a vertex or create a chord. The boundary side, terminal row and word now specify a complete path uniquely. Two sides and two rows give four paths, hence two after the prescribed division.

## Count doubled columns and then restrict the width

With d+1 doubled columns the occupied width is m=k−d−1. After 10 we place d nonadjacent ones in m−2 columns. After 01 the third column, if present, must be 0. Shifting the ith chosen position left by i−1 turns nonadjacent choices into unrestricted ones. The two starts give the two binomial coefficients below, taken as zero when the upper index is too small.

$$T(n,k)=2\!\!\sum_{\substack{0\le d\le k-3\\k-d-1\le n}}\!\!\left[\binom{k-2-2d}{d}+\binom{k-3-2d}{d}\right].$$

## When does a column stabilize

The widest words have d=0 and use k−1 columns. Both starts are possible. Thus column k stabilizes exactly at n=k−1. Interleaving the two binomial coefficients as even and odd terms gives the proposed sum.

$$T(n,k)=2\sum_{j=0}^{k-2}\binom{k-2-j}{\lfloor j/2\rfloor}=2\,\mathrm{A097333}(k-2),\qquad n\ge k-1.$$

Doubled columns cannot be adjacent, so the length is at most n plus half of n rounded up. Alternation attains this bound. The count also shows that every length from 3 to this maximum occurs. At the maximum all n columns must be visited. Odd widths force alternation, while even widths allow n/2+1 words.

$$L_n=\left\lceil 3n/2\right\rceil,\qquad T(n,L_n)=\begin{cases}n+2&n\text{ even},\\2&n\text{ odd}.\end{cases}$$

## Verification

Extract the project and run lake update. Then run lake build. Theorem orientation excludes reversals. Theorems encoding and exact_count give the bijection and finite sum. Theorem A213274 proves the stability threshold and length support. Theorems maximum and longest handle the extremal length and final entry.

## Source and scope

Christopher Hunt Gribble · 2012-06-08 · [OEIS A213274](https://oeis.org/A213274) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A213/A213274.seq). We use [Gribble's directed paths](https://oeis.org/wiki/Complete_non-self-adjacent_paths), testing extension at the terminal end. The original table and [A097333](https://oeis.org/A097333) propose or record the related formulas. [A215107](https://oeis.org/A215107) tabulates maximum lengths on general rectangles. This note treats only two rows, counting the column and maximum questions together. This note has not been peer reviewed and makes no claim of priority.
