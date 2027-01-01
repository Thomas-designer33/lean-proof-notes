# Which entries survive reversal?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Write 13 as two twos and nine ones. Reverse the list and the seven middle positions still agree. Why can we find all partitions with seven matches just by partitioning 6 into parts of size at least three?

## Offset d from the right

Write each partition of n in weakly decreasing order and compare it with its reverse, position by position. Let T(n,d) count the partitions with exactly n−d matches. Let P(d) count partitions of d into parts of size at least three. The rightmost entry has offset d=0.

$$T(n,d)=P(d)\quad(n>2d),\qquad T(2d,d)=P(d)+1\quad(d>0).$$

This proves the columnwise limit in A308151 and locates the last exceptional row for every positive offset.

## Separate the ones

Write the partition as a list p of t parts of size at least two, followed by r ones. Reversal moves the ones to the front. If M is the sum of p, then n=M+r and M≥2t.

If r≥t, the matches form exactly the overlap of the two strings of ones. Its length is r−t, so the offset is independent of the number of ones.

$$d=n-(r-t)=M+t.$$

## Add one to each larger part

Delete the ones and add one to each remaining part. The result partitions d into parts of size at least three. Conversely, subtract one from each of the t parts of such a partition of d and append n−d+t ones. The two maps are inverse, and the reconstructed list has n−d matches.

For example, d=6 allows 6 and 3+3. In row n=13 they give a five with eight ones and two twos with nine ones.

## One extra partition at the boundary

When r<t the two strings of ones are disjoint, so only the middle t−r positions can agree. If n≥2d, then

$$\frac n2\le n-d\le t-r\le t\le\frac{n-r}{2}\le\frac n2.$$

Every inequality must be an equality. Thus n=2d, r=0 and M=2t. Every part is two. This partition agrees everywhere with its reverse and has no ones, so the previous construction misses it exactly once.

## Verification

Extract the project and run lake update. Then run lake build. Theorems many_ones and few_ones derive the overlap bounds from individual positions. Theorems raise_image and classify establish the bijection and its only exception. A308151 and boundary check the stable range and the critical row.

## Source and scope

Clark Kimberling · 2019-05-16 · [OEIS A308151](https://oeis.org/A308151) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A308/A308151.seq). Following the displayed rows and program, row n concerns partitions of n and has n+1 entries for match counts 0 through n. The limiting count is [A008483](https://oeis.org/A008483). For the matching statistic see [Blecher and Knopfmacher](https://doi.org/10.1007/s11139-022-00551-x). This note has not been peer reviewed and makes no claim of priority.
