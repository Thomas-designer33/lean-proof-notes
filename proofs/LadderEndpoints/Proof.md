# An indexing correction for paths on a two-row grid

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Both directions contribute Fibonacci numbers, except at a boundary where one direction is unavailable. A213478 puts the exception in column zero while the table starts at one. Using the displayed indices, its formula overcounts the first column by exactly one for every width.

## Which way can the path go

Consider a grid of two rows and n columns with n ≥ 2. A directed path joins neighboring vertices, never repeats one and has no adjacency between nonconsecutive vertices. It is complete when the terminal end cannot be extended. Fix the starting row, number columns from 1 to n and write S(n,k) for the number of complete paths from that vertex in column k.

Use the column code for two-row paths. Read from the terminal end, recording 0 for one vertex and 1 for two. Ones cannot be adjacent, and exactly one of the first two bits is 1. Horizontal travel cannot reverse, so the path ends on a side boundary. With a prescribed starting row each 1 switches rows, determining the terminal row uniquely.

## Delete the first bit

Suppose the path uses m columns. For m=1 there is no complete path. For m ≥ 2 delete the first bit. The remaining m−1 bits only have to avoid consecutive ones. Prepending the complement of the first remaining bit recovers the original code.

Binary words of length j with no adjacent ones split according to an initial 0 or 10. Their counts satisfy the Fibonacci recurrence with initial values 1 and 2. Thus each direction contributes

$$F_0=0,\quad F_1=1,\qquad B(1)=0,\qquad B(m)=F_{m+1}\quad(m\ge 2).$$

## The corrected formula across the grid

A path running left from column k uses k columns. A path running right uses n−k+1. These families are disjoint, giving a formula for every start.

$$S(n,k)=B(k)+B(n-k+1).$$

The table displays the left half including the center for odd widths. The answer at k=1 is Fₙ₊₁. Other displayed columns receive both Fibonacci contributions. Applying the entry's positive-index branch at k=1 adds an extra F₂=1. Simply switching to zero-based indices would also fail because the printed branch at zero gives Fₙ₊₂.

$$S(5,1)=F_6=8,\qquad S(5,2)=F_3+F_5=7,\qquad S(5,3)=2F_4=6.$$

## Counting by terminal vertex

If the path must end at a specified corner, each width from 2 through n is possible and each code gives one path. Thus each corner receives Fₙ₊₃−3 paths and all other vertices receive zero. This proves the proposed formula in A214119.

$$\sum_{m=2}^{n} F_{m+1}=F_{n+3}-3.$$

Add the four corner counts and divide by two to obtain the two-row column of A213106. Increasing the width from n−1 to n contributes precisely one more class of codes of width n, so

$$H_n=2F_{n+3}-6,\qquad H_n-H_{n-1}=2F_{n+1}\quad(n\ge3).$$

## Verification

Extract the project and run lake update. Then run lake build. The included LadderPaths module gives the column code. Theorems fixed_count and walks_mem verify the deletion bijection and path model. Theorems starts_split and A213478 count starts. Theorems first_correction and zero_correction test indexing. Theorems A214119 and A213106_two count ends and totals.

## Source and scope

Christopher Hunt Gribble · 2012-06-12 · [OEIS A213478](https://oeis.org/A213478) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A213/A213478.seq). We follow [Gribble's directed path convention](https://oeis.org/wiki/Complete_non-self-adjacent_paths) and also address [A214119](https://oeis.org/A214119) and [A213106](https://oeis.org/A213106). The correction concerns the formula in the snapshot. The tabulated data agree with the correction. Only the two-row column of A213106 is treated. The three-row recurrence remains outside this note. The results are counted as one problem. This note has not been peer reviewed and makes no claim of priority.
