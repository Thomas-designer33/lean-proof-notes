# Remove one cell from the top board

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

One cell less leaves either a smaller stack or a list of positive integers whose odd and even positions each increase weakly. Both outcomes can be reversed uniquely.

## Anchor the top board

Stack boards of integer lengths without overhang. Write $A(n)$ for the number of stacks of total length $n$. Write $B(m)$ for the number of lists of positive integers of sum $m$ with $w_i\le w_{i+2}$. Reversal gives the weakly decreasing version in the entry. Chaz Reid conjectured

$$A(n)-A(n-1)=B(n-1)\qquad(n\ge2).$$

Draw a vertical line through the rightmost cell of the top board. From top to bottom, record the numbers $x_i,y_i$ of extra cells to the left and right. Then $y_1=0$, both columns are weakly increasing and nonnegative, and each length is $x_i+1+y_i$. These data reconstruct the stack uniquely.

## Three outcomes

If the top board is one cell wide and the next board is still right-aligned, remove the top board. Conversely, place one cell at the right end of the top board of any stack of total length $n-1$. This recovers precisely this class.

If the top board is a single cell but $y_2>0$, remove it and interleave the remaining boards to make an even-length list.

$$x_2+1,\ y_2,\ x_3+1,\ y_3,\ldots$$

If the top board is wider, so $x_1>0$, remove a cell from that board and write down an odd-length list.

$$x_1,\ y_2+1,\ x_2,\ y_3+1,\ x_3,\ldots$$

Both lists have positive entries, weak increase at distance two and sum $n-1$.

## Reconstruction

For an even-length list, group the entries in pairs and subtract one from the first of each pair to obtain $(x_i,y_i)$. Restore the top board $(0,0)$. For odd length, take the first entry as $x_1$. In each remaining pair subtract one from the first entry and swap to get $(x_i,y_i)$. Monotonicity two steps apart ensures containment.

For example, $2,1,3,2,4$ yields $(2,0),(3,0),(4,1)$, with board lengths $3,4,6$. The three outcomes are disjoint and reversible, so $A(n)=A(n-1)+B(n-1)$.

## Verification

Extract the project and run lake update. Then run lake build. Stacks.bijection is an executable equivalence. Stacks.forward and Stacks.backward verify the two directions, and Stacks.reid proves the difference identity. The reader above is illustrative and its limits do not restrict the theorem.

## Source and scope

Before this note, cdev9 [reported a generating function proof and a reversible pairing](https://github.com/lefttosolve2/open-math-agents/issues/174492). We give an independent executable Lean bijection.

Chaz Reid · 2026-11-26 · [OEIS A001523](https://oeis.org/A001523) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A001/A001523.seq). We use the board-stack definition of A001523 and the weakly increasing alternative in [A342528](https://oeis.org/A342528). Equal board lengths are permitted. See [A114921](https://oeis.org/A114921) for the even-length case. This note has not been peer reviewed and makes no claim of priority.
