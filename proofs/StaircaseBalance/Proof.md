# A fixed point adds a staircase row

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Cut an ordinary partition along its diagonal and encode the two remainders by even and odd numbers. Merge the lists and add a staircase. The construction is reversible and keeps track of the bounding box.

## Where the reversed rows start

Write a partition of n in weakly decreasing order with positive parts. A fixed point is a row i of length i, with rows numbered from 1. The lengths never increase while the indices increase strictly, so at most one fixed point can occur. Let T(n,b) count partitions with b fixed points.

Let B(t) count partitions of t into distinct parts with equally many even parts at odd and at even positions. The two identities are

$$T(n,0)=B(2n),\qquad T(n+1,1)=B(2n+1)\quad(n\ge0).$$

Reading the one-fixed-point column first in every row gives T(0,1)=0 and then A300788 starting with B(0)=1. The initial zero is essential to the indexing.

## Encoding the diagram by two lists

Let d count rows longer than their index. They form a top rectangle of d rows each at least d+1 cells wide. Remove this rectangle and record the excess row lengths on its right in C, retaining zeros. If there is a fixed point, it is the next row of length d+1. Remove that row as well.

Each remaining row has length at most d+b. Record the column heights in A, padding with zeros to length d+b. Both lists decrease weakly. Write S for the sum of all their entries.

$$|A|=d+b,\qquad |C|=d,\qquad n=(d+1)(d+b)+S.$$

To invert the construction, restore the right side row by row and the bottom from its columns. Put back the fixed row when b=1. This recovers a unique ordinary partition.

## Parity and the staircase

Double every entry of A and send every entry c of C to 2c+1. Combine the lists and sort in weakly decreasing order to obtain X. It has L=2d+b entries, exactly d of them odd. Add L, L−1, …, 1 term by term to get a strict partition μ.

$$\sum_i\mu_i=2S+d+\frac{L(L+1)}2=2n-b.$$

For even L, the staircase is even at odd positions. Hence the count of even parts at odd positions minus the count at even positions is d minus the number of odd entries of X. For odd L the parity of the staircase switches and the difference is the number of odd entries minus d. Both differences vanish.

In reverse, subtracting the staircase from a strict partition gives a nonnegative weakly decreasing list. Balance forces exactly the integer part of L/2 entries to be odd. Separate the parities and halve with rounding down to recover A and C. The sum formula also shows that b is the parity of the total.

## A round trip

For (5,3,3,1) the first two rows exceed their indices and the third is fixed. Removing a two-by-three rectangle and the third row leaves one cell below.

$$A=(1,0,0),\quad C=(2,0),\quad X=(5,2,1,0,0).$$

$$(5,2,1,0,0)+(5,4,3,2,1)=(10,6,4,2,1).$$

The two weights are 12 and 23. The even parts in the strict partition occupy positions 1, 2, 3 and 4. On subtracting the staircase, retain both zeros. They specify how many columns to allow below the cut.

## Bounding rows and columns together

Fix d and a nonnegative integer k. Bounding the original diagram by d+b+k rows and d+1+k columns says precisely that both A and C have entries at most k. This is equivalent to all entries of X being at most 2k+1. The corresponding strict partition has exactly 2d+b rows and largest part at most 2d+b+2k+1. The converse holds as well, so the bijection restricts to these finite boxes.

## Verification

Extract the project and run lake update. Then run lake build. Theorem fixed_unique gives uniqueness of the fixed position. The equivalence equiv constructs the bijection, A352833 fixes the indexing of the reversed rows, and boxed gives the bounded refinement.

## Source and scope

Gus Wiseman · 2022-04-08 · [OEIS A352833](https://oeis.org/A352833) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A352/A352833.seq). We count only the second conjecture, relating to [A300788](https://oeis.org/A300788). For the crank identities relevant to the first, see [Hopkins and Sellers, Theorem 2.1](https://arxiv.org/pdf/2305.05096). For a related refinement by length and BG-rank in strict partitions, see [Fu and Tang, Theorem 3.5](https://arxiv.org/pdf/1803.06806). Balancing even parts gives BG-rank 0 at even length and 1 at odd length. This note has not been peer reviewed and makes no claim of priority.
