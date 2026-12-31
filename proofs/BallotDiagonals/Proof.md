# One formula behind five diagonals

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The triangle [A283054](https://oeis.org/A283054) has ones at the left, one more than the preceding entry at the right, and the sum of the entries above and to the left in the interior. Ely Golden suggested matches to five familiar sequences. Differences along the diagonals give a formula for all of them.

## Counting from the right

Set $D(n,d)=T(n+d,n)$. A step along a diagonal increases both indices by one. Define

$$B(j,d)=\binom{2j+d}{j}-\binom{2j+d}{j+d+1}=\frac{d+1}{j+d+1}\binom{2j+d}{j}.$$

Both binomial coefficients come from one row. The second equals $\binom{2j+d}{j-1}$ and vanishes for $j=0$. The ratio of adjacent entries gives the fraction. Applying Pascal's identity to both terms yields

$$B(0,d)=1,\qquad B(j+1,0)=B(j,1),$$

$$B(j+1,d+1)=B(j,d+2)+B(j+1,d).$$

Sum over $j$. At the boundary the first term contributes an extra one. In the interior the initial terms cancel. The partial sums obey all three defining conditions, which determine the triangle row by row. Hence

$$\boxed{T(n+d,n)=\sum_{j=0}^{n}\frac{d+1}{j+d+1}\binom{2j+d}{j}}.$$

## Aligning the five indices

Write $C_j=\binom{2j}{j}/(j+1)$. Since $B(j,0)=C_j$ and $B(j,1)=C_{j+1}$, the two rightmost diagonals are [A014137](https://oeis.org/A014137) at $n$ and [A014138](https://oeis.org/A014138) at $n+1$.

$$D(n,0)=\sum_{j=0}^n C_j,\qquad D(n,1)=\sum_{j=0}^n C_{j+1}.$$

One more interior step cancels the common terms of two partial sums, leaving [A001453](https://oeis.org/A001453) at $n+2$.

$$D(n,2)=D(n+1,1)-D(n+1,0)=C_{n+2}-1.$$

For the next two, direct substitution gives [A114277](https://oeis.org/A114277) at $n$ and [A143955](https://oeis.org/A143955) at $n+3$. In Vladimir Kruchinin's sum for the latter put $k=j+2$.

$$D(n,3)=\sum_{j=0}^n\frac{4}{j+4}\binom{2j+3}{j},\qquad D(n,4)=\sum_{j=0}^n\frac{5}{j+5}\binom{2j+4}{j}.$$

## Verification

Extract the project and run lake update. Then run lake build. BallotDiagonals.scaled and quotient justify the exact division, ballotTriangle and all establish the general formula, and first through fifth verify the five shifts.

## Source and scope

Ely Golden · 2017-02-27 · [OEIS A283054](https://oeis.org/A283054) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A283/A283054.seq). The result treats the five diagonal predictions and general formula in the [original entry](https://oeis.org/A283054#COMMENTS). The last two are matched to their published binomial sums. Their Dyck path interpretations and a separate higher-order recurrence for A143955 are outside the scope here. This note has not been peer reviewed and makes no claim of priority.
