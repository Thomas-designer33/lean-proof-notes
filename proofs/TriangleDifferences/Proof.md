# Every other difference row doubles from order two

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The observation in A391272 concerns the left edge of a difference table. Using shifts extends the rule to every column and exposes two indexing issues in the entry.

## Every position contributes one

Use the triangle [A391318](https://oeis.org/A391318) with indices from zero, zeros outside each row and $T(0,0)=0$. Its rule is

$$T(n,k)=T(n-1,k)+T(n-1,k-1)+T(n-2,k-1)+1.$$

Row $n$ has $n+1$ entries. Summing gives two copies of the previous row and one of its predecessor. Thus the row sums satisfy

$$a_0=0,\quad a_1=2,\quad a_n=2a_{n-1}+a_{n-2}+n+1\quad(n\ge2).$$

The formula field in the snapshot has final term $n$. It misses one unit in every such row.

## Two differences kill a linear term

Set $\Delta a_j=a_{j+1}-a_j$. Substituting into the second difference cancels the middle term.

$$\Delta^2 a_j=2a_j+j+3,\qquad\Delta^3a_j=2\Delta a_j+1.$$

One more difference gives $\Delta^4 a_j=2\Delta^2 a_j$. Applying further differences gives the entire row identity

$$\Delta^{r+2}a_j=2\Delta^r a_j\qquad(r\ge2,\ j\ge0).$$

Write $d_r=\Delta^r a_0$. We have $d_2=3,d_3=5,d_4=6$. Since [A164095](https://oeis.org/A164095) starts with 5 at index 1, the match is $d_r=\mathrm{A164095}(r-2)$ for $r\ge3$. The snapshot's shift $r-1$ already pairs 3 with 5 at $r=2$.

## Two columns of the triangle

Recur down the columns. Starting with $T(n,0)=n$ gives column one, and two neighboring entries of that column give the increments of column two. For $j\ge0$,

$$T(j+1,1)=j^2+j+1,\qquad 3T(j+2,2)=6+j(j+1)(2j+1)+9j.$$

Rewriting the latter in binomial coefficients gives

$$T(j+2,2)=\binom{j+4}{4}+j+1-\binom{j}{4}.$$

These are the two proposed column relations with [A002061](https://oeis.org/A002061), [A051743](https://oeis.org/A051743) and [A000332](https://oeis.org/A000332).

## Verification

Extract the project and run lake update. Then run lake build. TriangleDifferences.sums, doubles, correctOffset and columnIdentity check the sums, doubling rule, offset and binomial formula.

## Source and scope

Leonidas Liponis · 2025-12-04 · [OEIS A391272](https://oeis.org/A391272) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A391/A391272.seq). The boundary is the zero extension in the name field of [A391318](https://oeis.org/A391318). Both indexing corrections refer to the linked snapshot. This note has not been peer reviewed and makes no claim of priority.
