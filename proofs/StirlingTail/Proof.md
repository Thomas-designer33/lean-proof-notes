# Delete the first block, keep the last singleton

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

There are two ways to read this triangle. Removing the first block of a partition gives a row recurrence. Cancelling alternating factorials along Stirling columns gives an explicit expression. A change of summation order then resolves a row-sum question in another entry.

## Number columns from the right

Let $S(n,r)$ be a Stirling number of the second kind. Read A163940 from the right as $B(n,r)=T(n,n-r)$. The column generating functions in the entry give

$$\sum_{j\ge0}B(r+j,r)t^j=\frac{1}{(1-rt)\prod_{i=1}^r(1-it)}.$$

Removing the first denominator factor leaves a Stirling column. Equivalently,

$$B(0,r)=S(0,r),\qquad B(n+1,r)=S(n+1,r)+rB(n,r).$$

Partition $n+1$ elements into $r+1$ blocks, ordered by increasing minimum, with the final block a singleton. The count is $B(n,r)$. The new largest element either forms the final block or joins one of the $r$ other blocks. This gives exactly the same initial data and recurrence.

## Remove the block containing the minimum

Now count $B(n,r+1)$. Remove the block containing $1$. The surviving $k+1$ labels can be chosen in $\binom n{k+1}$ ways. Relabel them in order. The last block remains a singleton. Conversely put all discarded labels and $1$ into the first block.

$$B(n,r+1)=\sum_{k=0}^{n-1}\binom n{k+1}B(k,r).$$

For $R_n(x)=\sum_{r=0}^n B(n,r)x^{n-r}$, attach the corresponding powers and sum. The term at $k=0$ is $nx^{n-1}$, precisely the separate term in Bala's recurrence.

$$R_n(x)=\sum_{k=0}^{n-1}\binom n{k+1}x^{n-k-1}R_k(x)\qquad(n\ge1).$$

## Where the alternating factorials cancel

Write $w_j=(-1)^j j!$ and $D_m(n,r)=\sum_{j<m}w_j S(n,r+j+1)$. Substitute the Stirling recurrence. The identity $w_{j+1}=-(j+1)w_j$ cancels adjacent contributions, leaving

$$D_m(n+1,r)=S(n,r)+rD_m(n,r)-w_m S(n,r+m).$$

For $n<r+m$ the last term vanishes, so $D_m(n+1,r)=B(n,r)$. Setting $r=n-k$ in the recurrence for $B$ gives the explicit expression

$$T(n,k)=S(n,n-k)+(n-k)\sum_{j<k}w_jS(n,n-k+1+j).$$

## A weighted row sum

Substitute $B(n,r)=D_{n+1-r}(n+1,r)$ into $R_n$ and collect on diagonals $k=r+j$. This gives

$$R_n(x)=\sum_{k=0}^n S(n+1,k+1)x^{n-k}\sum_{j=0}^k w_jx^j.$$

At $x=1$ the inner sum is term $k$ of [A058006](https://oeis.org/A058006). The outer Stirling number is from [A048993](https://oeis.org/A048993). This is Velin Yanev's proposed identity for [A040027](https://oeis.org/A040027).

## Verification

Extract the project and run lake update. Then run lake build. StirlingTail.rightColumn checks the original triangle, bala and balaRow give the explicit expression and recurrence, and weightedRow and yanev prove the weighted identity and its specialization. Lean uses the equivalent Pascal recurrence for the block deletion step.

## Source and scope

Peter Bala · 2013-07-23 · [OEIS A163940](https://oeis.org/A163940) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A163/A163940.seq). The singleton interpretation appears in Bala's note on [A040027](https://oeis.org/A040027). The alternating sum is also a special case of H. Ahmed and A. Dil, [Theorem 3.6](https://arxiv.org/pdf/2612.36418#page=9), with their parameter $r=0$. The separate real-rootedness assertion in A163940 remains outside this proof. This note has not been peer reviewed and makes no claim of priority.
