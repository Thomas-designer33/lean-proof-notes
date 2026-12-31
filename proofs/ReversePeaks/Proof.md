# First peaks of reversal coincidences

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Start with $A(0)=0$. Compare the current prefix with its reversal and append the number of matching positions. Set $H(n)=A(2n-1)-n$. Danny Rorabaugh observed that $H$ first reaches $k-1$ at $2^k-k$. We can also find the entire descent from this peak.

## Remove automatic even matches

The middle of an odd-length prefix matches itself, so the odd-indexed values are positive. An even-length prefix pairs opposite parities, giving zero at every even index by induction. Put $b_i=A(2i+1)$ and $h_i=H(i+1)$. An odd-length prefix of length $2n+1$ has $n+1$ automatic even matches, so

$$b_n=n+1+h_n,\qquad h_n=\#\{(x,y)\in\mathbb N^2\mid x+y+1=n,\ b_x=b_y\}.$$

## Why the next height must wait

Suppose $h$ first reaches $r$ at $t$, is smaller before then, and satisfies $h_{t+d}=r-d$ for $0\le d\le r$. Thus $b$ is constant at $t+r+1$ from $t$ through $t+r$. The base case is $t=r=0$.

If $n<2t+r+1$, no matching pair can have $y\ge x+r$. This would give $x<t$, yet $b_x=b_y$ implies $h_x=y-x+h_y\ge r$. By symmetry $|x-y|<r$. With $x+y=n-1$ there are at most $r$ possible indices $x$.

## The descent from a peak

Take $n=2t+r+1+d$ with $0\le d\le r+1$. The matching indices $x$ form precisely the interval

$$t+d\le x\le t+r.$$

Inside this interval both endpoints lie on the plateau. If $x<t+d$, then $y>t+r$. For $x<t$ the earlier height bound rules out a match, and otherwise $b_x=t+r+1<b_y$. Symmetry excludes indices to the right. Thus the new counts are $r+1-d$.

The first indices obey $t_0=0$ and $t_{r+1}=2t_r+r+1$, hence $t_r=2^{r+1}-r-2$. Returning to one-based indexing gives

$$H(2^k-k+d)=k-1-d\qquad(k\ge1,\ 0\le d<k).$$

## Verification

Extract the project and run lake update. Then run lake build. ReversePeaks.original checks the recurrence, reduceOdd separates parities, exactInterval identifies the matching set, and first and descending prove the first-visit and descent formulas.

## Source and scope

Ivan Neretin · 2016-05-05 · [OEIS A272728](https://oeis.org/A272728) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A272/A272728.seq). See [A272727](https://oeis.org/A272727) for the recurrence and [A272728](https://oeis.org/A272728#COMMENTS) for the first-visit observation. The related [run-length question](https://lefttosolve.com/p/oeis-a037988) has a public solution. This proof uses the reversal definition directly. This note has not been peer reviewed and makes no claim of priority.
