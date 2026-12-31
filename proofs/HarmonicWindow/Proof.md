# Each positive integer appears once or twice

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Sum consecutive reciprocals until the total first exceeds $1-\gamma$, where $\gamma$ is Euler's constant. As the starting point moves, every positive length occurs once or twice. Two occurrences are always adjacent.

## Two questions in one interval

Write $H_n=\sum_{i=1}^n1/i$ and $W(n,j)=H_{n+j}-H_n$. For positive $n$, a length $k\ge1$ is the first to exceed a threshold $c$ precisely when

$$W(n,k-1)\le c<W(n,k).$$

The comment in the entry also asks about a strict left inequality. We prove both versions throughout the following interval, without assuming that $\gamma$ is irrational.

$$\log(3/2)\le c<1/2.$$

Why does the original threshold belong here? We have $\gamma>1/2$. Also $2t/(2+t)\le\log(1+t)$ for $t\ge0$. Taking $t=1/(n+1/2)$ shows that $H_n-\log(n+1/2)$ is nonincreasing. Its limit is $\gamma$, so $\gamma\le H_1-\log(3/2)$.

## One step guarantees a hit

Fix $k=j+1$. Choose the least positive $n$ with $W(n,j)<c$. It exists since a sum of fixed length tends to zero. We have $n>j$, for otherwise $W(n,j)\ge j/(n+j)\ge1/2$.

If $n=1$ then $j=0$ and $W(1,1)=1/2>c$. Otherwise put $m=n-1\ge j$. Shifting one place and increasing the length by one gives a net gain

$$W(m+1,j+1)-W(m,j)=\frac1{m+j+1}+\frac1{m+j+2}-\frac1{m+1}>0.$$

Each of the first two fractions is at least half the last one, with the first strictly larger. Minimality gives $W(m,j)\ge c$, so $W(n,j)<c<W(n,j+1)$.

## Two steps rule out a third hit

Suppose both $n$ and $r\ge n+2$ satisfy the version allowing equality on the left. Since $W(2k,k)=H_{3k}-H_{2k}<\log(3/2)$ and $W$ is nonincreasing in its first argument, $r<2k$, so $n+1\le2j$.

Write $A=1/(n+1)$ and $B=1/(n+2)$. Shifting two places and increasing the length by one removes a total of $A+B$. The three new terms satisfy

$$\frac3{n+j+1}\le2A,\quad\frac3{n+j+2}\le A+B,\quad\frac3{n+j+3}\le2B.$$

For the middle bound, clearing denominators leaves $(2n+3)j\ge n^2+2n$, which follows from $2j\ge n+1$. Add and divide by three to obtain $W(n+2,j+1)\le W(n,j)$. Thus

$$c<W(r,k)\le W(n+2,k)\le W(n,j)\le c.$$

This contradiction leaves at most two positions, necessarily adjacent.

## Sharp thresholds for first crossings

Conversely, suppose every positive length occurs once or twice. The occurrence of length one gives $0\le c<1/2$. Positions of a fixed length are consecutive since both the shorter and longer sums are nonincreasing in the start.

We have $W(2j+1,j)\le c$ for all $j\ge0$. This is immediate for $j=0$. If the next step failed, then at $2j+1,2j+2,2j+3$ the sums of length $j$ would all be at most $c$ and those of length $j+1$ would all exceed $c$. That would give three occurrences of one length.

Finally, integral comparison gives, for $j\ge1$,

$$c\ge W(2j+1,j)>\log\frac{3j+2}{2j+2}.$$

Letting $j$ tend to infinity gives $c\ge\log(3/2)$. Thus the opening half-open interval is the exact range for the first-crossing version.

## Verification

Extract the project and run lake update. Then run lake build. HarmonicWindow.threshold locates Euler's constant. Theorems one_shift and two_shifts prove the comparisons, strict_solutions and row_one cover the two formulations, and sharp classifies first-crossing thresholds.

## Source and scope

Clark Kimberling · 2013-07-17 · [OEIS A227586](https://oeis.org/A227586) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A227/A227586.seq). See [the strict inequalities in A227586](https://oeis.org/A227586#COMMENTS) and [row one of A227581](https://oeis.org/A227581). We treat only that row. The two conventions satisfy the same multiplicity bound without any assumption that their solution sets coincide. This note has not been peer reviewed and makes no claim of priority.
