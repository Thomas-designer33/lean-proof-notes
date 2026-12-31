# Why the tails of coprime partition rows stabilize

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Write $T(n,k)$ for the number of unordered partitions of $n$ into $k$ pairwise coprime positive integers. Lars Blomberg noticed a common tail across the rows. Fix the distance $m=n-k$ from the right edge. We give a bound guaranteeing stabilization.

## Removing all the ones

A repeated part is its own greatest common divisor with its other copy, so only 1 can repeat. Delete the ones to get a set $S$. Subtracting one from each part gives total excess $m$. Define the family

$$\mathcal C_m=\left\{S\subseteq\{2,\ldots,m+1\}: \ \sum_{a\in S}(a-1)=m,\quad \gcd(a,b)=1\ \text{for distinct }a,b\in S\right\}.$$

Conversely, whenever $|S|\le k$, padding with $k-|S|$ ones recovers a unique partition. This includes the empty set, which gives the all-ones partition. The whole triangle therefore satisfies

$$T(m+k,k)=\left|\{S\in\mathcal C_m: \ |S|\le k\}\right|.$$

## The effect of allowing just one even part

For a nonempty $S$, write $a_1<\cdots<a_r$. At most one is even. Up to $a_j$, the available odd numbers start at 3. Allowing one even part leaves at most $\lfloor(a_j+1)/2\rfloor$ places. Hence $a_j\ge2j-1$, with an extra unit at $a_1\ge2$.

$$\sum_{j=1}^{r}a_j\ge1+\sum_{j=1}^{r}(2j-1)=r^2+1,\qquad m\ge r(r-1)+1.$$

If $r\ge k+1$, then $m\ge k(k+1)+1$. Taking the contrapositive gives a stable value depending only on the distance from the right edge.

$$m\le k(k+1)\quad\Longrightarrow\quad T(m+k,k)=|\mathcal C_m|.$$

## Verification

Extract the project and run lake update. Then run lake build. ExcessParts.removeOnes is the multiset bijection. Theorems largest and square prove the bounds, and formula and stable establish both counting identities.

## Source and scope

N. J. A. Sloane · 2017-03-05 · [OEIS A282749](https://oeis.org/A282749) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A282/A282749.seq). The [original observation](https://oeis.org/A282749#COMMENTS) was posted on March 8, 2017. The result proves the structural stabilization and a sufficient condition. It makes no claim of termwise verification of the printed sample or of optimality for every offset. This note has not been peer reviewed and makes no claim of priority.
