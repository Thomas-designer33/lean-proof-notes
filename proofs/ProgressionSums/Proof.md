# Three positions, one residue, bounded error

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Forbid the sums $a_k+a_{k+3}+a_{k+6}$. Every offset is zero modulo three. Yet the sum minus $4k$ lies between 1 and 8 at every positive index. An entire family of equally spaced positions explains this example.

## The conjecture and the counterexample

Fix integers $S\ge3$ and $d\ge1$. Start with $1,2,\ldots,(S-1)d$. At each step select the smallest integer larger than the last term that has not been excluded by an earlier sum. Then exclude the sum ending at this new term. Spacing refers to **indices**.

$$f(k)=\sum_{j=0}^{S-1}a_{k+jd},\qquad \Lambda(k)=f(k)-(S+1)k,\qquad P=\frac{S(S-1)d}{2}.$$

Part (b) of Question 6 in Chapter 2 of Volume I predicts unbounded $\Lambda$ for positions missing a residue modulo $S$. For all $S,d$ as above the sequence is infinite and we have

$$\max\left(0,\frac{(S-1)(d-2)}{2}\right)\le\Lambda(k)\le P-1.$$

The upper bound is attained at $k=1$. Taking $d=S$ makes every offset zero modulo $S$. The smallest member of this family, $S=d=3$, has vector $(1,0,0,1,0,0,1)$ and satisfies $1\le\Lambda(k)\le8$. This refutes the universal statement in part (b).

## Indexing what is skipped

Each new sum exceeds the new term. Only finitely many earlier sums need to be avoided at each step, so the sequence continues forever. The selected terms $a_n$ and the excluded sums $f(i)$ partition the positive integers into two strictly increasing lists. Successive sums differ by at least $S$, so successive selected terms differ by at most two.

The count $\eta(n)=a_n-n$ increases by zero or one per step. Write $B_i=f(i)-i$ for the number of selected terms below $f(i)$. Then

$$i\le\eta(n)\iff B_i<n,\qquad \eta(B_i)=i-1.$$

Expanding $f(i)$ gives $B_i=P+(S-1)i+\sum_{j=0}^{S-1}\eta(i+jd)$.

## Joining the columns

Write $W=Sd$. Consider a moving sum and its linear correction.

$$H(n)=\sum_{u=0}^{W-1}\eta(n+u),\qquad F(n)=H(n)-d(n-1).$$

The difference $v(n)=\eta(n+W)-\eta(n)-d$ changes by at most one per step. The equal spacing makes all internal terms cancel in

$$B_{i+d}-B_i=W+v(i).$$

Suppose $v(n)=0$ and set $i=\eta(n)$. Exactly $d$ new columns open. Counting the same staircase by columns gives

$$H(n)=Wi+\sum_{t=1}^{d}(n+W-1-B_{i+t}).$$

After substituting for $B_{i+t}$, the double sum uses indices $i+t+jd$. Each fixed $j$ contributes an interval of length $d$. Joined end to end, these intervals give exactly $H(i+1)$. Rearranging yields the reflection identity

$$F(n)+F(i+1)=K,\qquad K=d(W-P)-\frac{(S-1)d(d+1)}2.$$

## Why the window stays inside

The difference formula for $B$ and the inverse relation give $v(B_i)\le0$ if $v(i)>0$, and $v(B_i)\ge0$ if $v(i)<0$. Since $B_i\ge i$, every nonzero slope eventually reaches zero.

We have $P\ge W$, so the first window of $\eta$ vanishes, $F(1)=0$ and $K\le0$. Suppose $F$ first escapes $[K,0]$ through the top. Follow the positive slope of that step up to the first zero slope at $m$. The values remain positive from the first escape through $m$. But reflection forces $F(\eta(m)+1)<K$. That index is at most $m$ and must therefore precede the first escape, a contradiction. The lower boundary works the same way.

## Returning to single terms

In each block of length $d$ the left endpoint of $\eta$ is at most the average. Thus

$$d\sum_{j=0}^{S-1}\eta(k+jd)\le H(k)\le d(k-1).$$

This gives $\Lambda(k)\le P-1$, with equality at $k=1$. Substituting in $n\le B_{\eta(n)+1}$ gives $n+1\le S\eta(n)+S+P$. Sum this inequality over $n=k+jd$ and simplify to get $2\Lambda(k)\ge(S-1)(d-2)$.

Also $\eta(n)\ge\lfloor(n-P)/S\rfloor$. Use $jd\ge j$ and the identity $\sum_{j=0}^{S-1}\lfloor(t+j)/S\rfloor=t$ to obtain $\Lambda(k)\ge0$. The inverse relation now yields

$$n+\left\lfloor\frac{\max(n-P,0)}S\right\rfloor\le a_n\le n+\left\lfloor\frac{n-1}S\right\rfloor.$$

## Verification

The archive contains three Lean files. Run lake update once in the extracted project directory. The code uses $s=S-1$ for the number of summands before the last and reserves index zero as a sentinel. The counterexample theorem spells out the sum of three selected terms and includes existence of an infinite run and failure of the residue condition.

| Theorem | Statement |
| --- | --- |
| Gaps.AP.old_eq | The coefficient rule gives the stated sum |
| Gaps.AP.infinite | The greedy sequence continues forever |
| Gaps.AP.Run.inverse | The inverse counting relation |
| Gaps.AP.Run.reflection | Reflection at zero slope |
| Gaps.AP.Run.maximum | The two-sided maximum principle |
| Gaps.AP.all_progressions | Bounds for all equally spaced positions |
| Gaps.AP.counterexample | The counterexample at offsets 0, 3, 6 |

## References and scope

The problem is Chapter 2, Question 6(b) of Hoang Xuan Thanh's [Volume I, version 2.1](https://doi.org/10.5281/zenodo.25410610). The book proves the complete residue case. For Question 7 this example shows that completeness is unnecessary for the upper bound on $a_n$. A general criterion for uneven spacing remains open in this note.

AI-generated proof and code, without peer review or a claim of priority.
