# One gap determines eighteen positions

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Whenever consecutive terms differ by $3$ and the right endpoint $b$ is even, membership is determined from $b-9$ through $b+8$. The pattern occurs infinitely often. Our construction begins at $b=226$.

## The pattern

Start at $1$ and repeatedly select the least larger integer still permitted. Each consecutive pair $x<y$ forbids $x+3y$ and $4(x+y)$. Write $A$ for the selected set, using $1$ for membership and $0$ for a hole. Our [elementary gap proof](https://power-series-lean-notes.sparseridge256.chatgpt.site/ThreeGaps-en.html) gives an upper bound of $3$ for every gap.

**Theorem.** If $b-3,b$ are consecutive terms and $b$ is even, then $b\equiv2\pmod4$. The only holes in $[b-9,b+8]$ are

$$b-2,\qquad b-1,\qquad b+5.$$

Thus the word from left to right is

$$1111111\;00\;11111\;0\;111.$$

The 15 positions observed in the book run from $b-8$ to $b+6$. We also construct an infinite subsequence of these endpoints.

## Reading blocks of four

Let $S(t)$ mean that $t$ is the sum of consecutive terms. Let $D(t)$ mean that $t-1,t$ are both holes, and let $G(t,d)$ mean that a gap of length $d$ ends at $t$.

Since $x+3y=4y-(y-x)$ and $1\le y-x\le3$, a multiple $4t$ is missing exactly when $S(t)$ holds. For $1\le d\le3$, the positive integer $4t-d$ is missing exactly when $G(t,d)$ holds. At most one of the three nonmultiples associated with any endpoint $t$ can be missing.

Thus a pair of adjacent holes includes exactly one multiple of four. There are two possible structures for $D(t)$.

| Position | Necessary conditions |
| --- | --- |
| $t=4p$ | $S(p)$ and $G(p,1)$ |
| $t=4p+1$ | $S(p)$ and $G(p+1,3)$ |

## Descending one level

Take $t=b-1$. Since $b$ is even, only the second row applies, yielding $b=4m+2$ with $S(m)$ and $D(m)$. Conversely, these two properties force holes at $4m,4m+1$. The gap bound then makes $4m+2$ the endpoint of a gap of three.

If $D(m)$ holds, both $m+1,m+2$ are selected. The first follows from the gap bound. For the second apply the table. In the first row a hole at $4p+2$ would give $G(p+1,2)$, losing $p$ despite $G(p,1)$. In the second row a hole at $4p+3$ would require $G(p+1,1)$ despite $G(p+1,3)$.

## The last multiple of four

We need to rule out $S(m+2)$. Here is the key lemma.

**Lemma.** If $D(p)$ and $S(p)$ hold, the adjacent terms adding up to $p$ differ by at most $2$.

Otherwise they differ by $3$, so $p$ is odd. The table gives $p=4r+1$ and $S(r)$. The two terms must be $2r-1,2r+2$, so $D(2r+1)$ holds. Apply the second row again to obtain $2r+1=4q+1$ and $G(q+1,3)$. But $r=2q$ is an adjacent sum. An even sum requires gap $2$, giving $G(q+1,2)$, a contradiction.

Now if $S(m+2)$ holds, the two inputs for $S(m)$ must both increase by exactly one. Hence $m$ is odd. By the second row, $m=4p+1$ with both $S(p)$ and $D(p)$. The two input pairs imply that $2p,2p+1,2p+2$ are all present.

Take adjacent terms $x+y=p$. By the lemma $y-x\le2$, so the forbidden value

$$x+3y=2p+(y-x)$$

belongs to these three selected terms, a contradiction.

## Reading off the full window

Write the interval as $[4m-7,4m+10]$. Multiples of four can arise from adjacent sums at $m-1,m,m+1,m+2$. Different adjacent sums are at least two apart, so $S(m)$ rules out its neighbours. The previous argument rules out $S(m+2)$. Only $4m$ is missing among the multiples.

The other forbidden values come from gaps ending between $m-1$ and $m+3$. Neither $m-1$ nor $m$ is selected. The gaps ending at $m+1,m+2$ have lengths $3$ and $1$, producing $4m+1,4m+7$. If $m+3$ is selected it follows $m+2$ immediately and forbids $4m+11$ outside the interval. This determines all 18 positions.

## Infinitely many occurrences

Take $u\ge2$ with $G(u,1),G(2u,1)$ and with $S(u)$ false. The choice $u=2$ works because the first forbidden value is at least $7$ and every adjacent sum is at least $3$. Put

$$r=4u-1,\quad m=8r,\quad b=4m+2.$$

The two consecutive pairs make $r$ both a hole and an adjacent sum. Its left neighbour is present because $G(u,1)$ excludes $G(u,2)$. Its right neighbour is present because $S(u)$ fails. Thus $G(r+1,2)$ and $S(2r)$ hold. Also $G(2u,1)$ makes $2r-1,2r$ present and $2r+1$ missing. This forces the holes $m-1,m$.

Now $S(r)$ forbids $4r$. Both neighbours of $4r$ are present since $r$ is missing and $G(r+1,2)$ holds. Hence $S(8r)$, that is, $S(m)$. The descent criterion now gives the required window at $b$.

For the next round take $u'=m+2$. We proved that $m+1,m+2$ are consecutive and $S(m+2)$ fails. Consider $2m+3,2m+4$. A hole at the first would require $4r,4r+1$ to be consecutive, but $4r$ is missing. A hole at the second would require $S(4r+1)$. This odd sum is impossible because $2r$ is present and $2r+1$ missing. Thus $G(2u',1)$ holds too, and the construction repeats.

Substituting gives the explicit infinite subsequence

$$b_0=226,\qquad b_{j+1}=32b_j+162.$$

## Verification

The archive contains the main file and its three dependencies. First run lake update in the extracted directory. The theorem quantifies directly over any position in the interval. There is no search through possible bit patterns.

| Theorem | Role |
| --- | --- |
| Gaps.Window.characterization | Exact criterion for an even endpoint |
| Gaps.Window.short_preimage | Lemma on the distance between summands |
| Gaps.Window.not_two_more | Ruling out the last multiple of four |
| Gaps.Window.generated | The 18 positions for the generated sequence |
| Gaps.Window.witness_occurs | Every endpoint from the recurrence works |
| Gaps.Window.generated_infinite | The endpoints are unbounded |

## References and scope

Chapter 9 of Hoang Xuan Thanh's [Volume II](https://doi.org/10.5281/zenodo.25557017) reports the 15-bit observation in a finite interval. Question 5 in Chapter 12 asks why that window is forced. This note proves a wider 18-bit statement and constructs infinitely many occurrences. Neither maximality of the width nor completeness of the subsequence is claimed.

AI-generated text and code, without peer review or a claim of priority.
