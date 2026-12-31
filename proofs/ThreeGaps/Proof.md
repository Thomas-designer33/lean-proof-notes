# Why can only two numbers in a row be skipped?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Each of two rules writes down a list of forbidden values. If these lists covered three consecutive integers, the middle value would force an earlier selected term to be forbidden.

## Three exact answers

Take two rules $f=(p,q)$ and $g=(u,v)$ with positive integer coefficients. Start at $a_1=1$ and always take the smallest larger integer that is still permitted. Whenever consecutive terms $b<c$ are chosen, forbid $pb+qc$ and $ub+vc$. Each new output exceeds $c$, so the other two avoidance tests hold automatically. The sequence continues indefinitely. Call a missing positive integer a hole.

| First rule | Second rule | Proved maximum gap |
| --- | --- | --- |
| $(1,1)$ | $(1,3)$ | $3$ |
| $(1,3)$ | $(4,4)$ | $3$ |
| $(1,2)$ | $(1,3)$ | $3$ |

The last two rows follow from the same spacing argument. The first uses a midpoint argument that works for every positive split $u+v=4$.

## The spacing of two lists

When a window moves one place to the right, both inputs increase by at least one. Hence successive $f$ outputs are at least $p+q$ apart, and successive $g$ outputs are at least $u+v$ apart. Every hole came from one of these lists, by the least-choice rule.

If both coefficient sums are at least $3$, each list occupies at most one position out of any three consecutive integers. Two lists cannot cover all three. Thus every gap is at most $3$.

## Halving the middle value

Now let $f(b,c)=b+c$ and $g(b,c)=ub+vc$ with $u+v=4$. Suppose there is a first gap larger than $3$. Take its first three holes $x,x+1,x+2$. Earlier adjacent pairs must have produced all three.

The two lists have spacing at least $2$ and $4$, respectively. Thus $f$ must supply the outer holes and $g$ the middle one. The two $f$ values differ by just $2$, so each input increased by exactly one. Three consecutive integers $t,t+1,t+2$ were selected, and

$$x=2t+1,\qquad x+1=2(t+1),\qquad x+2=2t+3.$$

Choose an earlier adjacent pair with $g(b,c)=x+1$. Subtracting the two outputs on this same pair gives

$$g(b,c)-2f(b,c)=(v-2)(c-b).$$

Positivity gives $|v-2|\le1$. Since this is the first excessive gap, $c-b\le3$. Hence

$$|f(b,c)-(t+1)|\le\frac32.$$

The left side is an integer. Thus $f(b,c)$ is one of the three selected integers. It is also forbidden, a contradiction. This argument includes the splits $(2,2)$ and $(3,1)$.

## Attaining the bound

Given the upper bound, one pair of adjacent forbidden values establishes sharpness. Only the first two adjacent input pairs are needed.

| Rules | First three terms | Adjacent forbidden values |
| --- | --- | --- |
| $(1,1)+(1,3)$ | $1,2,4$ | $2+4=6$ and $1+3\cdot2=7$ |
| $(1,3)+(4,4)$ | $1,2,3$ | $2+3\cdot3=11$ and $4(1+2)=12$ |
| $(1,2)+(1,3)$ | $1,2,3$ | $1+3\cdot2=7$ and $2+2\cdot3=8$ |

In the first row $3=1+2$ is already forbidden, so the third term is $4$. In both other rows the first forbidden values exceed $3$. These witnesses establish the lower bounds without generating long prefixes or listing automaton states.

## Verification

The archive contains three Lean files. Run lake update once in the extracted directory. ThreeGaps.lean uses the previous note's avoidance definition and existence theorem. It proves the exact bounds directly.

| Theorem | Role |
| --- | --- |
| Gaps.Pair.holes | The two lists account for all holes |
| Gaps.Pair.two_large | Both coefficient sums at least three |
| Gaps.Pair.near_double | Comparing outputs on one input pair |
| Gaps.Pair.two_four | The midpoint argument for sums two and four |
| Gaps.Pair.three_examples | Exact maxima of all three generated sequences |

## References and scope

Chapter 9 of Hoang Xuan Thanh's [Volume II](https://doi.org/10.5281/zenodo.25557017) reports computational certificates for the first two rows. Question 4 in Chapter 12 asks for hand proofs. Chapter 9 gives the bound $10$ for the third row. This note provides hand proofs for the first two and an exact value for the third, formalized in Lean. The lists can overlap.

AI-generated text and code, without peer review or a claim of priority.
