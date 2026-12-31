# Adding up the skipped distances

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Consider any number of integer coefficients of sum one. If all proper prefix sums are nonpositive and at least one is negative, the greedy gaps are uniformly bounded and eventually periodic. The key is to add the distances skipped in a single step.

## The rule and the result

Take $r+1$ integers $c_0,\ldots,c_r$ of sum one. Start with the first $r$ positive integers. At each step choose the least larger integer avoiding all earlier values of the form. The value in the new window must also avoid this integer and every earlier term. Index the terms from $a_0=1$ and write

$$b_i=-\sum_{j=0}^i c_j\ \ (0\le i<r),\qquad B=\sum_{i=0}^{r-1} b_i.$$

Assume $b_i\ge0$ and $B>0$. The greedy sequence continues indefinitely, with

$$g_n=a_{n+1}-a_n\le G=2B(B+r).$$

Moreover, there exist positive integers $P,S$ such that $g_{n+P}=g_n$ and $a_{n+P}=a_n+S$ for all sufficiently large $n$. This covers every pair $(-p,p+1)$ with $p>0$ and rules of arbitrary length under the stated hypotheses.

## Replacing coefficients by gaps

Summation by parts expresses the value of a window starting at $j$ as

$$f_j=\sum_{i=0}^r c_i a_{j+i}=a_{j+r}+Q_j,\qquad Q_j=\sum_{i=0}^{r-1}b_i g_{j+i}.$$

Every gap is positive, so $Q_j>0$. Even when the last term is a trial integer, the new value strictly exceeds it. Only finitely many earlier values need to be avoided at each step. Thus the sequence always continues.

## How much a large jump requires

Suppose $g_n$ is the first gap larger than $G$, and put $x=a_n$. Let $T$ consist of the starting indices of all completed windows with $f_j>x$. By greediness each of $x+1,\ldots,x+G$ must be the value of an earlier window.

Different distances require different windows. If $f_j=x+d$, then $a_{j+r}\le x$ implies $Q_j\ge d$. Thus

$$\frac{G(G+1)}2\le\sum_{j\in T}Q_j.$$

Several windows might produce the same value. The inequality only needs one window for each distance, so collisions cause no problem.

## How much earlier windows can supply

All earlier gaps are at most $G$, giving $Q_j\le BG$. For $j\in T$ this implies $a_{j+r}>x-BG$. Going back $r$ more steps gives $a_j>x-(B+r)G$.

Fix the offset $i$. As $j$ ranges over $T$, the gaps $g_{j+i}$ occur at distinct positions. Their disjoint intervals have total length at most $(B+r)G$. Consequently

$$\sum_{j\in T}Q_j=\sum_i b_i\sum_{j\in T}g_{j+i}\le B(B+r)G=\frac{G^2}{2}.$$

This falls short of the required total by $G/2$, a contradiction. The gap bound follows.

## Why the gaps eventually repeat

Store the last $r$ gaps together with the positions already excluded within distance $BG$ ahead of the current term. Earlier windows cannot exclude anything farther ahead because $Q_j\le BG$.

This finite information determines the next gap and the updated information. Two states along the infinite sequence must agree. From then on the corresponding gaps agree term by term. Summing one period of gaps gives the translation $S$.

## Verification

Run lake update once in the extracted project. The file first proves the result for weighted gaps, then establishes the equivalence of the original three restrictions and the reduced greedy rule.

| Theorem | Content |
| --- | --- |
| Forward.Signed.value_eq | Summation by parts for signed coefficients |
| Forward.Rule.Run.demand | Lower bound from skipped distances |
| Forward.Rule.Run.supply | Upper bound from earlier windows |
| Forward.Rule.Run.bounded | Uniform gap bound |
| Forward.Rule.Run.periodic | Periodic tail and translation of terms |
| Forward.Signed.sum_one | The result for the original coefficients |

## References and scope

Chapter 6, Question 1 of Hoang Xuan Thanh's [Volume I, version 2.1](https://doi.org/10.5281/zenodo.25410610) asks for bounded gaps. The book proves that bounded gaps imply eventual periodicity and defines a class with a negative first coefficient and nonpositive proper prefix sums. The proof here covers this class and allows leading zero coefficients.

The bound is uniform and may be far from optimal. Sign changes among proper prefix sums lie outside the argument. AI-generated proof and code, without peer review or a claim of priority.
