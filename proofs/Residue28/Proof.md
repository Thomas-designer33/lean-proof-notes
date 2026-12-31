# Why is 32n + 28 always selected?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Three arithmetic progressions and a doubling law explain the nine listed residue classes modulo 128. Each progression starts at its first positive member and survives any number of doublings.

## Three progressions

Start at $1$. Each consecutive pair $b<c$ forbids $b+c$ and $b+3c$. Always take the least larger integer still permitted, and write $A$ for the resulting set. The [previous note](https://power-series-lean-notes.sparseridge256.chatgpt.site/ThreeGaps-en.html) proves that the maximum gap is $3$.

**Theorem.** For all integers $q,k\ge0$, the following three numbers belong to $A$.

$$2^k(32q+28),\quad 2^k(128q+12),\quad 2^k(128q+20).$$

The first family gives residue $28$ modulo $32$ and residues $28,56,60$ modulo $64$. Together the three families give $12,20,28,56,60,92,112,120,124$ modulo $128$. The claim here is inclusion of those entire classes.

## Four local identities

Write $A(x)$ for membership and $H(x)$ for a hole, with $A(0)$ false. Let $I(x)$ mean that $x$ is an isolated hole, so $A(x-1),H(x),A(x+1)$ all hold. Write $E(x)$ if $x,x+1$ have equal membership.

For $n\ge1$ we have four equivalences. The last one also holds at $n=0$.

$$H(4n)\iff I(2n)$$

$$H(4n+1)\iff E(2n)\lor\big(H(n-1)\land H(n)\big)$$

$$H(4n+2)\iff I(2n+1)\lor I(n)$$

$$H(4n+3)\iff E(2n+1)\lor\big(A(n)\land A(n+1)\big)$$

Indeed $1\le c-b\le3$. An even sum $b+c$ requires gap $2$. An odd sum $2x+1$ occurs if both $x,x+1$ are selected or if both are holes. In the latter case $x-1,x+2$ must be consecutive terms. For the weighted output $4c-(c-b)$ the residue modulo $4$ determines the gap.

**The two sources are disjoint.** If $I(n)$ holds, then $n-1,n+1$ forbid $2n$, making $I(2n+1)$ impossible. This applies to every $4n+2$, including the case $16q+14$ singled out in the book.

## Every missing multiple of four is isolated

If $H(4n)$, then $I(2n)$, so both $2n-1$ and $2n+1$ are selected. Neither neighbour of $4n$ can be an ordinary sum because the two relevant pairs have unequal membership. A weighted output at either neighbour would require $n-1,n$ to be both selected or both holes. Either would forbid $2n-1$, a contradiction.

Thus $H(4n)$ is equivalent to $I(4n)$, which by the first identity is equivalent to $H(8n)$. Hence

$$A(4n)\iff A(8n).$$

## From 14 to 28

Suppose $I(4c+2)$. Its two neighbours are present, so membership at $2c,2c+1,2c+2$ must alternate. Otherwise an ordinary sum would forbid a neighbour. Thus $2c,2c+2$ have the same membership. Also $c,c+1$ cannot both be selected, and $c-1,c$ cannot both be holes, since a weighted output would forbid a neighbour.

Take $c=2m+1$ odd. If $I(c)$, then $2c$ and hence $2c+2$ are missing. The latter is a multiple of four, forcing $I(c+1)$ by the first identity, a contradiction. Thus the third identity yields $I(2c+1)$.

If $c$ were selected, the hole $2c+1=4m+3$ could not be a weighted output from $m,m+1$, since that would forbid $c$ as well. The last identity would force $c+1$ to be selected, a contradiction. Therefore $c$ is missing and $c-1$ selected. Since $2c$ is selected, $c$ cannot be isolated. Thus $c+1$ is missing.

We have proved that for odd $c$, an isolated hole at $4c+2$ forces two holes at $c,c+1$. With $c=4q+3$ this would make $4q+4$ a non-isolated hole. So $16q+14$ cannot be isolated. The first identity gives $A(32q+28)$.

## Residue 12

If $16q+2$ is missing, $16q+1$ is present. Indeed the third identity gives $I(8q+1)$ or $I(4q)$. In the first case $8q,8q+1$ have unequal membership. In the second case $8q$ is missing and $8q+1$ present. The only other way to lose $16q+1$ requires two holes at $4q-1,4q$, also impossible. At $q=0$ use $A(2)$ directly.

If $128q+12$ were missing, the first identity would give $I(64q+6)$. The odd case above with $c=16q+1$ would give two holes at $16q+1,16q+2$, which we just ruled out.

## Residue 20

Two local facts suffice. First, holes at both $16q+2,16q+3$ force $I(8q+1)$. The alternative $I(4q)$ would make $8q$ missing and $8q+1$ present. Also $H(4q)$ gives $I(2q)$, so $8q+2$ is missing. The last identity would then exclude a hole at $16q+3$. Again $A(2)$ excludes $q=0$.

Second, $I(8q+1)$ and $I(16q+2)$ cannot coexist. Otherwise $q\ge1$ and $16q+3$ is selected, so $4q,4q+1$ cannot both be present. They cannot both be holes either. The second identity at $8q+1$ forces holes at $2q-1,2q$. Thus $4q$ is present, $4q+1$ is missing and $2q+1$ is present. Now $4q+2$ must be present too. Otherwise the third identity forces $I(q)$, while the second identity at $4q+1$ forces holes at $q-1,q$. We have obtained $I(4q+1)$, forbidding $8q+2$ and contradicting the assumption.

Suppose $128q+20$ is missing and put $c=16q+2$. This gives $I(4c+2)$, with two possible causes.

**If $I(c)$ holds**, then $2c,2c+2$ are both missing. Apply the third identity to $2c+2=4(8q+1)+2$. Since $c+1$ is present, only $I(8q+1)$ remains, contradicting the second fact.

**If $I(2c+1)$ holds**, use $2c+1=4(8q+1)+1$. A weighted output would require holes at both $8q,8q+1$, impossible. So $c,c+1$ have equal membership. They cannot both be present, hence both are holes. The first fact now gives $I(8q+1)$, forbidding $2c+2$ and contradicting $I(2c+1)$.

## Verification

The bundle includes the main file and the three sources it depends on. Run lake update once in the extracted directory. Lean uses natural indices with explicit control of the lower endpoints.

| Theorem | Role |
| --- | --- |
| Gaps.Residue.exclusive | Disjoint sources of even holes |
| Gaps.Residue.isolated_four | Isolation of missing multiples of four |
| Gaps.Residue.doubling | Invariance under doubling |
| Gaps.Residue.classes128 | Nine arithmetic progressions |
| Gaps.Residue.generated | Three infinite families for the generated sequence |

## References and scope

Chapter 9 of Hoang Xuan Thanh's [Volume II](https://doi.org/10.5281/zenodo.25557017) gives some local identities and finite observations. Question 5 of Chapter 12 asks for an explanation of the residue classes. This note uses the previous gap proof to derive all four identities, disjointness, and inclusion of the listed classes modulo $32,64,128$.

This proof does not establish completeness of the lists or the count modulo $256$. AI-generated text and code, without peer review or a claim of priority.
