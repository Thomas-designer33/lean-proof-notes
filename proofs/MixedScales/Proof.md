# Two scales, one digit reader

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A nonperiodic greedy sequence governed by forms of sums $20$ and $30$ can still be recognized in base $30$. This disproves the automaticity dichotomy. Each of the four forms is indispensable.

## Conjecture and example

Start at $a_0=1$ and choose the least integer above the last term that avoids all forbidden values from completed windows. Write $A$ for the selected set. The conjecture predicts that when the reciprocal sums total less than one and $A$ is not ultimately periodic, automaticity requires the coefficient sums to be powers of a common integer.

Use four forms, with lags measured in indices of the selected list.

| Rule | Forbidden value | Coefficient sum |
| --- | --- | --- |
| $M_d$, $d=1,2,3$ | $10(a_i+a_{i+d})$ | $20$ |
| $F$ | $25a_i+5a_{i+1}$ | $30$ |

The reciprocal total is $3/20+1/30=11/60$. The prime $3$ divides $30$ and fails to divide $20$, so these sums cannot be positive powers of a common integer.

## Three lags cover one progression

Every forbidden value is divisible by $5$. Holes are therefore at least five apart and gaps in the selected list are at most two. Together the three $M_d$ produce exactly $30,40,50,\ldots$.

It suffices to write each $m\ge3$ as a sum of selected integers at most three indices apart. For $m=2u$ try $u-1,u+1$. If one is a hole, use $u-2,u+2$. Both new endpoints are selected and at least one intervening integer is a hole, so the index distance is still at most three.

For $m=2u+1$ try $u,u+1$. If a hole intervenes at either endpoint, use $u-1,u+2$. Moving outward is safe in both constructions because no positive hole is smaller than $5$. Conversely two distinct positive integers sum to at least $3$.

## The last rule examines adjacent bits

Write $\chi(n)$ for the membership bit with $\chi(0)=0$, and put $P(n)=\chi(n)\chi(n+1)$. If $a_{i+1}=a_i+2$, the value $30a_i+10$ produced by $F$ is already a hole. If the gap is $1$, this rule creates a new hole at $30a_i+5$. For every $x>0$ we thus have

$$x\notin A\iff (x\ge30\ \land\ 10\mid x)\ \lor\ (\exists n\in\mathbb N,\ x=30n+5\ \land\ P(n)=1).$$

Read base-$30$ digits from the most significant end. Retain three bits for the prefix $n$, recording $n>0$, $\chi(n)$ and $\chi(n+1)$. Upon reading $r$ the formula gives both $30n+r$ and $30n+r+1$ membership. For $r=29$ the latter number is a multiple of ten at least $30$. The initial state is $(0,0,1)$ and is unchanged by leading zeros.

## Why no tail can repeat

Assume a tail period $p$. For large $N$, the holes $30N+30$ and $30N+40$ must both remain holes after translation by $p$. If $10\nmid p$, both translates would have to be $5\bmod 30$, impossible since they differ by $10$. Thus $10\mid p$.

Now take $n=5N+1$. Both $n$ and its successor are selected, so $30n+5$ is a hole. Its translate is still not divisible by ten, forcing $30\mid p$. Write $p=30q$. Reading the hole formula at $30n+5$ shows that $q$ is a tail period of $P$.

Holes are at least five apart, so a selected integer cannot be isolated. Hence $\chi(n)=1$ precisely when $P(n-1)=1$ or $P(n)=1$. This gives $\chi$ the smaller tail period $q$, contradicting minimality of a least positive tail period.

## Each rule matters

Here are infinitely many holes made by just one rule, with $k\ge1$.

| Unique rule | Parameter | Hole |
| --- | --- | --- |
| $M_1$ | $x=30k+1$ | $10(2x+1)$ |
| $M_2$ | $x=30k+3$ | $20x$ |
| $M_3$ | $x=30k+1$ | $20x$ |
| $F$ | $x=5k+1$ | $30x+5$ |

The first three rows give residues $0,0,20$ modulo $30$, whereas $F$ gives only $5$ or $10$. In the first row the nearest endpoints are $x,x+1$. Moving out one step meets the hole $x-1$, and farther pairs enclose at least three selected terms. In the second row $x-1,x,x+1$ are selected, leaving only lag two. In the third row $x-1$ is a hole, so every possible pair encloses at least $x,x+1$, requiring lag three. The fourth row is not divisible by ten.

## Verification

Run lake update after extracting the project. Mixed.mixed_counterexample collects the properties. Mixed.no_dichotomy negates the necessary direction restricted to this class of forms. Mixed.Run.automatic covers digit strings of arbitrary length. Mixed.Run.removing_changes proves that deleting any one form changes the sequence. The web reader implements the recursion separately and its input limit applies only to the interface.

## Source and scope

See Hoang Xuan Thanh, [Greedy Sequences Avoiding Several Linear Expressions, volume II](https://doi.org/10.5281/zenodo.25557017), the dichotomy in chapter 4 and question 1 of chapter 12. We use the nonnegative forms defined in chapter 1. The counterexample refutes the general necessity claim and leaves the common-base sufficiency result intact. The special case of just two forms of sums $2,3$ requires separate analysis. This note has not been peer reviewed and makes no claim of priority.
