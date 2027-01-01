# How many votes above a quarter suffice in balanced districts?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Split $n$ voters into any number of nonempty districts whose sizes differ by at most one. Each voter supports one of two parties. A strict majority wins a district, and a tie counts for neither party. Let $a(n)$ be the fewest votes with which a party can win more districts than its opponent. We determine the exact limit estimated by Pontus von Brömssen in A380377.

## Two square roots suffice

For every $n\ge131072$ we prove

$$\frac{\sqrt2}{4}\ \le\ \frac{a(n)-n/4}{\sqrt n}\ \le\ \frac{\sqrt2}{4}+\frac{15}{4\sqrt[4]n}.$$

The limit is therefore $\sqrt2/4=0.353553\ldots$. Start with a square and lengthen one side by exactly as much as you shorten the other. The area drops by a square. A few changes to individual districts absorb the remainder.

## When is the lower bound exact?

Let the sizes be $m$ or $m+1$ with $m\ge1$. A party with $v$ votes has $W$ wins, $U$ losses and $T$ ties, where $W>U$. Twice its vote count exceeds the population by at least one in each win and equals it in each tie. Use the smallest possible size for wins and ties, then allow each loss the largest possible size. This gives

$$2v\ge(m+1)W+mT,\qquad 2v+(m+1)U\ge n+W.$$

Set $D=4v-n$. Add the two bounds, then double the second one to get

$$D\ge m(W+T-U)+2W-U\ge m+U+2,\qquad n\le D+2mU-2.$$

Now $4mU\le(m+U)^2\le(D-2)^2$, so for every positive integer $n$ we have

$$2n+1\le(D-1)^2,\qquad 4a(n)\ge n+1+\sqrt{2n+1}.$$

Equality gives $D^2=8v$, so $D=4c$ for some positive integer $c$. Then $n=8c^2-4c$ and $v=2c^2$. Conversely, take $c$ votes in each of $2c$ districts of size $2c-1$ and none in the other $2c-1$ districts of size $2c$. This attains the bound. The diagram shows $c=2$, giving $a(24)=8$.

## Stretching the square

Given $n\ge131072$, take the least positive integer $c$ with $8c^2-4c\ge n$. Write $g$ for the excess population. Two integer square roots give

$$c=\left\lfloor\frac{\lfloor\sqrt{2n}\rfloor+1}{4}\right\rfloor+1,\qquad g=8c^2-4c-n,$$

$$r=\left\lfloor\sqrt{g/8}\right\rfloor,\qquad e=g-8r^2,\qquad w=2(c+r),\qquad z=c-r.$$

Take $z$ votes in each of $w$ districts of size $2z-1$. Take none in the other $w-1$ districts, of which $e$ have size $2z-1$ and the rest size $2z$. The winning margin is one district and

$$4wz-w-2z-e=8c^2-4c-8r^2-e=n,\qquad 4wz-n=4c+e.$$

We still need $z>0$ and enough losses to shorten. From $(4c-5)^2\le2n<(4c-1)^2$ we have $c\ge128$ and $g\le16c-12$. Thus $r^2\le2c$ and $e\le16r+7$. The inequality $(r-14)^2\ge0$ gives $28r\le2c+196$. Together with $c\ge128$ this yields $r<c$ and $e<w$.

## The error and the limit

Write $s=\sqrt n$ and $t=\sqrt s$. Since $s\ge256$, we have $4c\le\sqrt2\,s+6$ and

$$r^2\le2c\le\frac34s+3\le\frac{49}{64}s.$$

Hence $r\le7t/8$. Using $t\ge16$ in the construction gives

$$4a(n)-n\le4c+e\le\sqrt2\,s+6+14t+7\le\sqrt2\,s+15t.$$

Dividing by $4s$ and using the lower bound proves the opening estimate. For numerical use, keep the integer bounds below. At $n=132612$ both equal $33282$.

$$\left\lfloor\frac{n+\lfloor\sqrt{2n}\rfloor+5}{4}\right\rfloor\le a(n)\le wz.$$

## How many districts can an optimum use?

Write $K=W+U+T$. The two counting bounds also give $K-1\ge2U$ and $2D-3-K\ge2m$. For the latter use $m\ge1$ and $D\ge m+K+1-U$. Multiply and use $n\le D+2mU-2$ to get

$$K^2+2n+1\le2K(D-1).$$

For $v=a(n)$ we have $D/\sqrt n\to\sqrt2$. Completing the square gives

$$\left(\frac{K}{\sqrt n}-\frac{D}{\sqrt n}\right)^2\le\frac{D^2}{n}-2\longrightarrow0.$$

Thus $K/\sqrt n\to\sqrt2$ for every choice of optimal partitions, including those with the fewest or the most districts.

A tie or a winning margin of at least two gives $D\ge2m+U+2$, hence $8mU\le(D-2)^2$ and $D^2\ge4n+4$. But for $n\ge810000$ we have $t\ge30$, so the construction gives $4a(n)-n\le2\sqrt n$. Every optimum from this point on has no ties, wins by one district and uses an odd number of districts.

## Verification

Extract the project and run lake update. Then run lake build. In the BalancedDistricts namespace, von_bromssen proves the limit, sharp_iff characterizes equality, calculator verifies the integer bounds, and optimal_shape and district_limit concern optimal partitions.

## Source and scope

Pontus von Brömssen · 2025-01-24 · [OEIS A380377](https://oeis.org/A380377) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A380/A380377.seq). The original entry estimates the limit at about $0.3538$. [A380381](https://oeis.org/A380381) and [A380382](https://oeis.org/A380382) track the two extreme optimal district counts. [A380383](https://oeis.org/A380383) suggests that $342$ is the last population allowing an even optimal count. Here we prove only finiteness for that question. This note has not been peer reviewed and makes no claim of priority.
