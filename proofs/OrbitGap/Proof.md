# How long can an orbit avoid a dip before merging?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Fix any seed of the Manto–McMahon recurrence. Starting at any sufficiently late even index, satisfying $16x_n\ge3n$ throughout a sufficiently long interval forces a meeting with the orbit of seed one inside that interval. The required length grows only logarithmically with the starting index. Whether all positive seeds merge remains open.

## A finite interval suffices

Set $x_1=s$ and use the following update for $n>1$. Two orbits merge if they agree at the same index, since they agree forever after that.

$$x_n=\begin{cases}x_{n-1}+n&x_{n-1}\equiv1\pmod2,\\\lfloor |x_{n-1}-n|/2\rfloor&x_{n-1}\equiv0\pmod2.\end{cases}$$

Let $m\ge48$ be an integer with $x_{2m}\le4m$, and choose a nonnegative integer $p$ with $m\le2^p$. Choosing the smallest such value $p=\lceil\log_2 m\rceil$ gives logarithmic length. If $16x_n\ge3n$ throughout the following interval, then $x_{6j+6}=2j$ somewhere in it.

$$2m\le n\le2m+16p+104.$$

This is the value of the seed-one orbit at that index. Starting with $x_6=0$, the identity follows by induction. From $x_{6j+6}=2j$ the next six terms are

$$2j+3,\quad8j+11,\quad14j+20,\quad4j+5,\quad10j+16,\quad2j+2.$$

This orbit satisfies the lower bound from $n=18$ onward. We first prove the finite-interval assertion.

## Look at even indices

Put $a_i=x_{2i}$ and $y_i=x_{2i+1}$. If $a_i$ is odd then $2a_{i+1}=a_i-1$. Thus $4a_i\le3i+6$ forces $a_i$ even, since otherwise $16a_{i+1}<6(i+1)$. We only use the lower bound when the required successor still lies in the interval.

First reach $a_i=2j\le2i$. From $a_m\le4m$ it takes at most two steps of the even-index sequence to reach $a_i\le2i$. Odd values halve with rounding down. An even value gives $y_m\le m$. For even $y_m$ we have $a_{m+1}\le m+1$, and for odd $y_m$ we have $2a_{m+2}=y_m+2m+1$. At most two further halvings force an even value by the preceding test. Thus $i\le m+4$.

At such a position $y_i=i-j$. Its parity gives the following two updates.

$$\begin{aligned}2a_{i+1}&=i+j+2&& (y_i\equiv0\pmod2),\\2a_{i+2}&=3i-j+1&& (y_i\equiv1\pmod2).\end{aligned}$$

## The first contraction

We seek $a_i=2j\le i-8$. In the first update, $16(i-j)\ge6i+3$ and $i\ge48$ give $a_{i+1}\le i+1-8$. If it is odd, halving gives an even value meeting the target. In the second update, if $a_{i+2}$ is odd, halving yields $4a_{i+3}=3i-j-1$, which again suffices by the small-value test.

Only the second update with $a_{i+2}=2k$ remains. Then $k\le i+2$, so the same two rules apply again. Notice that

$$4\big(25k-15(i+2)+19\big)=-(25j-15i+19).$$

The integers in parentheses are congruent to four modulo five and cannot vanish. Every delay therefore divides a positive integer by four. The starting magnitude is less than $16i$, so this process must end.

## The second contraction

Once $2j\le i-8$, the first update gives an even $a_{i+1}$ by the small-value test. The second gives an odd $a_{i+2}$. Otherwise $4y_{i+2}=i+j+7$ and $16y_{i+2}\le6i+12$, below the required $6i+15$. Both paths return to the same range. Write $a_{i'}=2j'$ and put $u=3j-i+3$, $u'=3j'-i'+3$. Then

$$\begin{aligned}4u'&=u+11&& (i'=i+1),\\8u'&=-u&& (i'=i+3).\end{aligned}$$

At $u=0$ we have $i=3j+3$, exactly a meeting. Otherwise the positive integer $H(u)=|2u-5|$ contracts under both updates.

$$3H(u')\le2H(u).$$

The first rule gives $4H(u')\le H(u)+7$, sufficient for $H(u)\ge5$. Below that, $u\equiv1\pmod4$ forces $u=1$, giving $u'=3$. In the second rule $u$ is a nonzero multiple of eight. Thus $H(u)\ge11$ and $8H(u')\le H(u)+45$ suffices. The figure starts at $(i,j)=(700,346)$ and tracks $u$ and $H(u)$.

## Why logarithmic length suffices

The first even checkpoint satisfies $i\le m+4\le2^{p+1}$. Set $q=p+5$. The first contracting integer is below $2^q$. The second stage therefore begins within $2q+3$ even-index steps. At this new index $i'\le i+2q+3$, the second height is at most $2i'+1<2^q$, using $p+1\le2^{p+1}$ and $m\ge48$.

Two returns multiply the height by at most $4/9$, so within $2q$ returns we must reach $u=0$. Each return takes at most three even-index steps. Allowing eight extra original indices to inspect successors, the farthest index needed is at most

$$2(m+4)+2(2q+3)+12q+8=2m+16p+102.$$

The stated interval has two indices to spare. Finally $a_m\le4m$ holds eventually for any seed. An odd value decreases at the next step. For an even value above $2m$, the formula $y_m=\lfloor(a_m-2m-1)/2\rfloor$ gives a smaller value within two steps. Thus $a_m\le2m$ eventually occurs. The weaker bound $a_m\le4m$ propagates to the next index.

Consequently every nonmerging orbit dips below $3n/16$ in the stated interval for every sufficiently large $m$. In particular, merger is equivalent to eventually satisfying the lower bound at every index.

## Verification

Extract the project and run lake update. Then run lake build. OrbitGap.finite_criterion gives a meeting in the bounded interval. Theorems eventually_bounded, merger_iff and frequent_dips prove eventual entry, the equivalence and the repeated dips. Theorem universal_reduction states only an equivalence between two universal assertions.

## Source and scope

Vincenzo Manto & James C. McMahon · 2026-10-17 · [OEIS A400113](https://oeis.org/A400113) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A400/A400113.seq). The [all-seeds question in A400113](https://oeis.org/A400113#COMMENTS) remains unresolved. Aafi Khan Malek’s [Six affine subsequences](https://aixiv.online/abs/2612.02340) gives the seed-one formulas and a finite merger certificate. We prove the interval criterion directly from the recurrence, independently of that certificate. This note records partial progress. This note has not been peer reviewed and makes no claim of priority.
