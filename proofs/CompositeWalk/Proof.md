# Does the greedy composite-factor walk miss anything?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Start at zero. At every step take the least unused nonnegative integer sharing a composite divisor with the current term. Adams-Watters conjectured that every composite occurs. In fact the walk after its starting point visits each positive composite exactly once.

## Allow an arbitrary family of prime pairs

A shared composite divisor is equivalent to a shared product $pq$ of two primes, possibly equal. We may even prescribe any nonempty family of allowed prime pairs. Every positive multiple of an allowed product will still appear.

A move is always possible because a pair retained at the preceding step has infinitely many multiples and only finitely many have been used. Distinctness also forces the sequence eventually to stay above any fixed bound.

## A missing term forces an entire missing progression

Suppose an eligible positive integer $m$ is missed forever. Whenever the current value is a multiple of $m$, the next choice can be $m$ itself and hence is at most $m$. This can happen only finitely often. Choose a multiple $C$ of $m$ above every such current value. No positive multiple of $C$ ever occurs.

## Where can a new prime come from?

If the move uses a shared $pq$, the number $pqC$ is still available. Write the chosen value as $pqj$. Greediness forces $j\le C$. Every new prime factor is therefore at most $C$, while the others were already present at the preceding step.

Starting at the first positive term, all prime factors are bounded by $L=a_1+C$. Every later term satisfies $a_{n+1}\le pqC\le L^2C$. Infinitely many distinct natural numbers cannot lie in this fixed interval, a contradiction.

## Verification

Extract the project and run lake update. Then run lake build. CompositeWalk.construct and unique establish existence and uniqueness. Theorem covers handles arbitrary allowed pairs, linkIff verifies the divisor formulation, and adamsWatters gives the original permutation claim.

## Source and scope

Franklin T. Adams-Watters · 2014-12-08 · [OEIS A251756](https://oeis.org/A251756) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A251/A251756.seq). See [A251756](https://oeis.org/A251756#COMMENTS) and, for context on related greedy permutations, [The Yellowstone Permutation](https://cs.uwaterloo.ca/journals/JIS/VOL18/Sloane/sloane9.pdf). The observations about graphical slopes are outside this result. This note has not been peer reviewed and makes no claim of priority.
