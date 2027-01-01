# Fixed points of a greedy binary permutation

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Why do 1, 6, 26 and 106 land in their own positions? Doubling the index doubles its binary interval but preserves the distance from the image to the right endpoint.

## Which indices stay put

Take the lexicographically least sequence of distinct positive integers in which a(2n) has every one-bit of a(n). We prove the fixed-point pattern recorded by Rémy Sigrist in A316385.

$$a(n)=n\quad\Longleftrightarrow\quad \exists j\in\mathbb{Z}_{\ge0},\quad n=\frac{5\cdot4^j-2}{3}.$$

## Two halves of a binary interval

Start with a(1)=1. Write H=2ᵏ. For H≤s<2H we have

$$a(2s+1)=H+s,\qquad a(2s)=2H+a(s).$$

Suppose the preceding interval [H,2H) has been permuted. In [2H,4H), odd positions fill the lower half in order and even positions fill the upper half in the order inherited from the preceding interval. The two halves cover the whole interval exactly once.

This also proves minimality. Shorter numbers are exhausted, so each odd position takes the least unused value. An even position must retain all the one-bits of a(s). After removing the leading bit of any candidate in this interval, the remaining value must be at least a(s). Equality is available.

## Follow the distance to the endpoint

Write n=2ᵗq with q odd. For q=1 the image stays one unit below the right endpoint, so only n=1 is fixed. Otherwise put q=2s+1, H≤s<2H and d=4H−q. Each doubling adds the same amount to the interval endpoint and to the image. Hence

$$2^t\cdot4H-a(n)=4H-a(q)=3H-s.$$

At a fixed point the left side is 2ᵗd. Eliminating s by 2s=4H−d−1 gives

$$(2^{t+1}-1)d=2^{k+1}+1.$$

## Why exactly one trailing zero

We have t>0 since H+s<2s+1. Let r be the remainder of k+1 upon division by t+1. Since 2ᵗ⁺¹ is congruent to one modulo 2ᵗ⁺¹−1, we obtain

$$2^{t+1}-1\mid 2^r+1,\qquad 2^{t+1}-1\le 2^r+1\le 2^t+1.$$

This forces t=1 and then r=1, so k=2j. Now 3d=2H+1, giving n=(20·4ʲ−2)/3.

Conversely take H=4ʲ and s=(5H−2)/3. This is an integer with H≤s<2H. One odd step followed by one even step yields

$$a(4s+2)=4H+(H+s)=4s+2.$$

Together with the initial 1, this gives exactly the stated set.

## Verification

Extract the project and run lake update. Then run lake build. Theorem least_a establishes the greedy definition, gap gives the invariant, obstruction and exponent give the divisibility restriction, and A316385 proves both directions of the classification.

## Source and scope

Rémy Sigrist · 2018-07-01 · [OEIS A316385](https://oeis.org/A316385) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A316/A316385.seq). The proposed fixed points form [A020989](https://oeis.org/A020989). An [earlier Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/62134) for the inverse permutation [A316472](https://oeis.org/A316472) already gives the same binary decomposition. We include a self-contained derivation and count only the fixed-point question. This note has not been peer reviewed and makes no claim of priority.
