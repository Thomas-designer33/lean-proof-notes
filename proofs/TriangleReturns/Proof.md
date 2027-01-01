# Power-of-two returns beside triangular numbers

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Jump forward from each position by the value written there and require a larger value on landing. In the lexicographically first positive solution, every term returns after a power of two.

## Where to write each value

Starting at index one, Rémy Sigrist asks for the lexicographically earliest sequence of positive integers satisfying

$$a(n+a(n))>a(n).$$

The first terms are 1, 2, 1, 3, 1, 2, 4, 3, 1, 2, 5, 3. The ones first return at distance two, then four, then eight. Other values obey the same power-of-two restriction.

Write Tₖ for the triangular numbers and work with the zero-based position N=n−1. The following rule gives every occurrence of k+1. Here p ranges over powers of two including one, and c is a nonnegative integer.

$$T_k=\frac{k(k+1)}2,\qquad N=T_k+pc,\quad 0\le c\le 2(p-k-1).$$

More than one scale p can describe the same position, but the row k is unique. We first prove that the table fills every position, then identify its sequence with the required solution.

## Reflect the index and double the step

Start with p=1, k=0 and c=N, keeping k below p. When c is too large, use the identity

$$T_{2p-1-k}-T_k=p(2p-1-2k).$$

When c is even keep k and halve c. When c is odd replace k by 2p−1−k, subtract the odd factor on the right from c, and halve the remainder. Both operations double the step while preserving N. Whenever we must continue, p is at most N, so the process terminates.

Now suppose the same position belongs to rows k<j, and let p be the smaller step. It divides both offsets, hence

$$2p\mid(j-k)(j+k+1).$$

The two factors have opposite parity. The even one must absorb all of 2p, so j+k+1≥2p. If the smaller step belongs to row j, this contradicts k<j<p. If it belongs to row k, the reflection identity puts N strictly below the triangular number at index 2p−1−k, whereas N is at least Tⱼ. This is again impossible.

## Why it comes first

Jumping k+1 from row k advances to the next triangular number without changing the offset pc. If the bound still holds we arrive in row k+1. Only the final two offsets can exceed its bound.

The last offset is a multiple of 2p, so we can use the doubled step. The penultimate offset lands exactly on the triangular number of index 2p−2−k, again in a strictly higher row. Thus every jump satisfies the inequality.

Conversely, every position in row k with k>0 has a predecessor at the same offset in row k−1. Its value k sends it directly here. Once the earlier values are fixed, this position must receive at least k+1. Row zero already has the least possible value one. This proves lexicographic minimality.

## The first return

From a position in row k of step p, we can advance by p and see the same value again unless we are at the endpoint. There we switch to step 2p and can advance by 2p. Thus the next occurrence exists and its distance d is at most 2p.

Let q be a step describing the next occurrence. If p divides q, both offsets are multiples of p and d is either p or 2p. If q divides p, the current offset is also a multiple of q and lies below the next one. We can take a single step q in that same row. Minimality gives d=q.

## Runs of gaps between ones

Return to indexing from one. In row zero the last position at step p is B(p). Every later one needs a larger step, so its offset is a multiple of 2p. Step 2p fills all these positions through B(2p).

$$B(p)=1+2p(p-1),\qquad B(2p)-B(p)=2p(3p-1).$$

Starting at B(1)=1, each block ends where the next begins. Gaps of 2p repeat exactly 3p−1 times. The run lengths 2, 5, 11, 23 and so on are [A055010](https://oeis.org/A055010) without the initial zero.

## Verification

Extract the project and run lake update. Then run lake build. Theorems exact_positions and earliest establish the position formula and lexicographic minimality. A323420 proves the first-return claim. Theorems enumeration, A055010 and every_gap verify the full sequence of gaps between ones.

## Source and scope

Rémy Sigrist · 2019-08-30 · [OEIS A323420](https://oeis.org/A323420) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A323/A323420.seq). The entry reports the return distances and the run lengths as empirical observations. Both follow from a single position formula and count as one problem. This note has not been peer reviewed and makes no claim of priority.
