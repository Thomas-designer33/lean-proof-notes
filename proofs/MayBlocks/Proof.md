# Move the last entry to the front

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Rémy Sigrist’s adjacency rule concerns the positions of the ones in binary. Consecutive numbers must have disjoint sets of positions, or one set must contain the other. The lexicographically first injective sequence of nonnegative integers satisfying this rule is A370790. It restarts the May code at each power of two.

## Three observations from one formula

Write $x\wedge y$ for bitwise AND. Let $M$ be the May code A303767. We prove $a(0)=0$ and

$$a(2^k+r)=2^k+M(r)\qquad(0\le r<2^k).$$

The code permutes each prefix $[0,2^k)$ and fixes zero. This gives all three observations by Sigrist.

$$a(2^k)=2^k,\qquad \ell(a(n))=\ell(n),\qquad a(n)\wedge a(n+1)=0\ \Longleftrightarrow\ \exists k\ge0,\ n+1=2^k.$$

Here $\ell$ denotes binary length, counting zero as a single digit. From index 8 through 15, removing the common leading bit leaves

$$0,\ 1,\ 3,\ 2,\ 6,\ 4,\ 5,\ 7.$$

## First allow inclusion alone

Start at zero in $[0,2^k)$ and repeatedly visit the least unused number whose set of ones is comparable by inclusion to that of the current number. Suppose the resulting list $P$ exhausts the interval and ends at $z$. Doubling the interval leaves each of these steps minimal because every new number is larger.

Write $h=2^k$. To go from $z$ to $h+y$, the new leading bit forces $y$ to contain every one of $z$. The smallest choice is $h+z$. Within the upper half we can strip the shared leading bit and again use inclusion alone.

Starting again at $z$, the next entry is zero if any entries remain. Then follow $P$ in its old order, omitting the final $z$. Removing the former last entry from consideration leaves every earlier minimum available. In two rows this reads

$$P=(p_0,\ldots,p_{h-2},z),\qquad P'=(z,p_0,\ldots,p_{h-2}).$$

Append $P'$ with $h$ added to every entry to $P$. Starting with the singleton $(0)$, induction proves exhaustion and gives the recursion of the May code.

$$M(0)=0,\qquad M(h)=h+M(h-1),\qquad M(h+r)=h+M(r-1)\quad(0<r<h).$$

## Restoring the disjoint option

Return to Sigrist’s rule. After the lower half, $h$ is now legal because its bitwise AND with every smaller number is zero. It is also the smallest unused number. After removing the high bit, the upper half therefore starts at zero, with no rotation required.

Two entries of the upper half share a leading one, so disjointness cannot occur inside the block. Inclusion forces the order $M(0),\ldots,M(h-1)$. Each resulting prefix of power-of-two length uses all its own values. Any smaller legal choice would occur in a sufficiently long such prefix and contradict minimality there. This proves existence and lexicographic minimality for the infinite sequence.

Inside a block the AND retains the leading one. At each boundary the first new entry is exactly the next power of two. These boundaries, beginning with the step from zero to one, are precisely the disjoint steps.

## Verification

Extract the project and run lake update. Then run lake build. Theorems may_tour and code_recursion verify the greedy property and recursion of the May code. Theorems characterized, may_formula and sigrist establish uniqueness, the block formula and the three observations.

## Source and scope

Rémy Sigrist · 2024-03-02 · [OEIS A370790](https://oeis.org/A370790) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A370/A370790.seq). For the existing definition and recursion of the May code see Antti Karttunen’s [A303767](https://oeis.org/A303767). A370790 already notes the connection. We derive the block formula from the original minimality condition. Binary lengths and boundary indices are [A070939](https://oeis.org/A070939) and [A000225](https://oeis.org/A000225). This note has not been peer reviewed and makes no claim of priority.
