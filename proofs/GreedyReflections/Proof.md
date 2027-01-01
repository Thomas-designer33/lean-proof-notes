# Reflecting along progressions locates every occurrence

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The value m in this greedy sequence occurs at exactly m+1 odd positions. Doubling those positions repeatedly generates every occurrence of m.

## When is a value blocked?

Start at position 1 and always use the smallest legal nonnegative integer. For an arithmetic progression z < y < x with a(z) ≥ a(y), the value a(y) is blocked at x. We construct a full row of positions at once and prove that the rows implement the greedy rule.

Here are the odd positions of the first four values. Each new row requires splitting just one residue class.

$$0\mapsto (1),\quad 1\mapsto (3,5),\quad 2\mapsto (7,9,13),\quad 3\mapsto (11,15,17,21).$$

## Splitting one class at a time

Work first with odd positions. Row m has b = m+1 increasing starts. Pair each start s with a step d to represent the ray beginning at s with that step. The union of the rays is the set of positions still available. Initially there is just one ray, starting at 1 with step 2.

Reserve all the starts for the current value. After dropping the first point, each ray starts at s+d. Take the rightmost ray of shortest step and separate its remaining terms into two alternating rays.

$$(s,d)\longmapsto (s+d,2d),\ (s+2d,2d).$$

Let p be the largest power of two at most b. The first 2p−b steps are 2p and the rest are 4p. This follows by induction on the split. When the last short step is split, all steps become 4p and the next row doubles p.

Write F for the first start. The last is 2F−1, the first gap is p when present, and all gaps are at most 2p. Indeed, starts up to and including the splitting start shift by 2p. Its second copy and everything farther right shift by 4p. All old gaps persist and one gap of 2p is inserted. The first start increases by 2p and the last by 4p.

## The class of a midpoint cannot lie between the endpoint classes

Extend every ray backwards to its entire residue class. Number the classes in order of their starts. They partition the odd integers. For any three terms in arithmetic progression, a monotone sequence of class indices must be constant.

Initially there is one class. Merging the two new classes preserves monotonicity, so the three terms must come from a common parent class. It has at most two children. Monotonicity makes the midpoint share a child with one endpoint, and x+z = 2y puts the other endpoint in that same child. This proves the assertion by induction.

Consequently two odd starts y < x never conflict. Otherwise z = 2y−x would still be available, with its own start at most z. The three class indices would increase strictly, contradicting the midpoint property.

## A witness for every blocked position

Extend availability and selection to positive integers by taking their odd parts. Each odd start now supplies a chain of doubled positions. If x is even then z is even too. For even y we can halve all three. If y is an odd start while both even endpoints are available, they are at least 2F but y is below 2F, impossible. For an odd start x, a smaller selected y cannot be even since every even selection is at least 2F. Thus all selected positions are safe.

Conversely, let x be available but unselected. Halve an even x and double the resulting progression, so it suffices to handle odd x. Take the nearest preceding selected position y and set z = 2y−x. Since 2y is also selected, z is positive.

If y is odd, the gap bound gives x−y < 2p. Since x is not a start, its own start is at most x−2p, strictly below y. The midpoint property puts the start of the class of z below y as well. It cannot exceed z, since it would then exceed it by at least 2p. Thus z is available.

For even y write y = 2ʰs with h ≥ 1 and s an odd start. Let g be the gap from s to the next selection, using 2F after the last start. We have s−g ≥ F−p since the initial gap is p and all later starts are at least F+p with gaps at most 2p. Scaling the gap gives

$$z>2^h(s-g)\ge 2(F-p).$$

Here F ≥ p. Any odd integer below the start of its residue class is at most 2F−1−2p. Thus z is available. These progressions rule out every smaller value. Since F tends to infinity, every position is eventually selected, proving lexicographic minimality.

## An index shift in the first occurrence

Values are constant along each doubling chain. The only odd start for zero is 1, and the odd starts for one are 3 and 5. Thus zeros occur at the powers of two and ones occur at 3 and the entries of A164095.

Write Fₘ for the first position of m. The increments of the first start give

$$F_0=1,\quad F_{m+1}-F_m=2^{\lceil \log_2(m+2)\rceil}.$$

The first position is therefore the sum below, and the last odd position is 2Fₘ−1.

$$F_m=\sum_{k=1}^{m+1}2^{\lceil\log_2 k\rceil}.$$

By the summation formula recorded in A181497 this is A181497(m+1). The entry gives the argument as m. Already for m = 1 we have A181497(1) = 1, whereas the first one is at position 3.

## Verification

Extract the project and run lake update. Then run lake build. A306696 proves legality and lexicographic minimality. Theorems odd_bijection, odd_classes and last_odd describe the positions. See first_occurrence and unshifted_false for the index correction.

## Source and scope

Rémy Sigrist · 2019-03-05 · [OEIS A306696](https://oeis.org/A306696) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A306/A306696.seq). We use the recurrence of [A164095](https://oeis.org/A164095) and the sum recorded in [A181497](https://oeis.org/A181497) by Alexander Krivilev on August 20, 2026. Lean defines staircase by this sum and does not independently prove its connection to A056753. This note has not been peer reviewed and makes no claim of priority.
