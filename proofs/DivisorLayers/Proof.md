# Which divisor starts a layer?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Each increase in the width of the diagram marks an odd divisor, even when we restrict attention to a single part.

## Question and result

List the divisors of $n$ in increasing order and break whenever the next divisor exceeds twice the preceding one. Separately, slice the symmetric diagram of $\sigma(n)$ into unit layers. Each continuous stretch of a layer is a subpart.

The groups and diagram parts match in order. Each part has exactly as many subparts as there are odd numbers in its divisor group. For $n=15$, the groups are $(1),(3,5),(15)$. The widths are $1,0,1,1,2,2,1,1,0,1$, so the three parts contain $1,2,1$ subparts respectively.

## Folding the second half

Take the greatest $r$ satisfying $r(r+1)\le 2n$. The Munn–Hoft width formula counts divisors $d\mid n$ with $d\le k<2d$ in each left column $k$. The right half is the mirror image. Give every divisor $x$ of $2n$ a boundary position.

$$L(x)=\begin{cases}x&x\le r,\\2r+2-2n/x&x>r.\end{cases}$$

This map is strictly increasing and $L(x)+L(2n/x)=2r+2$. The two factors cannot both be at most $r$. If both exceed $r$, the upper bound $2n<(r+1)(r+2)$ forces both to equal $r+1$.

Thus the entire width profile counts coverage by the following intervals. On the left this is the width formula, and reflection takes the interval of $d$ to that of $n/d$.

$$I_d=[L(d),L(2d)),\qquad d\mid n.$$

## Count the rises

For consecutive divisors $d<e$, there is no empty column between their intervals exactly when $L(e)\le L(2d)$, or $e\le 2d$. Thus a group from $a$ through $b$ covers precisely one part $[L(a),L(2b))$. Both endpoints increase strictly, so all parts occur in the original order.

Exactly one interval starts at $L(d)$. If $d$ is even, $I_{d/2}$ ends there and the width stays fixed. For odd $d$ no interval ends, so the width rises by one. Each subpart starts at such a rise, and each rise opens just one subpart. This proves the correspondence.

## The middle part

Write $n=2^t m$ with $m$ odd. Each odd divisor $d$ belongs to the same group as $2d,\ldots,2^td$. These chains partition the divisors, so each group has length $t+1$ times the subpart count.

Reflection takes endpoints $a,b$ to $n/b,n/a$. The middle group is precisely the one with $ab=n$, and it matches the middle part. If neither exists, both quantities vanish. Consequently

$$\mathrm{A400974}(n)=(\nu_2(n)+1)\,\mathrm{A384230}(n).$$

## Verification

Extract the project and run lake update. Then run lake build. Layers.subparts proves the order correspondence and local counts. Layers.middle_product proves the central formula. The formalization starts from the divisor formula for the width row and identifies subparts by the starts of contiguous stretches in unit layers.

## Source and scope

An [earlier Lean file](https://github.com/lefttosolve2/open-math-agents/blob/0983524039a8cbfa631e0bbdf8036bb1fbe3bb36/proofs/oeis-a280940.lean) treats the part counts. See also [the review of Höft’s earlier work](https://github.com/lefttosolve2/open-math-agents/issues/318189) and [the discussion of definitions for A400974](https://github.com/lefttosolve2/open-math-agents/issues/233053). Here subparts are defined from the reflected width row, including the case of an absent middle part.

Omar E. Pol · 2026-01-13 · [OEIS A280940](https://oeis.org/A280940) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A280/A280940.seq). See also [A384225, conjecture 1](https://oeis.org/A384225), [A400974](https://oeis.org/A400974) and [A384230](https://oeis.org/A384230). We use the width model in [A262045](https://oeis.org/A262045) and [Hoft’s proof of Munn’s formula](https://oeis.org/A249223/a249223.pdf). Hoft gave the total count in [A279387](https://oeis.org/A279387) and related groups to areas in [a separate paper](https://oeis.org/A237270/a237270_4.pdf). The formal statement in [an earlier Lean record](https://lefttosolve.com/p/oeis-a384225) is the group length identity of A384225, conjecture 2. We rederive that factor and identify the subparts within each group. This note has not been peer reviewed and makes no claim of priority.
