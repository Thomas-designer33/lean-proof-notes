# Only the three-vertex corners merge

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

On a two-row grid the number of shapes up to rotation differs from half the directed count only at length three. This explains why the stability formula in A213431 begins at length four and gives the exact first width for every such length.

## Use the first step as an axis

Take two rows of n vertices each, n≥2. A directed path follows edges, has distinct vertices and no adjacency between nonconsecutive vertices, and cannot be extended at the terminal. Two paths represent one shape if translation and rotation align their ordered vertices. Write S(n,k) for the number of shapes with k vertices.

Read every path backward from the terminal. Write u and v for the first two vertices in this order and put e=v−u. Express every point z along e and its perpendicular. This places the terminal at the origin and the first step to the right. The signed second coordinate keeps the two mirror directions distinct.

$$z\longmapsto\bigl(e\cdot(z-u),\det(e,z-u)\bigr).$$

## Two possible beginnings

By the [two-row path encoding](https://power-series-lean-notes.sparseridge256.chatgpt.site/LadderPaths-en.html), horizontal travel never reverses and the terminal lies on an end column. Use a half-turn to place it on the left. Record a 0 for a column using one vertex and a 1 for two. Consecutive ones are forbidden, and exactly one of the first two bits is 1.

An initial 01 means a horizontal first step and 10 a vertical one. Within either family the turn at the third vertex recovers the terminal row, then the whole code is unique. To distinguish the families, look at the span along the first step.

The first coordinate of a vertical start never exceeds 1. A horizontal start with a fourth vertex has to reach the third column, attaining 2. Only three-vertex corners can merge. In that case switching the terminal row and exchanging 01 with 10 gives the same shape.

## Exactly when the counts stabilize

Let H(n,k) be half the number of directed paths. Just two shapes remain at length three. For longer paths only half-turn pairs have to be identified, giving

$$S(n,3)=2,\qquad S(n,k)=H(n,k)\quad(k\ge4).$$

Substituting the column count yields the proposed binomial sum. The converse is useful as well. Before width k−1 the shapes with a single doubled column among the first two are still missing.

$$S(n,k)=2\sum_{j=0}^{k-2}\binom{k-2-j}{\lfloor j/2\rfloor}\quad\Longleftrightarrow\quad n\ge k-1\qquad(k\ge4).$$

Possible lengths run without gaps from 3 to n+⌊(n+1)/2⌋, proving the proposed last nonzero position in each row of A213431.

## Summing over lengths

The [endpoint count](https://power-series-lean-notes.sparseridge256.chatgpt.site/LadderEndpoints-en.html) gives Fₙ₊₃−3 codes occupying between 2 and n columns. Each code has two choices of terminal row. Remove both copies of 01 since they are already represented by 10. The total Gₙ satisfies

$$G_n=2F_{n+3}-8,\qquad G_n-G_{n-1}=2F_{n+1}\quad(n\ge3).$$

This verifies the two-row recurrence in A213249. See the [rotation note](https://power-series-lean-notes.sparseridge256.chatgpt.site/StripShapes-en.html) for the three-row correction.

## Verification

Extract the project and run lake update. Then run lake build. Theorems frame_unit and frame_inverse verify the coordinate rotation. Theorems different, short_turn and unique identify the only mergers. A213431, greatest, gallery_size and A213249_two give the threshold, maximum length and total.

## Source and scope

Christopher Hunt Gribble · 2012-06-11 · [OEIS A213431](https://oeis.org/A213431) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A213/A213431.seq). We use [Gribble's path convention](https://oeis.org/wiki/Complete_non-self-adjacent_paths). The two-row part of [A213249](https://oeis.org/A213249) is included in the same problem. Both LadderPaths and LadderEndpoints are bundled. This note has not been peer reviewed and makes no claim of priority.
