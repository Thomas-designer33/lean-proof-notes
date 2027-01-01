# A grid hidden in ternary digits

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

After two updates modulo three, nine cells are active but their values sum to thirteen. Separating the axes and reading the residue two as minus one gives both quantities at once.

## Starting from one cell

Put one at the origin and zero elsewhere. Each step sums the four old diagonal neighbours and takes the least nonnegative residue modulo p. After t updates let Mₚ(t) denote the sum of values and Cₚ(t) the number of active cells. A320030 includes the initial state, so its nth term is M₃(n−1). [A320100](https://oeis.org/A320100) starts after one update and gives M₅(n).

In the ternary expansion of t, let u count the ones and v count the twos. Then

$$C_3(t)=4^u9^v,\qquad M_3(t)=4^u\,\frac{3\cdot9^v-1}{2}.$$

## Two independent directions

Each step changes both coordinates by one, independently choosing the two signs. To reach (2i−t,2j−t), the horizontal sign must be positive i times and the vertical sign j times. The cell value is therefore

$$\binom ti\binom tj\bmod p.$$

For a prime p, Lucas's theorem separates a Pascal row into the base-p digits d of t. At each digit the column can range from zero to d while keeping the coefficient nonzero. Choosing independently for the two axes gives

$$C_p(t)=\left(\prod_{d\text{ in }t}(d+1)\right)^2.$$

## Reading residues as signs

Modulo three, encode the residues 0, 1, 2 by 0, 1, −1. The encoding preserves multiplication. The three digit rows are (1), (1,1) and (1,−1,1), with signed sums 1, 2, 1. Thus the signed sum on one axis is 2ᵘ. Across both axes it is 4ᵘ.

Write N₁ and N₂ for the numbers of cells with values one and two. Then

$$N_1+N_2=C_3(t),\qquad N_1-N_2=4^u,\qquad 2M_3(t)=3C_3(t)-4^u.$$

Entry 3ᵏ corresponds to t=3ᵏ−1, whose ternary expansion consists of k twos. This recovers (3·9ᵏ−1)/2 from [A096053](https://oeis.org/A096053).

## When the four copies overlap

Fix a prime p and a nonnegative integer k. Multiplying time by p appends a zero digit, preserving the multiplicity of every nonzero cell value. In particular, a single seed gives four cells of value one at t=pᵏ, located at (±t,±t).

Group the seed sites by the two coordinate parities. Each class can be translated to sites (2i,2j), so the same calculation applies to each. For any finite initial pattern, superposition gives four copies at those displacements, added modulo p wherever they overlap. If both coordinate spans are less than 2t, the copies are disjoint. For each fixed p and finite initial pattern, the active count at t=pᵏ is therefore exactly four times the initial active count for all sufficiently large k.

The stronger reading that the counts must agree at every prime-power time has a counterexample. Modulo three, put a one at each of (0,0) and (2,0). Two cells overlap at the first update, leaving six active cells. Every t=3ᵏ with k≥1 gives eight. The formal proof uses Pascal's identity to express this count as the product of nonzero counts from consecutive rows.

## Verification

Extract the project and run lake update. Then run lake build. Theorem rule checks the local update. Theorems support_formula and A320030 give the digit laws. Theorems single_seed, four_copies and overlap treat one cell, superposition for finite seeds and the two-cell counterexample.

## Source and scope

Nathan M Epstein · 2018-12-10 · [OEIS A320030](https://oeis.org/A320030) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A320/A320030.seq). We follow the diagonal rule in the text. The sample code uses axial neighbours, taken to the diagonal model for a single seed by (x,y)↦(x+y,x−y). For prior results on nonzero entries and the distribution modulo three in Pascal rows see [Eric Rowland and references therein](https://ericrowland.github.io/papers/The_number_of_nonzero_binomial_coefficients_modulo_p%5Ealpha.pdf). This note has not been peer reviewed and makes no claim of priority.
