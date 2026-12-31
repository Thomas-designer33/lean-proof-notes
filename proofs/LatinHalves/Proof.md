# Counting half a Latin square

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

If an even-order Latin square is centrally symmetric and its main diagonal uses every symbol once, its order is a multiple of four. A two-color count suffices, with no restriction on the other diagonal.

## Color the symbols using the diagonal

Take an array of order $2m$. Central symmetry means a half-turn acts by a single permutation of the symbols. Color symbols on the first half of the main diagonal white and those on the second half black. Every pair of opposite cells then has opposite colors.

## Count the same color in two directions

Let $T,U,V$ count black cells in the upper left, upper right and lower left quadrants. Every row and every column contains the same number of black cells. The top half and the left half therefore have equal totals. Cancel their common corner.

$$T+U=T+V,\qquad U=V.$$

The upper right and lower left together form $m^2$ opposite pairs, each with one black cell. Thus

$$m^2=U+V=2U.$$

Consequently $m$ is even. At orders $4r+2$ there are no such squares and hence no equivalence classes.

## Verification

Extract the project and run lake update. Then run lake build. LatinHalves.evenHalf proves the half-order even. Theorem impossible proves emptiness. The two halves are indexed by opposite positions.

## Source and scope

Eduard I. Vatutin · 2021-01-11 · [OEIS A340545](https://oeis.org/A340545) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A340/A340545.seq). The same obstruction occurs in [A293778](https://oeis.org/A293778). Relabeling symbols by the diagonal reduces it to the two-cycle case of [Theorem 5.2 on automorphisms](https://arxiv.org/pdf/1509.05655#page=15). This is a direct formal counting proof of a known consequence. This note has not been peer reviewed and makes no claim of priority.
