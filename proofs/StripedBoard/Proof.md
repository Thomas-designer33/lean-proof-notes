# An optimal pairing on a striped board

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

No two selected cells may be exactly two steps apart horizontally or vertically. Color the board in alternating two-by-two blocks. One pairing certifies that this pattern is optimal.

## Start with a rectangle

Allow positive forbidden distances $k,l$ on the two axes. On an axis of length $n$, mark the first $k$ positions $+1$, the next $k$ positions $-1$ and repeat. Complete periods cancel. The remaining segment gives the sign sum

$$\delta_k(n)=\min(r,2k-r),\qquad r=n\bmod 2k.$$

Color a cell by the product of its coordinate signs. A forbidden step reverses color, so all positive cells can be taken together. The excess of positive over negative cells is the product of the two sign sums. Hence the positive count is

$$M=\frac{nm+\delta_k(n)\delta_l(m)}{2}.$$

## Every negative cell has a distinct partner

In each row, pair corresponding positions of every positive stripe and the negative stripe immediately after it. Every negative position finds a partner. Only positive positions can remain at the end.

Now pair the remaining whole columns vertically by the same rule. Every final singleton has positive sign on both axes. Each pair contains one cell of each color, separated by a forbidden distance.

In any legal selection, leave each positive cell in place and move each negative cell to its positive partner. Distinct negative cells have distinct partners and a partner cannot already be selected. This injects the selection into the positive cells, proving optimality.

## The three proposed formulas

Set $k=l=2$ on an $n$ by $n$ board. The quantity $\delta_2(n)$ is the distance from $n$ to the nearest multiple of four, giving

$$M=\begin{cases}n^2/2&n\equiv0\pmod4,\\(n^2+1)/2&n\text{ odd},\\n^2/2+2&n\equiv2\pmod4.\end{cases}$$

## Verification

Extract the project and run lake update. Then run lake build. StripedBoard.rectangle supplies both a construction and an upper bound. A348484 specializes them to the three formulas.

## Source and scope

Yang Hong · 2021-10-20 · [OEIS A348484](https://oeis.org/A348484) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A348/A348484.seq). R. J. Mathar gave the two-by-two checkerboard lower bound for squares in the 2022 entry comments. Here a matching certifies optimality and also handles rectangles with unequal forbidden distances. This note has not been peer reviewed and makes no claim of priority.
