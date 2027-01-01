# Which starting vertex belongs in the recurrence

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A213954 proposes four recurrences for four starting positions. The first holds. The other three all subtract a corner count from four widths earlier. Keeping the same starting position in that term makes all four laws valid over their stated ranges.

## The first discrepancy

Take directed paths on a grid of three rows and n columns. Steps follow edges. Vertices are distinct, nonconsecutive vertices are nonadjacent, and no further step is possible at the terminal. T(n,k) counts paths from a specified vertex in the order of the table. Positions 1 and 2 represent the outer and middle rows of the first column. Positions 3 and 4 use the second column.

The first width of the second formula shows the discrepancy. The printed lag is T(2,1)=3. The same-start lag T(2,2)=4 restores equality.

$$68-2\cdot32-3=1,\qquad 68-2\cdot32-4=0.$$

## Two directions from any start

Let a and b count the columns to the left and right of the start, with a+b≥1. Use X for an outer start and Y for a middle start. We use the column counts of the [three-row return proof](https://power-series-lean-notes.sparseridge256.chatgpt.site/ThreeRowPaths-en.html). At positive indices f and m agree with F and M. Set f₀=m₀=0 since a direction with no columns is unavailable. Write cⱼ=Cⱼ−1.

From an outer start a straight departure to the right allows b possible turning columns. Each return gains cₐ continuations over a closed boundary. The same reasoning works to the left. A middle start leaves no return corridor through the starting column after the first horizontal step.

$$X(a,b)=f_a+f_b+b c_a+a c_b,\qquad Y(a,b)=m_a+m_b.$$

## Fix the left side and extend the right

Fix a and apply the following difference operator in b. Substitution of the column recurrences with c₀=0 and cⱼ₊₁=Rⱼ−1 gives

$$(Lv)_b=v_{b+4}-2v_{b+3}-v_b.$$

$$(Lf)_b=2,\quad (Lm)_b=0\quad(b\ge1),\qquad (Lc)_b=4\quad(b\ge4).$$

The operator sends 1 to −2 and b to −2(b+1). The two-direction formulas now give laws for every fixed starting position.

$$(LX)_b=2-2f_a+4a-2(b+1)c_a\qquad(b\ge4).$$

$$(LY)_b=-2m_a\qquad(b\ge1).$$

At a=0 the return term disappears, so the outer formula holds from b=1. For a≥1, taking b=3 instead increases the outer result by a because (Lc)₃=5. For the middle row b=0 gives four extra. These boundary statements concern the whole grid, while the table displays only selected starts.

## Four corrected laws and the printed errors

Here n=a+b+5. Set a to 0 or 1 and use f₁=3, m₁=4 and c₁=0. The constants and thresholds below are in order for k equal to 1, 2, 3 and 4.

$$T(n,k)-2T(n-1,k)-T(n-4,k)=d_k\qquad(n\ge N_k).$$

$$(d_1,d_2,d_3,d_4)=(2,0,0,-8),\qquad (N_1,N_2,N_3,N_4)=(6,6,10,7).$$

Subtracting the corner count as printed changes the result by exactly T(n−4,k)−T(n−4,1). The second result is one too high at n=6 and low thereafter. The third is low throughout n≥10. The fourth happens to agree at n=7 and is low thereafter.

The column laws also determine these signs. For j≥2, expanding Fⱼ−Mⱼ leaves the H term from two steps earlier large enough to offset the difference between P and D, giving mⱼ<fⱼ. Using Rⱼ≤Fⱼ and Hⱼ≥3 for j≥1 gives X(1,j)<fⱼ₊₁ for j≥1 and Y(1,j)<fⱼ₊₁ for j≥2. Thus the printed equalities cannot reappear at later widths.

## Verification

Extract the project and run lake update. Then run lake build. The bundled ThreeRowPaths module models the paths. Theorems rim_formula and Y_formula give the two-direction counts, and rim_law and mid_law give the general recurrences. A213954 collects the corrected laws. Three theorems ending in printed check the discrepancies.

## Source and scope

Christopher Hunt Gribble · 2012-06-30 · [OEIS A213954](https://oeis.org/A213954) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A213/A213954.seq). The result concerns the indices in the snapshot and [Gribble's path convention](https://oeis.org/wiki/Complete_non-self-adjacent_paths). The correction changes the formulas and leaves the displayed examples intact. The four starts are counted as one problem. This note has not been peer reviewed and makes no claim of priority.
