# Which triangle in a row has the largest area?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Each step from the triangle with sides 3, 4, 5 offers three directions. Two positive integers reveal the unique smallest area at the left edge and the unique largest area at the centre of every row.

## Three paths in one coordinate system

Rémy Sigrist records empirical area formulas for the left, middle and right entries of each row in A322170. Row n has 3ⁿ⁻¹ nodes, starting at row one. Write a and b for the legs, c for the hypotenuse and S for the area. Use x+y and y as Euclid's parameters.

$$a=x(x+2y),\quad b=2y(x+y),\quad c=(x+y)^2+y^2,\quad S=xy(x+y)(x+2y).$$

The root is (1,1). Substituting the following three maps gives exactly the matrix actions of [A321768](https://oeis.org/A321768). A parent in column k has children in columns 3k−2, 3k−1 and 3k.

$$L(x,y)=(x,x+y),\quad M(x,y)=(x+2y,x+y),\quad R(x,y)=(x+2y,y).$$

## Why the middle is the unique maximum

The middle map takes the larger option for each coordinate, and both outputs increase strictly in each input. Starting from the same node, either outside choice strictly loses in one coordinate. Induction shows that the all-middle path dominates in both coordinates, strictly in at least one against every other path.

All four factors of the area are positive. Increasing either coordinate strictly increases the area, proving uniqueness. The middle column of row n is (3ⁿ⁻¹+1)/2.

## Why the left edge is the unique minimum

Put u=x+2y. Its three possible increments are 2x, 2(x+y) and 2y. It starts at three and rises by at least two at each step, so u≥2n+1 in row n. Rewrite the area as

$$4S=u(u^2-1)+u(x-1)\bigl(4y(x+y)-x-1\bigr).$$

The last parenthesis is strictly positive. The first term increases with u, and the second vanishes only at x=1. Only the all-left path keeps x=1. It gives y=n and attains the bound. The all-right path keeps y=1 and gives x=2n−1.

$$S_L(n)=n(n+1)(2n+1),\qquad S_R(n)=(2n-1)(2n)(2n+1).$$

## Pell numbers give the middle area

Start at (U₀,P₀)=(1,0) and iterate the middle map. Step one gives the root. Both coordinates satisfy the Pell recurrence zₙ₊₂=2zₙ₊₁+zₙ. The two legs of the middle triangle in row n are therefore UₙUₙ₊₁ and 2PₙPₙ₊₁.

$$H_n=U_n U_{n+1} P_n P_{n+1},\qquad (H_0,H_1,H_2)=(0,6,210).$$

Why does a product of four factors need only a third-order recurrence? The middle map changes a−b to b−a, so (a−b)² stays one. Since c²=a²+b², we have 4Hₙ=c²−1. The hypotenuse satisfies cₙ₊₂=6cₙ₊₁−cₙ. Squaring and eliminating the cross term gives

$$H_{n+3}=35H_{n+2}-35H_{n+1}+H_n.$$

This is the defining recurrence of [A029549](https://oeis.org/A029549). The two edges give [A055112](https://oeis.org/A055112) at n and [A069072](https://oeis.org/A069072) at n−1. Row two has areas 30, 210, 60.

## The difference under the square root

The title of [A321785](https://oeis.org/A321785) reads √(b²−a²), which gives √7 at the root and contradicts the listed first term one. Its PARI program uses √(c−b), paired with √(c+b) in [A321784](https://oeis.org/A321784). Our coordinates explain the integer values in the program.

$$c-b=x^2,\qquad c+b=(x+2y)^2.$$

## Verification

Extract the project and run lake update. Then run lake build. The three branch lemmas check the matrices. Theorems covers and decode_col check the indexing. Theorems min_area and max_area give sharp bounds with equality cases. Theorems side_values, mid_values and size_recurrences prove the three area formulas. Theorem title_counterexample checks the discrepancy.

## Source and scope

Rémy Sigrist · 2018-11-29 · [OEIS A322170](https://oeis.org/A322170) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A322/A322170.seq). For earlier Pell formulas along the middle ray see Kevin Ryde, [Trees of Primitive Pythagorean Triples](https://absinthe.tuxfamily.org/user42/triples/triples.pdf), page 6. We treat the area formulas and row extrema together. The discrepancy refers to the cited version of the entry. This note has not been peer reviewed and makes no claim of priority.
