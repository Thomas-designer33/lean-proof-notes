# The missing third in an incentral triangle

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

In an integer-sided isosceles triangle, the three internal angle bisectors meet their opposite sides at the vertices of the incentral triangle. Its area can be an integer even when none of its sides is integral.

## A counterexample

The equal sides have length $a=4747$, the base has length $b=1880$, and the altitude is $h=4653$. With the base midpoint $K$ at the origin, the other two feet are

$$I=(2020/3,1320),\qquad J=(-2020/3,1320).$$

The new area is $888800$. The horizontal side has length $4040/3$ and each of the other two has squared length $19762000/9$. None of the three lengths can be an integer.

## Why only a factor of three can intervene

Put the base endpoints at $(\pm b/2,0)$ and the apex at $(0,h)$. The angle bisector theorem puts the two feet at $(\pm x/2,y)$, where

$$x=\frac{ab}{a+b},\qquad y=\frac{bh}{a+b}.$$

Suppose the new area $T=xy/2$ is integral. From $4h^2=4a^2-b^2$ and $b-x=b^2/(a+b)$ we get $4y^2=4x^2-(b-x)^2$. Multiplication by $x^2$ eliminates the height and gives

$$3x^4+2bx^3-b^2x^2-16T^2=0.$$

Write $x=u/d$ in lowest terms. Clearing denominators gives $d\mid 3u^4$, so $d\mid3$. If a sloping side has integer length $s$, then $s^2=x^2/4+y^2$ also gives

$$4x^2+2bx-b^2-4s^2=0.$$

The same argument gives $d\mid4$, forcing $d=1$. Thus the incentral triangle has an integer side exactly when its horizontal side is integral, equivalently when $a+b\mid ab$.

## Producing the denominator three

For any positive integer $k$, take $m=9k+1$. Start from a Pythagorean triple to form the unscaled leg, base and altitude

$$X=m^2+1,\qquad Y=4m,\qquad Z=m^2-1.$$

We have $X^2=Z^2+(Y/2)^2$. Scale all three lengths by $D=(X+Y)/3=27k^2+18k+2$. Then

$$x=\frac{XY}{3},\quad y=\frac{YZ}{3},\quad T=\frac{XY^2Z}{18}.$$

Since $Z=9k(9k+2)$ and $Y=4m$, the area $T=8Xm^2k(9k+2)$ is integral. But $XY\equiv2\pmod3$, so the horizontal side has denominator exactly three. By the criterion no side is integral.

Taking $k=1$ gives the opening example. As $k$ increases the areas are unbounded, and the base-to-leg ratio $4m/(m^2+1)$ strictly decreases. This gives infinitely many areas and pairwise nonsimilar reference triangles.

## Verification

Extract the project and run lake update. Then run lake build. IncentralThirds.bisector_coordinates checks the division point and the sum of unit directions. Theorems thirds and integral_iff give the criterion, sample and no_integer_side check the example and family, and shapes and infinitely_many_areas separate shapes and areas.

## Source and scope

Michel Lagneau · 2013-10-25 · [OEIS A227879](https://oeis.org/A227879) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A227/A227879.seq). This answers the [isosceles question in A227879](https://oeis.org/A227879#COMMENTS). Lean uses coordinates. The integer area is that of the incentral triangle. The diagram illustrates the general configuration. This note has not been peer reviewed and makes no claim of priority.
