# The missing orthic area 83160

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Joining the three altitude feet gives the orthic triangle. The entry lists positive integer orthic areas arising from integer-sided triangles. Its consecutive entries 74088 and 96768 miss 83160. The same coordinate method also gives integral orthic area with exactly two nonintegral orthic sides.

## Start with two right triangles

Join two right triangles of height twelve and bases five and nine along their shared altitude. The sides are thirteen, fifteen and fourteen. Scale by 65. The original sides become 845, 975 and 910, while the orthic sides are 375, 507 and 462. Both triangles are scalene. The latter has semiperimeter 672, so Heron’s formula gives

$$\sqrt{672\cdot297\cdot165\cdot210}=83160.$$

## Locating the feet directly

Take $A=(0,0),B=(x+y,0),C=(x,h)$ with $x,y,h>0$ and $h^2>xy$. Write $a=AC,b=BC,c=AB$. Project $C,B,A$ onto the opposite sides to get $D,E,F$ respectively.

$$D=(x,0),\qquad E=\frac{cx}{a^2}(x,h),\qquad F=\frac{ch}{b^2}(h,y).$$

The dot products verify perpendicularity. All three projection parameters lie strictly between zero and one. Distances and a determinant give

$$DE=\frac{xb}{a},\qquad DF=\frac{ya}{b},\qquad EF=\frac{c(h^2-xy)}{ab},\qquad [DEF]=\frac{chxy(h^2-xy)}{a^2b^2}.$$

## The area loses a denominator that the sides keep

For any positive integer $k$, use the Pythagorean identity $d^2+r^2=e^2$ to build a second family.

$$d=625k^2-1,\qquad r=50k,\qquad e=625k^2+1,\qquad f=3d+4r,\quad g=4d-3r.$$

$$(x,y,h)=(3de,4re,4de),\qquad (a,b,c)=(5de,4e^2,fe).$$

On substitution the factor $r$ cancels a denominator of 25 in the area, giving

$$(DE,DF,EF)=\left(\frac{12e^2}{5},5dr,\frac{fg}{5}\right),\qquad [DEF]=24kdfg.$$

Since $d>12r$ we have $c<b<a$ and $DF<DE<EF$. Modulo five, $d,r,e$ reduce to $-1,0,1$ respectively. Thus both $12e^2$ and $fg$ leave remainder two. Two denominators of five remain. The area exceeds $k$, so the counterexamples are unbounded.

## A whole family missing from the generating function

Colin Barker’s empirical generating function has a restriction. Put $\delta_n=1$ for $n\equiv1\pmod6$, $\delta_n=-1$ for $n\equiv5\pmod6$, and zero otherwise. Its coefficient at index $n$ is exactly

$$168(2n+\delta_n)^2=168\left(4n^2+(4n+1)\mathbf1_{n\equiv1\ (6)}+(1-4n)\mathbf1_{n\equiv5\ (6)}\right).$$

To check this, multiplying the series of squares by $(1-X)^3$ gives $X+X^2$. For a linear function supported on one residue class, multiplying by $1-X^6$ takes a difference of stride six. Combining the terms gives the entry’s rational function. Lean checks the cleared identity in integer formal power series.

Scale the first triangle by a further positive integer $t$. Its orthic area is $83160t^2=168\cdot495t^2$. Since $495=5\cdot99$, the exponent of five is odd. Equivalently, $z^2=495t^2$ forces five to divide $z$ and then $t$, giving infinite descent. Thus the entire family is absent, regardless of how the list is ordered.

## Verification

Extract the project and run lake update. Then run lake build. Orthic.construct derives the lengths and area from altitude feet. Theorems missing and unbounded give the counterexamples. Theorems forcedSquare, excluded and incomplete establish the omissions. The opening Heron calculation is a hand check. Lean uses the coordinate determinant.

## Source and scope

Michel Lagneau · 2013-10-18 · [OEIS A230402](https://oeis.org/A230402) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A230/A230402.seq). We use the [geometric definition and observations](https://oeis.org/A230402#COMMENTS) and the [empirical generating function](https://oeis.org/A230402#FORMULA). All examples are acute, with feet in the interiors of the sides. We do not identify the first omission or give a complete list. This note has not been peer reviewed and makes no claim of priority.
