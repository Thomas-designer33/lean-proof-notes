# Two odd rulers for a polygonal union

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

How do we index the sorted union of the positive hexagonal and centered nonagonal numbers? Straighten both quadratics first. A single four-step pattern yields all three formulas in the entry.

## Count the common marks once

Index both lists from $j=0$. Replacing $m$ by $\sqrt{8m+1}$ preserves the order.

$$(j+1)(2j+1)\longmapsto4j+3,\qquad 1+\frac{9j(j+1)}2\longmapsto6j+3.$$

The rulers meet every 12 units. Between meetings the first adds two marks, and the second adds one right between them. The merged marks, numbered from 1, therefore satisfy

$$(u_1,u_2,u_3,u_4)=(3,7,9,11),\qquad u_{n+4}=u_n+12,\qquad 8a_n+1=u_n^2.$$

Odd positions land at $3n$, while even ones alternate one unit to either side. Thus $2u_n=6n-((-i)^n+i^n)$. Squaring gives

$$16a_n=-1+(-1)^n-6n\bigl((-i)^n+i^n\bigr)+18n^2,\qquad i^2=-1.$$

## Pair terms two places apart

Translation on the ruler gives $a_{n+4}-a_n=3u_n+18$. The offsets cancel in $u_n+u_{n+2}=6(n+1)$. Put $b_n=a_n+a_{n+2}$. Then

$$b_{n+4}-b_n=18(n+3).$$

Two ordinary differences kill the right side. Expanding gives the proposed recurrence.

$$a_{n+8}=2a_{n+7}-2a_{n+6}+2a_{n+5}-2a_{n+3}+2a_{n+2}-2a_{n+1}+a_n.$$

## The same identity gives the series

Let $B=\sum_{n\ge1}b_n x^{n-1}$ and $A=\sum_{n\ge1}a_n x^n$. Keeping the first block and the two boundary terms gives

$$(1-x^4)B=11+21x+38x^2+60x^3+18x^4\frac{4-3x}{(1-x)^2}.$$

$$x^3B=(1+x^2)A-x-6x^2.$$

Eliminate $B$. The denominator has constant term 1 and is invertible in formal series.

$$A=\frac{x(1+4x+5x^3+6x^4+x^5+x^6)}{(1-x)^3(1+x)(1+x^2)^2}.$$

## Verification

Extract the project and run lake update. Then run lake build. OddRulers.increasing and union verify ordering and equality of the sets. The three formulas are closed, recurrence and generating. Index 0 in Lean denotes term 1 here.

## Source and scope

Colin Barker · 2016-04-28 · [OEIS A272398](https://oeis.org/A272398) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A272/A272398.seq). R. J. Mathar explained the overlap and rationality in the entry on 15 July 2016. This note derives and formalizes the three explicit formulas together. This note has not been peer reviewed and makes no claim of priority.
