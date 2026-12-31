# Why a cyclic perimeter must be even

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Assume integer sides and just a rational area. A congruence modulo four forces the odd sides to occur in pairs, and the area itself is integral.

## Turn the area into a square

A298907 observes zero, two or four odd sides. Write $a,b,c,d$ for the side lengths, $P$ for the perimeter and $A$ for the area. Clear denominators in [Brahmagupta's formula](https://mathworld.wolfram.com/BrahmaguptasFormula.html).

$$(4A)^2=(P-2a)(P-2b)(P-2c)(P-2d).$$

The right side is integral. A rational number whose square is integral is itself integral, so $u=4A$ is an integer.

## Stop at the linear terms

On expansion, every term choosing two or more of the doubled sides vanishes modulo four. Hence

$$u^2\equiv P^4-2P^3(a+b+c+d)=-P^4\pmod4.$$

Squares are zero or one modulo four. An odd perimeter would give three, a contradiction. The perimeter and the number of odd sides are therefore even. Now set $s=P/2$. Since $A^2=(s-a)(s-b)(s-c)(s-d)$ is integral, so is $A$.

## Verification

Extract the project and run lake update. Then run lake build. CyclicArea.perimeter, integral and wojnar prove the perimeter, area and odd-side assertions.

## Source and scope

Gregory Gerard Wojnar · 2018-01-28 · [OEIS A298907](https://oeis.org/A298907) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A298/A298907.seq). The formalization starts from the cited area identity. It does not reprove the geometric formula. No primitivity, ordering or exclusion of rectangles is needed. This note has not been peer reviewed and makes no claim of priority.
