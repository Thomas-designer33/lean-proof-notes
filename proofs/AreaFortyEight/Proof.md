# Why is the area always a multiple of 48?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

If a triangle has integer sides, area and distance between incenter and circumcenter, all three sides are even and the area is divisible by 48. This includes scalene triangles. Quadratic reciprocity supplies the last factor of two.

## A triangle attaining the bound

The triangle with sides $10,10,16$ has height $6$, area $48$, inradius $8/3$, circumradius $25/3$ and center distance $5$. The universal divisor is therefore sharp. We must allow three distinct sides.

Write $A,B,C$ for the sides, $K$ for the area, $D$ for the distance and $r,R$ for the radii. Put $q=2r$ and

$$x=B+C-A,\quad y=C+A-B,\quad z=A+B-C.$$

Heron's formula gives $16K^2=(x+y+z)xyz$. First consider three. If $3\nmid K$, the four factors on the right all square to one modulo three. Expanding their product gives $xy+yz+zx\equiv1$, forcing $(x+y+z)^2\equiv2\pmod3$, a contradiction.

## How half-angle tangents control side lengths

Write $q/x=a/b$ in lowest terms. This is the tangent of half the angle opposite $A$. Put $N=a^2+b^2$. The area formula, the sine rule and $D^2=R(R-q)$ give

$$KN=BCab,\qquad AN=4Rab,$$

$$A^2N^2=16D^2a^2b^2+4Axa^2N.$$

If $N$ is odd the last equation forces $A$ even. If $N$ is even then $a,b$ are both odd, $N\equiv2\pmod4$ and the right side is divisible by eight. Again $A$ is even. Cycle the sides.

We need one lemma. If another reduced half-angle tangent $c/d$ has both terms odd and $ab$ is even, then $4\mid ab$.

## A square condition for the lemma

Put $L=c^2+d^2$ and define

$$M=(bd-3ac)^2+(ad-bc)^2=NL-8ac(bd-ac).$$

The relations $q^2(x+y+z)=xyz$ and $8Rq=xy+yz+zx-q^2$ give $8Rq(xy-q^2)=(x^2+q^2)(y^2+q^2)$. Substitute the two tangents and use Euler's identity to get

$$8Rac(bd-ac)=qNL,\qquad NLM=\left(\frac{8Dac(bd-ac)}q\right)^2.$$

An integer that is a rational square is an integer square. Since $c,d$ are odd, $L=2k$ with $k\equiv1\pmod4$.

If $b=2j$ with $j$ odd, then $a$ is odd and $N\equiv5\pmod8$. The formula for $M$ gives $M/2\equiv 5k+4\equiv k\pmod8$. This would make the integer square $NLM/4$ congruent to five modulo eight.

## The last factor of two

It remains to exclude $a\equiv2\pmod4$ with $b$ odd. Put $T=b^2-3a^2\equiv5\pmod8$. Write $k=\delta t^2$ with $\delta$ squarefree, so $\delta\equiv1\pmod4$. Removing $t^2$ gives

$$2\delta NM=Z^2.$$

For a prime $\ell\mid\delta$ we have $\ell\mid NM$. Modulo $\ell$, we have $c^2+d^2=0$ and $c\ne0$, while $M=8ac(ac-bd)$. Thus either $a=0$ or $N=0$, since $ac=bd$ also implies $N=0$. Therefore $T$ is congruent to $b^2$ or $4b^2$, a nonzero square.

Conversely, for any prime $\ell\mid T$ we have $a\ne0$ modulo $\ell$ and

$$N=4a^2,\qquad M=4(ad-bc)^2.$$

When $ad\ne bc$, the equality $2\delta NM=Z^2$ shows that $2\delta$ is a square. When $ad=bc$, use $2\delta t^2=c^2+d^2=4c^2\ne0$ instead, with the same conclusion.

The first calculation gives the Jacobi symbol $(T/\delta)=1$. As $\delta\equiv1\pmod4$, the sign of $T$ does not matter and quadratic reciprocity gives $(\delta/|T|)=1$. Yet $|T|\equiv3$ or $5\pmod8$, so

$$\left(\frac{2\delta}{|T|}\right)=-1.$$

This contradicts the local squares in the second calculation and proves the lemma.

## Back to the area

The three tangents cannot all have odd numerators and denominators. Otherwise write them over a common odd denominator as $U/H,V/H,W/H$. With all four integers odd, $UV+VW+WU=H^2$ gives $(U+V+W)^2\equiv5\pmod8$, which is impossible.

If both parities occur among the numerator-denominator products, choose an even one $ab$. The lemma gives $4\mid ab$, and $N$ is odd. Thus $KN=BCab$ gives $16\mid K$.

If all three products are even, the same equality shows that $K$ is even and gives $16\mid K$ as soon as one side is divisible by four. Otherwise each side is two modulo four. The semiperimeter and its differences from all three sides are then odd, so Heron's formula makes $K$ odd. Combining with the factor three finishes the proof.

## Verification

Extract the project and run lake update. Then run lake build. AreaFortyEight.area is the main theorem. Frame.pair derives the square condition. Theorems reciprocity, evenNumerator and evenDenominator rule out both parity obstructions. Theorems Frame.sixteen and three give the two coprime factors.

## Source and scope

Michel Lagneau · 2013-11-05 · [OEIS A231174](https://oeis.org/A231174) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A231/A231174.seq). This proves the [divisibility by 48 in A231174](https://oeis.org/A231174#COMMENTS). The [scalene counterexamples](https://power-series-lean-notes.sparseridge256.chatgpt.site/CenterGap-en.html) show why symmetry cannot be assumed. We leave open here whether $K/48$ always has a nontrivial square factor for $K>48$. This note has not been peer reviewed and makes no claim of priority.
