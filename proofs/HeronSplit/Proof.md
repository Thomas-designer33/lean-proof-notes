# When the integer area of a cyclic quadrilateral is divisible by six

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A cyclic quadrilateral has integer side lengths, integer area $S$, and rational circumradius. Albert Lau observed that $6\mid S$. Cutting along a diagonal introduces a possible denominator. We prove that it avoids both two and three, and dispense with the primitivity assumption.

## Four times a triangle’s area

For integers $x,y,t,r$ satisfying the following Heron identity, $24\mid r$. Here $r$ represents four times the triangle’s area.

$$r^2+(x^2+y^2-t^2)^2=(2xy)^2.$$

Modulo four, both squared quantities on the left have even bases, so $x+y+t=2s$. Heron’s formula gives $r^2=16s(s-x)(s-y)(s-t)$. Write $r=4h$. If $h$ were odd, the four factors after removing 16 would all be odd, making every side even. Halving the sides in the sum of squares then forces $h$ even, a contradiction.

Modulo three, use $v^4=v^2$ to transform the same identity into

$$r^2+1=(x^2+y^2+t^2-1)^2.$$

If $3\nmid r$, the right side would equal two, which is not a square modulo three. Together the two arguments give $24\mid r$.

## The denominator avoids two and three

Write the successive sides as $a,b,c,d$, set $P=ab+cd,\ Q=ac+bd,\ R=ad+bc$, and denote the circumradius by $\rho$. The circumradius identity gives a reduced fraction for the diagonal separating $(a,b)$ from $(c,d)$

$$\frac{t}{u}=\frac{4S\rho}{P},\qquad t^2P=u^2QR.$$

After scaling by $u$, the two quadruple areas are $r_1=4u^2Sab/P$ and $r_2=4u^2Scd/P$. Substituting the diagonal equation and Brahmagupta’s area identity makes their squares the Heron expressions for integral sides. A rational number whose square is integral is itself integral.

If either prime $p=2,3$ divides $u$, it also divides $r_1$. In the triangle identity take $x=ua,y=ub$ and reduce modulo $p$. This gives $t^4\equiv0$, contradicting the reduced fraction. Thus

$$24\mid r_1+r_2=4u^2 S,\qquad \gcd(u,6)=1,\qquad 6\mid S.$$

## Verification

Extract the project and run lake update. Then run lake build. HeronSplit.triangle, denominator and splitTriangle verify the triangle lemma, denominator restriction and area decomposition. Theorems diagonal and lau use the rational diagonal and rational radius hypotheses respectively.

## Source and scope

Albert Lau · 2016-05-28 · [OEIS A273691](https://oeis.org/A273691) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A273/A273691.seq). [Entry A273691](https://oeis.org/A273691#COMMENTS) lists the area, radius and diagonal formulas. Lean proves the arithmetic conclusion starting from these algebraic identities. See [Cyclic Quadrilateral](https://mathworld.wolfram.com/CyclicQuadrilateral.html) for geometric context. This note has not been peer reviewed and makes no claim of priority.
