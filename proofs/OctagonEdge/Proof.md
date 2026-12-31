# A sum of three consecutive octagonal numbers

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Set $O(x)=3x^2-2x$. If $O(x)+O(x+1)+O(x+2)=O(y)$, Colin Barker observed that the nonnegative indices $x,y$ seem to end in 8 and 3. Every solution satisfies $x\equiv38\pmod{40}$ and $y\equiv3\pmod{480}$, and both moduli are optimal.

## Reduce the norm to one

Completing squares gives $(3y-1)^2-3(3x+2)^2=16$. If two squares sum to zero modulo four, both numbers are even. Applying this twice yields

$$3y-1=4u,\qquad 3x+2=4v,\qquad u^2-3v^2=1.$$

For $v>0$ we have $v<u\le2v$ and $3v\le2u$. Thus $(2u-3v,2v-u)$ is another nonnegative solution with smaller second coordinate. Descent ends at $(1,0)$. Reversing it amounts to multiplying by $2+\sqrt3$.

## Why every sixth step works

Write $u_n+v_n\sqrt3=(2+\sqrt3)^n$. The recurrence gives $u_n\equiv(-1)^n$ and $v_n\equiv-nu_n\pmod3$. The original indices require both coordinates to be two modulo three. Equivalently $n$ is odd and two modulo three, so $n=6j+5$.

Starting at $(278,483)$, multiply by $(2+\sqrt3)^6=1351+780\sqrt3$ and return to the original coordinates. The resulting iteration gives exactly all solutions

$$x'=1351x+780y+640,\qquad y'=2340x+1351y+1110.$$

## Both moduli are sharp

Substitution shows that the step preserves $x\equiv38\pmod{40}$ and $y\equiv3\pmod{480}$. Conversely, a modulus giving a fixed residue for a coordinate must divide its first two differences from the initial value. Their greatest common divisors are exactly these moduli.

$$\gcd(752680,2034493760)=40,\quad\gcd(1303680,3523846560)=480.$$

## Verification

Extract the project and run lake update. Then run lake build. OctagonEdge.classify proves descent and the index constraint. Theorem allSolutions gives the equivalence, while digits and optimal give the final digits and sharp moduli.

## Source and scope

Colin Barker · 2014-12-06 · [OEIS A251624](https://oeis.org/A251624) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A251/A251624.seq). See [A251624](https://oeis.org/A251624) and [A251625](https://oeis.org/A251625) for the two observations and Barker’s closed forms. Completeness of the parametrization is proved from the octagonal identity. This note has not been peer reviewed and makes no claim of priority.
