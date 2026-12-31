# Why does a prime distance between centers divide both equal sides?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Suppose an isosceles triangle has integer sides and a positive integral distance between its incenter and circumcenter. After removing the common factor, both radii have the same reduced denominator, either 1 or 3. A prime distance divides both equal sides. Integrality of the area follows too.

## Two triangles with the same distance

The triangles with sides $(10,10,16)$ and $(40,40,48)$ both have $OI=5$. The first has radii $r=8/3$ and $R=25/3$, the second $r=12$ and $R=25$. The drawings use the same displayed leg length to compare the shapes.

Write $m$ for each equal side, $c$ for the base, $K$ for the area and $d=OI>0$. Heron's formula and the radius identities give

$$(4K)^2=c^2(4m^2-c^2),\qquad r(2m+c)=2K,\qquad 4KR=m^2c.$$

Substitute into Euler's formula $d^2=R(R-2r)$ to eliminate the area and radii.

$$d^2(4m^2-c^2)=m^2(m-c)^2.$$

## Why only three can survive

Set $k=\gcd(m,c,d)$. Divide through by $k$ and write $g$ for the remaining common factor of the two side lengths. Thus

$$m=kgx,\qquad c=kgy,\qquad d=kn,\qquad \gcd(x,y)=\gcd(g,n)=1.$$

Cancellation gives $n^2(4x^2-y^2)=g^2x^2(x-y)^2$, hence $n\mid x|x-y|$. Define $e$ by $ne=x|x-y|$. Then

$$(ge)^2+y^2=4x^2.$$

A prime dividing both $e$ and $x$ would divide $y$. Thus $e$ is coprime to $x$, so $e\mid x-y$. Substituting $y\equiv x\pmod e$ now gives $e\mid 3x^2$. Consequently

$$e\in\{1,3\},\qquad |x-y|=et,\qquad d=kxt$$

for a positive integer $t$.

## Denominators and prime distances

Squares modulo four are zero or one, so $y=2b$, $ge=2h$ and $b^2+h^2=x^2$. Substitution in the original formulas gives

$$eR=kx^2,\qquad er=2kb(x-b),\qquad K=(kg)^2bh.$$

In the primitive case $k=1$ both fractions are reduced. For the first use $\gcd(e,x)=1$. For the second use $4b(x-b)=x^2-(x-2b)^2\equiv x^2\pmod e$.

If $d$ is prime, then $x>b\ge1$ and $d=kxt$ force $d=x$ and $k=t=1$. Thus $d$ divides $m$ and the triangle is automatically primitive. Euler's formula now gives

$$d^2=eR,\qquad r=\frac{R-e}{2},\qquad e\in\{1,3\}.$$

## A square factor in the area

The legs of the right triangle satisfy $12\mid bh$. Squaring $b^2+h^2=x^2$ and using $j^4\equiv j^2\pmod3$ gives $3\mid 2b^2h^2$. For the factor four, an even $x$ forces both legs to be even. For odd $x$, the sum $b+h$ is also odd, so $(b+h)^2-x^2=2bh$ is divisible by eight.

Since $ge=2h$ with $e$ odd, $g$ is even. Therefore

$$K=48\left(\frac{kg}{2}\right)^2\frac{bh}{12}.$$

If $kg/2=1$ then $h=ge/2\le3$ and $2b+1\le x^2-b^2=h^2\le9$. Hence $bh\le12$, forcing $bh=12$ and $K=48$. In every other case $K/48$ contains a nontrivial square factor.

## Verification

Extract the project and run lake update. Then run lake build. TwinRadii.Triangle.equation eliminates the real data from four identities. Theorem classify supplies the parameters. Theorems denominators, primeGap and areaFactor give the denominator, prime distance and area conclusions.

## Source and scope

Bernard Schott · 2022-03-11 · [OEIS A352315](https://oeis.org/A352315) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A352/A352315.seq). We prove the [prime distance observation in A352315](https://oeis.org/A352315#COMMENTS) and the [isosceles assertions of A352314](https://oeis.org/A352314#COMMENTS). The area statement concerns the isosceles part of [A231174](https://oeis.org/A231174). We do not show that every prime distance in [A350379](https://oeis.org/A350379) must come from an isosceles triangle, or that there are infinitely many such primes. This note has not been peer reviewed and makes no claim of priority.
