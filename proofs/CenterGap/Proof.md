# Scalene triangles with an integral distance between centers

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Infinitely many pairwise nonsimilar scalene triangles have integer sides, area, inradius, circumradius and distance between centers. A parabola finds the fourth rational intersection.

## A primitive counterexample

A231174 lists the integer areas of triangles with integer sides and integral distance between the incenter $I$ and circumcenter $O$. The entry suggests that all such triangles are isosceles. Write $K$ for area and order the sides as $b<a<c$.

$$\begin{aligned}(b,a,c)&=(53521950,184212510,203243040),\\s&=220488750,\quad K=4799101687380000,\\(r,R,OI)&=(21765744,104387089,79702817).\end{aligned}$$

These values satisfy Heron's formula, $sr=K$, $4KR=abc$ and Euler's identity $OI^2=R(R-2r)$. The longest side is coprime to $OI$, so $\gcd(a,b,c,OI)=1$. This is the definition of a primitive triple in A352314. This also rules out extending the pattern of radii in the scalene rows of A352314, where both are integer multiples of $\sqrt3/3$.

The diagram uses $A=(0,0)$, $B=(c,0)$ and $C=(25186800,47225250)$. Then $I=(36276240,21765744)$ and the circumcenter $O=(101621520,-23869039)$ lies outside the triangle.

## Reducing the distance to a square

Normalize the semiperimeter to one. Choose rationals $0<v<u<w$ with $uv+vw+wu=1$. These are the tangents of the three half-angles. The following formulas also follow by direct substitution.

$$a=u(v+w),\qquad b=v(u+w),\qquad c=w(u+v).$$

$$K=r=uvw,\qquad 4R=(u+v)(u+w)(v+w).$$

Indeed $1-a=vw$ and cyclically. This gives strict triangle inequalities and makes the square root in Heron's formula exact. Eliminate $w=(1-uv)/(u+v)$ to get

$$\begin{aligned}4(u+v)R&=(1+u^2)(1+v^2),\\4(u+v)(R-2r)&=(1-3uv)^2+(u-v)^2.\end{aligned}$$

It remains to make the product $F(u,v)$ of the right-hand sides a rational square.

## Two points determine the fourth

Fix $u$. The curve $y^2=F(u,v)$ has easy points at $v=0$ and $v=u$. Choose a quadratic $y=G/u^2$ with value $1+u^2$ and slope $-4u$ at zero, and value $(1+u^2)(3u^2-1)$ at $v=u$. This determines

$$G=u^2(1+u^2-4uv)+(u^2+2)(3u^2-1)v^2.$$

On substitution the tangent point contributes a double factor. The other known point contributes a simple factor, leaving a linear equation.

$$\begin{aligned}G^2-u^4F&=-4v^2(u-v)(P-Qv),\\P&=u(u^6-5u^4-u^2+1),\\Q&=5u^2-5u^6-3u^4-1.\end{aligned}$$

Thus $v=P/Q$ works whenever $Q\ne0$. For $G>0$ the distance between centers is $G/(4u^2(u+v))$.

## From one example to infinitely many shapes

At $u=3/5$ we get $v=453/3475$ and $w=8008/6345$. Here $Q>0$, $G>0$ and $0<v<u<w$. Scaling lengths by the semiperimeter given above recovers the opening triangle.

The strict inequalities persist in a rational neighborhood of $3/5$. For each parameter choose a common denominator $D$ for all lengths and the area. Scaling lengths by $D$ scales the area by $D^2$, so all seven quantities become integers.

After sorting the sides we can recover $u=2r/(b+c-a)$ from the triangle. Scaling preserves this ratio and a rational neighborhood contains infinitely many values of $u$. This proves the assertion about shapes.

## Verification

Extract the project and run lake update. Then run lake build. CenterGap.primitiveExample checks the primitive example. Theorems fourthPoint and distance verify the intersection and distance. Theorems infinitelyManyShapes and similarityInvariant establish infinitude and invariance.

## Source and scope

Michel Lagneau · 2013-11-05 · [OEIS A231174](https://oeis.org/A231174) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A231/A231174.seq). We use the [formulas and isosceles observation in A231174](https://oeis.org/A231174#COMMENTS) and [Bernard Schott's convention and table in A352314](https://oeis.org/A352314#COMMENTS). Lean verifies the equations for sides, area, radii and distance as stated in the entries. The coordinates are for illustration. Primitivity is asserted only for the initial example. This note has not been peer reviewed and makes no claim of priority.
