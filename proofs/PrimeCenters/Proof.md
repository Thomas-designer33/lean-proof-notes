# A prime distance between centers forces equal sides

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Suppose a triangle has integer sides and positive rational area. If the distance between its incenter and circumcenter is prime, two sides must be equal. The key is that the three sines have only two possible reduced denominators.

## Three angles and one prime

The examples in A350379 and A350378 with integer area and prime center distance are all isosceles. For sides $10,10,16$ the distance is $5$. The corresponding heights on the unit semicircle are $3/5,3/5,24/25$. The two denominators are $5$ and $5^2$.

In general let $a,b,c$ be the sides, $p$ the prime center distance, and $r,R$ the inradius and circumradius. Write the incircle diameter $q=2r$ in lowest terms as $F/G$. Use the integers

$$x=b+c-a,\qquad y=c+a-b,\qquad z=a+b-c.$$

These are twice the tangent lengths. Heron's formula and Euler's identity give

$$q^2(x+y+z)=xyz,\qquad p^2=R(R-q).$$

Use the half-angle and sine rules to write the sine of $A$ in lowest terms as $u/H$. The same identity follows algebraically from the area and radius equations.

$$\frac uH=\frac{2qx}{x^2+q^2}=\frac{y+z}{4R}.$$

## The denominator divides the prime square

The first equality gives $u((xG)^2+F^2)=2xFGH$. Reduction modulo $G$ shows $G\mid u$. The cosine is rational too. Thus $H^2-u^2$ is a rational square and, being an integer, is an integer square $v^2$. We have

$$u^2+v^2=H^2,\qquad \gcd(u,H)=\gcd(v,H)=1.$$

Squares modulo four show that $H$ is odd. Inserting $4Ru=(y+z)H$ into Euler's identity gives

$$16Gu^2p^2=G(y+z)^2H^2-4(y+z)HFu.$$

Since $G\mid u$, all factors on the left apart from $p^2$ are coprime to $H$. Thus $H\mid p^2$. If $p=2$, all three denominators would be one, giving three right angles. Hence $p\ge3$.

## When all three angles must be acute

If $G=1$, the positive rational root $R$ of the monic integer equation $R^2-qR-p^2=0$ is integral. Since $R>p$ and $R\mid p^2$, this gives

$$R=p^2,\qquad q=p^2-1,\qquad 4R\le 9q/2.$$

If $x\le q$, put $T=y+z$. Heron's formula gives $yz=q^2+q^2T/x\ge q^2+qT$. On the other hand $T\le4R$, so

$$4q^2\le T(T-4q)\le \tfrac12 qT\le\tfrac94 q^2,$$

This is impossible. Thus $x,y,z$ all exceed $q$, meaning that all three angles are acute. This also excludes denominator one, since $H=1$ would give $u=1$, hence $G=1$ and $x=q$.

## Two sines with a common denominator

Only $p$ and $p^2$ remain, so two angles have the same denominator. Let the corresponding integer legs be $(u,v)$ and $(j,k)$, with common hypotenuse $H$. If $u\ne j$, suppose $u>j$, so $v<k$. Observe that

$$(uk-vj)(uk+vj)=H^2(u^2-j^2).$$

The sum of the factors, $2uk$, is coprime to the prime power $H$. Consequently one factor absorbs all of $H^2$. The first lies strictly between zero and $H^2$, while

$$2(H^2-uk-vj)=(u-k)^2+(v-j)^2\ge0.$$

It follows that $uk+vj=H^2$, forcing $u=k,v=j$. But $G$ divides both $u$ and $j$, hence both coprime legs. Thus $G=1$. All angles are acute, and swapping the legs makes two of them complementary. The third would be right, a contradiction.

Therefore $u=j$. The sine rule gives equal opposite sides.

## Verification

Extract the project and run lake update. Then run lake build. PrimeCenters.isosceles assumes primality, strict triangle inequalities, positive rational area and the Heron and Euler equations. Theorems Frame.sine, Frame.acute and Frame.matching verify the denominator, acuteness and equal-denominator arguments. Lean uses half-angle identities for the final complementary-angle step.

## Source and scope

Michel Lagneau · 2021-12-28 · [OEIS A350379](https://oeis.org/A350379) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A350/A350379.seq). This proves the [isosceles observation in A350379](https://oeis.org/A350379#COMMENTS) and the [same observation in A350378](https://oeis.org/A350378#COMMENTS). Together with the [isosceles case](https://power-series-lean-notes.sparseridge256.chatgpt.site/TwinRadii-en.html) it implies that the prime distance divides both equal sides. We do not prove infinitude of such primes. This note has not been peer reviewed and makes no claim of priority.
