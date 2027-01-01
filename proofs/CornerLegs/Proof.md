# Two short legs explain a residue modulo six

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Take two legs meeting at sixty degrees on a triangular lattice, with $x,y$ points on them and at least three on each. Which totals of interior and boundary points are impossible? Fixing one leg at three or four points proves Sam Rocket Muirhead’s observation modulo six.

## The exact range of two short legs

Using the formula defining A394343, write

$$C(x,y)=\frac{xy+\gcd(x-1,y-1)+1}{2}.$$

Exactly when both counts are odd, the product is odd and the greatest common divisor is even. Otherwise the parities reverse. Thus the quotient is an integer. For $k>5$ we have

$$\big(\exists\,x\in\{3,4\},\ y\ge3,\ C(x,y)=k\big)\quad\Longleftrightarrow\quad k\not\equiv2\pmod6.$$

In particular, any unrepresentable integer above five must be two modulo six. This condition alone does not imply nonrepresentability. The diagram illustrates $C(5,10)=26$.

## Three direct constructions

First let $x=3$. The common divisor is $\gcd(2,y-1)$, giving

$$C(3,2q-1)=3q,\qquad C(3,2q)=3q+1.$$

For $q\ge2$ these cover every target congruent to zero or one modulo three. The remaining odd targets have the form $6q+5$. Taking $x=4$ and $y=3q+2$ gives $\gcd(3,3q+1)=1$, hence

$$C(4,3q+2)=6q+5\qquad(q\ge1).$$

Conversely $C(3,y)$ cannot be two modulo three. For $C(4,y)$ a common divisor of one gives the odd value $2y+1$. A common divisor of three forces $y\equiv1\pmod3$, making $2y+2$ one modulo three. This proves the equivalence.

With one more point on the short leg, $\gcd(4,12t+9)=1$ gives an infinite family

$$C(5,12t+10)=30t+26\equiv2\pmod6\qquad(t\ge0).$$

## An additional exact test

For $k>5$, whenever $2k-3$ is prime, the following holds with $\mathbb P$ denoting the primes.

$$k\in\mathrm{A394343}\quad\Longleftrightarrow\quad k-1\in\mathbb P.$$

Write $p=k-1$ and $d=\gcd(x-1,y-1)$. A representation satisfies $xy+d=2p+1$, and $x,y\ge3$ imply $x,y<p$. Observe that

$$d\mid xy-1=(x-1)y+(y-1),\qquad d\mid2p.$$

If $p$ is prime then $d<p$ forces $d\mid2$. With $d=1$ the equality $xy=2p$ would make one leg at least $p$. Thus $d=2$ and $xy=2p-1$. Conversely, any $x,y\ge3$ with $xy=2p-1$ and $\gcd(x-1,y-1)=2$ give a representation. A prime $2p-1$ rules this out.

If $p$ is composite, write $p=ab$ with $a\ge3$ and $b\ge2$, possible since $p\ge5$. Take $x=a,y=2b$, so $xy=2p$. Now $d$ divides the prime $2p-1$ and is smaller, forcing $d=1$. This gives the desired representation.

## Verification

Extract the project and run lake update. Then run lake build. Theorem CornerLegs.short_iff gives the range of the two short legs, muirhead proves the observation, and long_family supplies infinitely many represented values in the residue class. Theorems prime_first and exact_test give the conditional criteria.

## Source and scope

Sam Rocket Muirhead · 2026-05-31 · [OEIS A394343](https://oeis.org/A394343) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A394/A394343.seq). We prove the [empirical congruence in A394343](https://oeis.org/A394343#COMMENTS) using the point count from the definition. The additional tests have primality hypotheses. A classification of all integers two modulo six is beyond these results. This note has not been peer reviewed and makes no claim of priority.
