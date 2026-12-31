# Three choices per axis

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The vertices of the $n$-dimensional cross-polytope are $\pm e_1,\ldots,\pm e_n$. Michel Marcus observed that its nonempty proper face triangle doubles another triangle and has row sums $3^n-1$. Both statements follow from signs.

## At most one endpoint per axis

A proper face cannot contain opposite vertices, since their midpoint is the interior point zero. Conversely, choose one signed endpoint from each selected axis. Give a linear functional the corresponding signs as coefficients and zero elsewhere. Among the vertices its maximum of one is attained precisely on the chosen set, which therefore spans a face. The chosen vertices are linearly independent, so $k+1$ give dimension $k$.

$$T(n,k)=\binom{n}{k+1}2^{k+1}.$$

An axis may be unused, positive or negative. Excluding the all-unused choice gives [A024023](https://oeis.org/A024023).

$$\sum_{k=0}^{n-1}T(n,k)=3^n-1.$$

## Reversing a row

In [A115068](https://oeis.org/A115068), position $j$ of row $n$, counting positions from zero, is $\binom nj2^{n-j-1}$. Reversing the row gives row $n-1$ of [A193862](https://oeis.org/A193862), whose rows start at zero. Put $j=n-1-k$.

$$R(n-1,k)=\binom{n}{k+1}2^k,\qquad T(n,k)=2R(n-1,k).$$

The factor of two is exactly the freedom to reverse every sign at once. A nonempty face always differs from its opposite.

## The entire row polynomial

Give each used axis a weight $x$ and start the powers in the reversed row at one. The binomial theorem gives

$$P_n(x)=\sum_{k=0}^{n-1}R(n-1,k)x^{k+1},\qquad 1+2P_n(x)=(1+2x)^n.$$

Applying the identity twice gives the composition law $P_n(P_m(x))=P_{nm}(x)$ recorded by Michael Somos. Here it is verified for nonnegative $m,n$ and integral $x$.

## Verification

Extract the project and run lake update. Then run lake build. SignedFaces.Face models a face by a signed subset of axes. Theorems count, twice and row establish the count and the two observations, while shift and compose prove the polynomial law.

## Source and scope

Felix Fröhlich · 2016-09-24 · [OEIS A276985](https://oeis.org/A276985) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A276/A276985.seq). The [original observations](https://oeis.org/A276985#COMMENTS) date from September 29, 2016. The formalization starts with the standard signed-subset model. The geometric justification is given in the text. Lean verifies the combinatorial counts in this model using the stated formula for A115068. This note has not been peer reviewed and makes no claim of priority.
