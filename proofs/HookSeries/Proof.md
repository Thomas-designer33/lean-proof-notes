# Two binomial transforms in one column

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A098384 records coefficients for counts of ordered factorizations. Marking one repeated factor separately reduces the whole triangle to a series $u$. Column $j$ is exactly $u'(2u)^j$.

## One factor may repeat

Take $n$ distinct ordinary primes and one specified prime of multiplicity $d+1$. Each factor in the ordered list must exceed one. Mark the distinct ordinary labels exponentially by $x$ and the identical copies of the specified prime by $y$. Put $E=e^x$ and $D=2-E$.

One factor can carry a set of ordinary labels and any number of copies of the specified prime, excluding the empty choice. Its series is $E/(1-y)-1$. Taking ordered lists, including the empty list, gives

$$H(x,y)=\frac{1-y}{D-2y},\qquad [y^{d+1}]H=\frac{E}{D^2}\left(\frac2D\right)^d.$$

## Two transforms add two

Set $u=(E-1)/D$. Then $u'=E/D^2$ and $2/D=2+2u$. Put $F_j=u'(2u)^j$ and $T(n,j)=n![x^n]F_j$. The binomial transform takes $aq^j$ to $a(q+1)^d$. Applying it twice gives the factorization column above.

$$[y^{d+1}]H=\sum_{j=0}^d\binom dj 2^{d-j} F_j.$$

The diagonal coefficient is one, so these relations uniquely determine the columns. They vanish in row $n$ for $j>n$ because $u$ has zero constant term. Summing the columns with marker $t$ gives the proposed generating functions

$$F_j=\frac{2^jE(1-E)^j}{(E-2)^{j+2}},\quad \sum_{j\ge0}F_jt^j=\frac{E}{(2-E)(2t+2-(2t+1)E)}.$$

## The three terms of the recurrence

Put $q=2u$. Then $q'=2+3q+q^2$ and $u''=(3+2q)u'$. Differentiating $F_j=u'q^j$ with $F_{-1}=0$ gives

$$F'_j=2jF_{j-1}+3(j+1)F_j+(j+2)F_{j+1}.$$

Extraction of exponential coefficients gives $T(n+1,j)$ on the left. The derivative of $2^ju^{j+1}$ is $(j+1)F_j$. Its coefficients satisfy the initial data and recurrence of [A194649](https://oeis.org/A194649), giving $A194649(n+1,j)=(j+1)T(n,j)$.

## An explicit Stirling formula

Let $w=E-1$, so $u=w/(1-w)$. In powers of $w$, the coefficient of $w^i$ in $u^{j+1}$ is $\binom{i-1}j$. Also $(n+1)![x^{n+1}]w^i=i!S(n+1,i)$ with $S$ a Stirling number of the second kind. The derivative relation now gives

$$T(n,j)=2^j\sum_{i=j+1}^{n+1}\binom i{j+1}(i-1)!\,S(n+1,i).$$

Each coefficient involves only finitely many terms. Lean proves directly that the difference after truncating through $w^m$ is divisible by $w^{m+1}$.

## Verification

Extract the project and run lake update. Then run lake build. HookSeries.listEquation checks the list equation and twice verifies the two transforms. Theorems generatingFunction, recurrence, treeLink and explicitT give the bivariate series, recurrence, link between the triangles and explicit expression.

## Source and scope

Peter Bala · 2012-04-20 · [OEIS A098384](https://oeis.org/A098384) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A098/A098384.seq). The formalization starts with the generating equation for lists. The correspondence with prime factors is explained above. The related [A098348](https://oeis.org/A098348) formula already has a [Vandermonde derivation](https://github.com/lefttosolve2/open-math-agents/issues/322673) and serves as a check. This note focuses on the coefficient triangle A098384. This note has not been peer reviewed and makes no claim of priority.
