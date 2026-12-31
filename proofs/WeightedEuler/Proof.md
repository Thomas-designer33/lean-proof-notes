# Where does the factor one-half come from?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Moving the first index in a product from one to zero supplies a single factor. A weight makes the relationship between the two series explicit.

## Read the denominator as a product

Write $b=1+x$ and $Q_n=\prod_{j=1}^n(b^j-x^j)$. Bala’s conjecture is

$$\prod_{j\ge1}\left(1+\frac{x^j}{b^j}\right)=\frac12\sum_{n\ge0}\frac{x^{n(n-1)/2}b^n}{Q_n}.$$

Weight each fraction in the product by $z$. On putting $u_n=x^{n(n+1)/2}/Q_n$ we obtain the split

$$\frac{x^{n(n-1)/2}b^n}{Q_n}=u_{n-1}+u_n\qquad(n\ge1).$$

Indeed $b^n=(b^n-x^n)+x^n$. The first part cancels the last denominator and the second completes a triangular exponent. Including the constant term gives

$$\sum_{n\ge0}z^n\frac{x^{n(n-1)/2}b^n}{Q_n}=(1+z)\sum_{n\ge0}z^n u_n.$$

## The Euler product

Put $q=x/b$. Then $u_n=q^{n(n+1)/2}/\prod_{j=1}^n(1-q^j)$. For $U(z)=\sum z^nu_n$, Euler’s expansion follows from the single step

$$U(z)=(1+zq)U(zq)=\prod_{j\ge1}(1+zq^j).$$

Compare coefficients of $z^n$ for the first equality. Now $z=1$ turns $1+z$ into $2$. The argument works for every formal series $b$ with constant term one.

## Verification

Extract the project and run lake update. Then run lake build. The project includes the finite Euler identity from EulerNeighbors. WeightedEuler.transform proves the weighted version. WeightedEuler.bala proves the original coefficient equality with the factor two cleared.

## Source and scope

Ilya Gutkovskiy · 2018-10-16 · Peter Bala · 2020-12-22 · [OEIS A320591](https://oeis.org/A320591) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A320/A320591.seq). This is an application of the classical Euler product expansion. The formalization allows weights and arbitrary denominators with constant term one, reusing the preceding Euler product lemma. This note has not been peer reviewed and makes no claim of priority.
