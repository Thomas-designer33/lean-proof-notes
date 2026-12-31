# Falling factorials truncate the diagonal

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Peter Bala's sequence has exponential generating function $(1-x^3)^{-(1+1/x+1/x^2)}$. For $n\ge 2$ its $n$th term has remainder one modulo $n(n-1)$. We can determine its residue even after multiplying the modulus by another factor of $n-2$.

## Reindex one coefficient

Use the product sum listed in the entry and put $P_m(x)=\prod_{j=1}^m(1+x+jx^2)$. In the binomial expansion, multiplying each rising factor by $x^3$ gives $x(1+x+jx^2)$, yielding

$$\sum_{n\ge0}a_n\frac{x^n}{n!}=\sum_{m\ge0}\frac{x^m}{m!}P_m(x).$$

Extract the coefficient of $x^n$, multiply by $n!$, and set $k=n-m$. Writing $(n)_k=n(n-1)\cdots(n-k+1)$ for a falling factorial gives

$$a_n=\sum_{k=0}^n(n)_k[x^k]P_{n-k}(x).$$

## Why only two terms survive

For $k\ge r$, the factor $(n)_r$ divides $(n)_k$. Modulo $(n)_r$ only the first $r$ coefficients matter. This works for any family of polynomials with nonnegative integer coefficients.

The product has constant term one and linear coefficient $m$. Setting $r=2$ leaves $1+n(n-1)$, congruent to one.

## Keep one more layer

A quadratic term uses either two linear factors or one quadratic factor. Its coefficient is $\binom m2+\sum_{j=1}^m j=m^2$. The third contribution $n(n-1)(n-2)^2$ still vanishes, giving for all $n\ge3$

$$a_n\equiv 1+n(n-1)\pmod{n(n-1)(n-2)}.$$

## Verification

Extract the project and run lake update. Then run lake build. FactorialLayers.egf checks rational coefficients in the product sum, truncate proves the general rule, and bala and stronger give the two congruences.

## Source and scope

Peter Bala · 2014-09-01 · [OEIS A246689](https://oeis.org/A246689) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A246/A246689.seq). Source [A246689](https://oeis.org/A246689#FORMULA). Lean starts from the product sum given there. The introductory binomial expansion from the power expression is explained in the text only. This note has not been peer reviewed and makes no claim of priority.
