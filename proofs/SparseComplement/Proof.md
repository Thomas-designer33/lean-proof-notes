# Sparse omissions determine the third differences

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Three problems on complementary sequences ask about the limit of consecutive ratios, unbounded gaps and the possible third differences. The key is how close two skipped integers can be.

## Three recurrences together

Increasing sequences $a,b$ partition the positive integers with $a_0=1,a_1=2,b_0=3$. Put $d_n=a_{n+1}-a_n$ and $c_n=d_{n+1}-d_n$. The three equations prescribe respectively

$$c_n=b_n,\qquad c_n=b_{n+2},\qquad c_n=b_{n+1}+b_{n+2}.$$

Since $c_n\ge3$, consecutive terms of $a$ from $a_1$ onwards differ by at least four. Each gap in $b$ skips at most one integer. Two consecutive gaps of size two would leave two terms of $a$ at distance two.

$$1\le b_{n+1}-b_n\le2,\qquad 2\le b_{n+2}-b_n\le3.$$

Thus the first two third differences take only one or two. In the third equation the middle term cancels, leaving only two or three.

## A uniform ratio bound

Summing the bounds $1\le c_{n+1}-c_n\le3$ successively gives

$$\frac{n^2+n+2}{2}\le d_n\le(c_0+3)(n+1)^2,\qquad 6a_n\ge n^3.$$

The gaps therefore tend to infinity. For $n\ge1$ division gives a quantitative proof that the ratios tend to one.

$$0\le\frac{a_{n+1}}{a_n}-1\le\frac{24(c_0+3)}{n}.$$

## Verification

Extract the project and run lake update. Then run lake build. SparseComplement.single and adjacent cover a single term and a sum of adjacent terms with arbitrary fixed shifts. Both limits are formalized.

## Source and scope

Clark Kimberling · 2018-06-02 · [OEIS A305329](https://oeis.org/A305329) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A305/A305329.seq). The entries are A305329, [A305129](https://oeis.org/A305129) and [A305330](https://oeis.org/A305330). The last title and comment disagree. We use the two-term title, consistent with the example $a_2=12$. The single-term comment is covered by single with a different third-difference bound. This note has not been peer reviewed and makes no claim of priority.
