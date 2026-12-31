# Why two recurrences have exactly the same limits

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Both entries predict ratio limits starting with $1.33$ and $1.49$. In fact the two main sequences differ by one at every index. A translation of a partition of the positive integers explains why.

## Translating the partition

Use lowercase for [A295069](https://oeis.org/A295069) and uppercase for [A295068](https://oeis.org/A295068). Each pair consists of increasing complementary sequences indexed from zero. The equations are

$$\begin{aligned}a_{n+2}+b_n&=2a_n+n+2,&(a_0,a_1)&=(3,4),\\A_{n+2}+B_{n+1}&=2A_n+n+2,&(A_0,A_1)&=(4,5).\end{aligned}$$

Since $B_0=1$, delete this term and subtract one from every remaining entry in both sequences. They again partition the positive integers and satisfy the first recurrence with its initial values.

We still need uniqueness in the first problem. Complementarity gives $a_2=7,a_3=9,a_4=13$. The [gap lemma of Note 99](https://power-series-lean-notes.sparseridge256.chatgpt.site/TripleScale-en.html) bounds gaps from $a_1$ by at least two. Thus $a_{n+1}\ge2n+4$ and $b_n\le2n+2$. For $i\le n$, the inequality $b_n>n+i+1$ is equivalent to $a_i\le n+i+1$. These comparisons and $n+1\le b_n\le2n+2$ determine $b_n$, then $a_{n+2}$, uniquely.

$$A_n=a_n+1,\qquad B_{n+1}=b_n+1.$$

## A shared pair of normalized limits

For $r=0,1$ put $W_r=\sum_{j\ge0}2^{-j}b_{r+2j}$. The weighted sum of the linear term is $8+2r$. Telescoping along each parity class and noting that the translation adds only $2^{-n}$ gives

$$X_r=\lim_{n\to\infty}\frac{a_{2n+r}}{2^n}=\lim_{n\to\infty}\frac{A_{2n+r}}{2^n}=a_r+\frac{8+2r-W_r}{2}.$$

Use the [remainder estimate of Note 96](https://power-series-lean-notes.sparseridge256.chatgpt.site/RankSeries-en.html#tail) with $J=8,a_J=45$. For $K_i=\max(0,\lceil(a_i-i-r-1)/2\rceil)$ the excess of $W_r$ over $2(r+1)+4+2\sum_{i<8}2^{-K_i}$ lies between zero and $8\cdot2^{-K_8}$. Substitution gives the shared ratio enclosures

$$1.3368<\frac{X_1}{X_0}<1.3369,\qquad 1.4960<\frac{2X_0}{X_1}<1.4961.$$

## Verification

Extract the project and run lake update. Then run lake build. TranslatedLimits.unique, shift and sameLimits prove uniqueness, translation and equality of normalized limits. The two numbered theorems give the ratio enclosures.

## Source and scope

Clark Kimberling · 2017-11-19 · [OEIS A295068](https://oeis.org/A295068) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A295/A295068.seq). See the [A295069 source record](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A295/A295069.seq). The theorems apply to any solutions satisfying the respective specifications. This note has not been peer reviewed and makes no claim of priority.
