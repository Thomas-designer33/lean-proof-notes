# Two orientations, three formulas

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A sum of decorated tree counts leads to a convolution, a continued fraction and an integral exponential series. The last assertion admits a strengthening. Every nonconstant coefficient is even.

## Choose the root position first

Use the recursive description of Pilaud and Pons. The row of Table 2 starting with $3,18,144$ allows a unary symbol and two fork orientations. By Corollary 21 the orientations give equal counts, so we merge them and give each fork weight 2. Write $a_n$ for the weighted sum at length $n$, with empty word counted once.

By Proposition 24, a unary root is simply deleted, with $n$ positions available to insert it back. A fork root splits the word into two independent pieces. Thus

$$a_n=n a_{n-1}+2\sum_{k=0}^{n-1}a_k a_{n-1-k},\qquad n\ge1.$$

## One ratio

Write $A=\sum a_nx^n$ and $\theta=x\,d/dx$. The recurrence becomes $A=1+x(A+\theta A+2A^2)$. Introduce two neighboring series

$$[x^n]H=(n+1)(3)_n,\qquad [x^n]G=\binom{n+2}2(3)_n,\qquad (3)_n=\frac{(n+2)!}{2}.$$

Coefficient comparison gives $\theta H=2(G-H)$ and $G-H=x(3G+\theta G)$. Substitution shows that the discrepancy $E=AH-G$ satisfies

$$E=x\bigl((3+2A)E+\theta E\bigr).$$

A lowest nonzero term of $E$ would occur too early for the right side. Hence $A=G/H$.

## Start after the first four levels

In the [continued fraction for permutation lists](https://power-series-lean-notes.sparseridge256.chatgpt.site/ListFraction-en.html) set $z=1$. Here $G=G_2$ and $H=H_1$, so the ratio skips precisely the weights $1,1,2,2$ and gives

$$A=\cfrac{1}{1-\cfrac{3x}{1-\cfrac{3x}{1-\cfrac{4x}{1-\cfrac{4x}{1-\cdots}}}}}.$$

Keeping $d$ levels and closing with 1 gives a denominator with constant term 1 and an error divisible by $x^{d+1}$.

## A square from the logarithmic derivative

The proposed exponential series $B$ satisfies $\theta B=(A(2x)-1)B$. Since $\theta H=2(A-1)H$, both sides below have the same logarithmic derivative and constant term 1.

$$B=\exp\left(\sum_{n\ge1}\frac{a_n(2x)^n}{n}\right),\qquad B^2=H(2x).$$

The linear coefficient on the right is 12, and higher coefficients contain $2^n$. Thus $H(2x)-1$ has coefficients divisible by 4. Put $V=B-1$. In $2V=H(2x)-1-V^2$, each contribution from $V^2$ uses lower positive degrees. Induction gives even integral coefficients throughout $V$.

## Verification

Extract the project and run lake update. Then run lake build. ForkTotals.wellDefined constructs the count. The declarations recurrence, fraction, square and exponential check the recurrence, fraction, square identity and integrality.

## Source and scope

Peter Bala · 2019-12-25 · [OEIS A289428](https://oeis.org/A289428) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A289/A289428.seq). The starting point is the recursive count in Section 2.5 of [Permutrees by Pilaud and Pons](https://arxiv.org/abs/1606.09643). Lean constructs this count and proves the subsequent identities. The combinatorial correspondence with trees is cited from that paper. This note has not been peer reviewed and makes no claim of priority.
