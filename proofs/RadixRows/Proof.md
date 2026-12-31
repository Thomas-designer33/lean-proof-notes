# Every column is stable from its first appearance

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Write $c^{w_2(n)-1}$ for $n\ge 1$ in rows of lengths $1,2,4,8,\ldots$, where $w_b$ denotes the base-$b$ digit sum. Both observations on column convergence for $c=5$ and $6$ follow from a stronger statement for every $c$.

## The leading digit

With zero-based indices, column $j$ of row $m$ corresponds to $2^m+j$ with $j<2^m$. This prefixes a one to the $m$-bit expansion of $j$ padded with zeros. Every column is therefore constant from its first appearance.

$$c^{w_2(2^m+j)-1}=c^{w_2(j)}.$$

## A complete row at any radix

For any $b\ge 2$, concatenating a high block $t$ with a low block $j<b^m$ introduces no carry, so their digit sums add. Summing the choices at each position independently gives this finite product over any commutative semiring.

$$\sum_{j=0}^{b^m-1}c^{w_b(j)}x^j=\prod_{i=0}^{m-1}\left(\sum_{k=0}^{b-1}(cx^{b^i})^k\right).$$

## All power sums of a row

In base two put $x=1$ and replace $c$ by $c^r$. For the original row entries $R_{m,j}$ this gives their power sum for every nonnegative integer exponent. In particular the ordinary row sums of the two sequences are $6^m$ and $7^m$.

$$\sum_{j=0}^{2^m-1}R_{m,j}^{\,r}=(1+c^r)^m.$$

## Verification

Extract the project and run lake update. Then run lake build. RadixRows.separate proves concatenation, stable proves exact stability, and product and moments establish the finite product and power sums.

## Source and scope

Omar E. Pol · 2015-03-19 · [OEIS A256135](https://oeis.org/A256135) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A256/A256135.seq). See [A256135](https://oeis.org/A256135#COMMENTS) and [A256136](https://oeis.org/A256136#COMMENTS) for the observations on [A151780](https://oeis.org/A151780) and [A151784](https://oeis.org/A151784). Ilya Gutkovskiy already gave the corresponding binary infinite products. This note has not been peer reviewed and makes no claim of priority.
