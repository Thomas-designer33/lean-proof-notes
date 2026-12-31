# The extra row in a sum of floored logarithms

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Use every integer from two to $n$ as a base. The sum $L(n)$ of floored logarithms exceeds the number of ordered pairs with $b^e\le n$ and $b,e>1$ by exactly $n-1$. The extra row has exponent one.

## Fix one column

For a nonnegative integer $t$, let $P_t(n)$ consist of ordered pairs with $b\ge2$, $e>t$ and $b^e\le n$. For fixed $b$, the exponents form an integer interval whose upper endpoint is given by a logarithm.

$$|P_t(n)|=\sum_{b=2}^n\max\left(0,\left\lfloor\frac{\log n}{\log b}\right\rfloor-t\right).$$

Setting $t=0$ gives $L(n)$. Every column with $2\le b\le n$ contains exponent one. Removing this point in each column gives $L(n)=|P_1(n)|+n-1$.

## Look only at the new boundary

When the bound increases from $n$ to $n+1$, new points must satisfy equality. The disjoint union therefore gives, for every $n\ge1$,

$$L(n+1)-L(n)=1+\#\{(b,e):b,e>1,\ b^e=n+1\}.$$

Distinct representations contribute separately even when they give the same integer.

## Verification

Extract the project and run lake update. Then run lake build. LogPairs.region specifies the pairs, marcus proves the identity from real logarithms, and jump and increment identify the differences.

## Source and scope

Richard R. Forberg · 2015-02-15 · [OEIS A255165](https://oeis.org/A255165) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A255/A255165.seq). See Michel Marcus's observation in [A255165](https://oeis.org/A255165#FORMULA) and the pair definition in [A089361](https://oeis.org/A089361). The existing sums by Ridouane Oudra and Robert Israel also imply the identity by subtraction. The entries refer to earlier work by Jan Mycielski in 1951. This note has not been peer reviewed and makes no claim of priority.
