# Two orders of choice recover a Pascal row

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Fix $n\ge 1$. Each column is a product of two varying binomial coefficients. Hidden inside is the common factor $D_n=\binom{2n-1}{n}$ independent of the column $k$. Removing it leaves precisely row $n$ of Pascal's triangle.

## Which color comes first?

Choose $k$ red and $n-k$ blue elements from $a+n$ elements. Pick the blue elements first, then the red ones from the remaining $a+k$. Alternatively choose all $n$ colored elements first and then the red ones. Thus

$$\binom{a+k}{k}\binom{a+n}{n-k}=\binom{a+n}{n}\binom nk.$$

Set $a=n-1$ to obtain the proposed $T(n,k)=D_n\binom nk$. The zeroth row has the convention $D_0=T(0,0)=1$. With weights $x,y$ for the two colors, the row polynomial is $D_n(x+y)^n$.

## Marking both colors

Now mark $i$ red and $j$ blue elements, with $i+j\le n$. Pick and color the marked groups first. The remaining $m=n-i-j$ can be colored freely. Grouping by the number $e$ of unmarked red elements gives

$$\sum_{e=0}^m T(n,i+e)\binom{i+e}{i}\binom{n-i-e}{j} x^e y^{m-e}=D_n\binom ni\binom{n-i}j(x+y)^m.$$

Taking $x=y=1$ replaces the final factor by $2^m$ and counts all choices of the two marked groups.

## Verification

Extract the project and run lake update. Then run lake build. MarkedRow.nested is the order-of-choice identity, marcus includes row zero, marked proves the weighted formula over any commutative semiring, and moment counts markings.

## Source and scope

Vladimir Kruchinin · 2015-06-10 · [OEIS A258758](https://oeis.org/A258758) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A258/A258758.seq). See Michel Marcus's observation at [A258758](https://oeis.org/A258758#FORMULA). The common factor uses the existing binomial representation in [A088218](https://oeis.org/A088218). The proof uses the classical nested-choice identity and takes the tree interpretation as background. This note has not been peer reviewed and makes no claim of priority.
