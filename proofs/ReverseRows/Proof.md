# A bivariate generating function for reversed rows

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Split the positive integers into rows of lengths $1,1,2,2,3,3,\ldots$ and reverse each row. Robert Israel proposed an empirical generating function. Strip off the empty positions at the top of each column and the entries become quadratic in the column index.

## Row peaks and column offsets

Number rows from one and columns from zero. The first $2r$ rows contain $r(r+1)$ entries, so the first value of row $m+1$ is

$$p(m)=(\lfloor m/2\rfloor+1)(\lfloor(m+1)/2\rfloor+1).$$

Column $j$ begins at row $2j+1$. Write a row number as $m+2j+1$. Its entry in this column is

$$p(m+2j)-j=p(m)+j(m+1)+j^2.$$

## Three one-variable series

Let the coefficients of $F,G,H$ at index $m$ be $p(m),m+1,1$ respectively. The difference $p(m+2)-p(m)=m+3$ and the initial terms give

$$(1-x^2)F=G,\qquad (1-x)G=H,\qquad (1-x)H=1.$$

After multiplication by $A=(1+x)(1-x)^3$, the column series with its initial zeros removed becomes $1+j(1-x^2)+j^2(1-x)(1-x^2)$.

## Take three differences along the columns

Restore column $j$ with the factor $x(yx^2)^j$. Set $t=yx^2$. Multiplication by $1-t$ takes a difference, giving

$$(1-t)^3\sum_{j\ge0}(a+bj+cj^2)t^j=a(1-t)^2+bt(1-t)+ct(1+t).$$

Substitution of the three coefficients above gives the generating function of the triangle

$$\frac{x(1-yx^3+y^2x^4-2yx^4-y^2x^5+yx^5+y^2x^7)}{(1+x)(1-x)^3(1-yx^2)^3}.$$

## Verification

Extract the project and run lake update. Then run lake build. ReverseRows.row checks the entry positions, sumQuadratic proves the summation rule, and israel verifies the cleared identity in iterated formal power series over the integers.

## Source and scope

Paul Curtz · 2016-04-11 · [OEIS A271647](https://oeis.org/A271647) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A271/A271647.seq). See Israel’s 2016 empirical expression in the [formula section of A271647](https://oeis.org/A271647#FORMULA). Here $x$ tracks rows and $y$ tracks zero-based columns. This note has not been peer reviewed and makes no claim of priority.
