# Two neighboring columns remove both denominators

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The entry counts polygon dissections into a square and $n$ hexagons modulo its local half-turn relation. Why is the count a multiple of $n+1$? Take one step in each direction along a single binomial row.

## The left neighbor removes the original denominator

Use the formula in the entry. Put $C=\binom{5n+2}{n}$, $L=\binom{5n+2}{n-1}$ and $R=\binom{5n+2}{n+1}$, with $L=0$ at $n=0$. Then

$$a_n=\frac{n+3}{4n+3}C,\qquad (4n+3)L=nC.$$

Since $n+3=(4n+3)-3n$, the first step gives the integral expression $a_n=C-3L$.

## The right neighbor gives the quotient

The other neighbor satisfies $(n+1)R=(4n+2)C$, so

$$(4n+3)a_n=(n+3)C=(n+1)(5C-R).$$

Now use $4n+3=4(n+1)-1$ to isolate a single copy of $a_n$. This gives

$$a_n=(n+1)(4a_n-5C+R)=(n+1)(R-C-12L).$$

Only three neighboring integers occur in the parentheses. This also gives an explicit quotient without assuming in advance that the original expression is integral.

## Verification

Extract the project and run lake update. Then run lake build. HexagonQuotient.certificate is the division-free identity, exactDivision proves natural division has no remainder, and quotient and conjecture give the quotient and divisibility.

## Source and scope

Frédéric Chapoton · 2024-02-22 · [OEIS A367872](https://oeis.org/A367872) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A367/A367872.seq). The proof starts from the listed binomial count and establishes the divisibility observation in the comments. Deriving that count from dissection classes is outside the scope of this note. This note has not been peer reviewed and makes no claim of priority.
