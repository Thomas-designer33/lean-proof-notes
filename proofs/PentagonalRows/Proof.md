# A row of telescoping products

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Mats Granvik's triangle A380385 comes with a proposed formula for every entry and an observation about the row sums. A difference of consecutive finite products proves both.

## One integer square root

Let $R(n)$ denote the sum of row $n$, where $n\ge1$. It is nonzero precisely when $24n+1$ is a perfect square. If $24n+1=s^2$ with $s>0$, put $r=\lfloor(s+1)/6\rfloor$. Then

$$R(n)=(-1)^{r+1}.$$

For $n=7$ we get $24n+1=13^2$, so $R(7)=-1$. The next row sums to zero because $193$ lies between $13^2$ and $14^2$.

## From the recurrence to columns

As in the program specified by the entry, column one is one at $n=1$ and zero elsewhere. Entries with $n<k$ vanish. For $n\ge k\ge2$ the recurrence reads

$$T(n,k)+\sum_{i=1}^{n-1}T(n-i,k)=\sum_{i=1}^{k-1}T(n-i,k-1).$$

The left side is the running column sum. The right side is a window of $k-1$ entries in the preceding column. Subtracting consecutive rows leaves only the entering and departing terms. Taking nonpositive rows to be zero, we get

$$T(n,k)=T(n-1,k-1)-T(n-k,k-1).$$

Starting at $F_1(x)=x$, the column generating functions satisfy $F_k=(x-x^k)F_{k-1}$. Conversely, summing the difference equation from row one recovers the original recurrence. Since only earlier rows occur on the right after solving for $T(n,k)$, the solution is unique.

$$P_b(x)=\prod_{i=1}^b(1-x^i),\qquad F_k(x)=x^kP_{k-1}(x).$$

Taking coefficients gives $T(n,k)=[x^{n-k}]P_{k-1}(x)$ for $n\ge k$. This includes the diagonal because every $P_b$ has constant term one.

## A difference of neighboring products

Moving one column to the right adds a single factor to the finite product. Consequently

$$F_k(x)=P_{k-1}(x)-P_k(x),\qquad \sum_{k=1}^{b}T(n,k)=[x^n](1-P_b(x)).$$

This identity holds at any cutoff $b$. Once $b\ge n$, later factors cannot affect the coefficient of $x^n$. At $b=n$ the constant one contributes nothing in positive degree, giving

$$R(n)=-[x^n]\prod_{i\ge1}(1-x^i)=-\mathrm{A010815}(n).$$

## Where the square test comes from

Euler's pentagonal number theorem expands the product as

$$\prod_{i\ge1}(1-x^i)=\sum_{j\in\mathbb Z}(-1)^j x^{j(3j-1)/2}.$$

The exponents are distinct. Completing the square gives $24n+1=(6j-1)^2$. Conversely, if $24n+1=s^2$, the positive root is divisible by neither two nor three. Thus $s=6r-1$ or $6r+1$, giving $j=r$ or $j=-r$. The two signs agree, and negating the coefficient yields the stated row sum.

## Verification

Extract the project and run lake update. Then run lake build. PentagonalRows.satisfies and unique establish the recurrence and uniqueness. The theorems granvik_entry, partial_row, granvik_row and calculator prove the entry, partial sum, full row and square-root formulas.

## Source and scope

Mats Granvik · 2025-01-23 · [OEIS A380385](https://oeis.org/A380385) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A380/A380385.seq). We follow the author's program, with column one given separately and the recurrence starting at column two. See [A231599](https://oeis.org/A231599) for the finite products and [A010815](https://oeis.org/A010815) for the coefficients. Euler's theorem is taken from [mathlib's formal power series proof](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Combinatorics/Enumerative/Pentagonal/PowerSeries.lean). [Blake Stone](https://github.com/blakestone-x/math/blob/891e33c60ef426418466aa059e1d626a3e953c7b/A380385/README.md) previously proved and formalized both the column and row-sum formulas in Lean. This independent proof also gives a square test for the row sum. This note has not been peer reviewed and makes no claim of priority.
