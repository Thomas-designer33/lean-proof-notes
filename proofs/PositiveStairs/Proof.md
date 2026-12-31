# Add two rows and the signs disappear

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

These row sums use absolute coefficients. An extra index reveals the signs of the coefficients. Adding neighboring rows then gives a second-order recurrence.

## Why substitute minus one?

Put $c_n=\binom{3n}{n}/(2n+1)$. Lang’s [A062746](https://oeis.org/A062746) gives the row polynomials of the staircase by

$$P_0=1,\qquad P_{n-1}-xP_n=c_n(1-x)^{2n+1}\quad(n\ge 1).$$

The number in question is $a_n=\sum_j |[x^j]P_n|$. Once $P_n(-x)$ has nonnegative coefficients, taking $x=1$ gives $a_n=P_n(-1)$.

## Add an index to each row

Set $F_{-1,k}=1$ and $F_{n,0}=0$ for $n\ge0$. Define successively

$$F_{n,k+1}=(1-x)F_{n,k}+F_{n-1,k+3}.$$

Replacing $x$ by $-x$ leaves multiplication by $1+x$ and addition. Both preserve nonnegativity. To identify $F_{n,1}$, consider the difference $F_{n-1,k}-xF_{n,k}$. It obeys the same recursion and is exactly

$$R_{k,n}(1-x)^{2n+k},\qquad R_{k,n}=\frac{k(3n+k-1)!}{n!\,(2n+k)!}\quad(n\ge1),$$

Here $R_{k,0}=1$. On the boundary $n=0$ the difference is $(1-x)^k$, and on $k=0,n>0$ it vanishes. The rest follows by induction from the factorial identity

$$R_{k+1,n}=R_{k,n}+R_{k+3,n-1}\quad(n\ge1).$$

Take $k=1$. Since $R_{1,n}=c_n$ and $F_{0,1}=1$, uniqueness gives $P_n=F_{n,1}$. This justifies the absolute values.

## A single ratio

At $x=-1$ the original relation becomes $a_n+a_{n-1}=2\cdot4^n c_n$. Taking the ratio for successive indices cancels the factorials.

$$n(2n+1)(a_n+a_{n-1})=6(3n-1)(3n-2)(a_{n-1}+a_{n-2}).$$

Collecting the middle terms proves Bala’s conjecture, with $a_0=1$ and $a_1=7$.

$$\boxed{n(2n+1)a_n=(4n-3)(13n-4)a_{n-1}+6(3n-1)(3n-2)a_{n-2}\quad(n\ge2).}$$

## Verification

Extract the project and run lake update. Then run lake build. Staircase.row_spec and Staircase.unique verify the row equation and uniqueness. Staircase.unsigned handles absolute values. Staircase.start and Staircase.bala verify the initial conditions and the recurrence.

## Source and scope

Wolfdieter Lang · 2001-07-12 · Peter Bala · 2020-03-25 · [OEIS A062747](https://oeis.org/A062747) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A062/A062747.seq). [A001764](https://oeis.org/A001764) gives the ternary tree numbers. This proves the second-order recurrence in A062747, including the sign property needed to pass from the row polynomials to absolute sums. This note has not been peer reviewed and makes no claim of priority.
