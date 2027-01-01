# A factor of two in polygon dissection numbers

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

F. Chapoton noticed two patterns in dissection numbers. One sequence appeared to be divisible by $n+1$. In the other, odd terms seemed to occur at base-four repunits. Both patterns follow from neighboring entries of Pascal's triangle once we put the two formulas in a common family.

## Two observations

For integers $t,n\ge0$ put

$$N=(t+3)n+t,\qquad D=(t+2)n+t+1,\qquad A_t(n)=\binom{N}{n}\frac{n+t+1}{D}.$$

A367872 uses one square and $n$ hexagons, giving $t=2$. A185113 uses one triangle and $n$ pentagons, giving $t=1$. Both entries identify dissections by local half-turns. Starting with their formulas, we prove

$$n+1\mid A_2(n),\qquad A_1(n)\equiv1\pmod2\ \Longleftrightarrow\ \exists k\ge0,\quad n=\frac{4^k-1}{3}.$$

For example, $5=(11)_4$ gives $A_1(5)=8379$ and $A_2(5)=6\cdot4680$. The empty string of digits accounts for $k=0$ and $n=0$.

## Removing the denominator

Take neighbors $B,C$ in one row and the entry $U$ below and to the right of $B$. Set $C=0$ when $n=0$.

$$B=\binom Nn,\qquad C=\binom N{n-1},\qquad U=\binom{N+1}{n+1}.$$

Since $DC=nB$ and $D=(n+t+1)+(t+1)n$, we get

$$A_t(n)=B-(t+1)C.$$

This proves integrality. Lean proves divisibility of the numerator by the denominator to rule out any truncation in natural number division.

## When can we cancel two?

Let $d=t+2$ and write $A=A_t(n)$. Look at the next row, where $(n+1)U=(N+1)B$. Two coefficients fall just short of multiples of $n+1$.

$$D=d(n+1)-1,\qquad N+1=(d+1)(n+1)-2.$$

Double $DA=(n+t+1)B$ and use the next row to eliminate $2B$. This gives

$$2A=(n+1)\bigl(tU+2dA-d(d-1)B\bigr).$$

Thus $n+1$ divides $2A$. It divides $A$ precisely when the expression in parentheses is even. Since $d(d-1)$ is even, only one term matters.

$$n+1\mid A_t(n)\quad\Longleftrightarrow\quad 2\mid t\ \ \text{or}\ \ 2\mid U.$$

Every even parameter works, including $t=2$. For the converse with divisibility required at every index, just take $n=1$, where $A_t(1)=t+2$.

## Only ones in base four

At $t=1$ the neighboring-entry identity makes $A_1(n)$ congruent to $F(n)=\binom{4n+1}{n}$ modulo two. The last two binary digits of $4n+1$ are $01$. Applying Lucas's theorem twice, the units digit always contributes one and the next digit forces a zero in that position of $n$. Thus

$$F(n)\equiv1\pmod2\quad\Longleftrightarrow\quad n\bmod4<2\quad\text{and}\quad\binom n{\lfloor n/4\rfloor}\equiv1\pmod2.$$

When $n=4m>0$, the remaining coefficient is $4\binom{4m-1}{m-1}$, which is even. A positive index giving an odd term must therefore end in a one. When $n=4m+1$, the remaining coefficient is exactly $F(m)$.

$$F(4m+1)\equiv F(m)\pmod2,\qquad F(0)=1.$$

Removing a final one shortens the problem by one digit. Conversely, starting at zero and appending ones preserves oddness. After $k$ steps we have $3n+1=4^k$, giving exactly the indices in A002450.

## Verification

Extract the project and run lake update. Then run lake build. The two specializations are square_hexagons and triangle_pentagons. The pointwise and universal criteria are divides_iff and always_divides_iff.

## Source and scope

F. Chapoton · 2024-02-22 · [OEIS A367872](https://oeis.org/A367872) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A367/A367872.seq). See also F. Chapoton’s comment of March 8, 2020 in [A185113](https://oeis.org/A185113) and the indices in [A002450](https://oeis.org/A002450). We prove arithmetic properties of the two stated binomial formulas. The enumeration of dissection classes under local half-turns is outside the scope of this proof. This note has not been peer reviewed and makes no claim of priority.
