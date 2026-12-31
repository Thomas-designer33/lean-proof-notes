# A binomial sum collapses at the boundary

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Adjacent rows cancel except for three boundary terms. They give the recurrence and a link to the staircase polynomials.

## Adjacent rows

Write $b_{n,j}=\binom{n+j-1}{j}2^j$, with $b_{0,0}=1$, and $a_n=\sum_{j=0}^{2n}b_{n,j}$. Pascal’s identity gives $b_{n+1,j+1}=b_{n,j+1}+2b_{n+1,j}$. Adding both rows up to the same index $m$ yields

$$\sum_{j=0}^m(b_{n+1,j}+b_{n,j})=2b_{n+1,m}.$$

Take $m=2n$ and restore the two extra entries in the next row. Put $p(n)=7n^2+8n+2$, $c_n=\binom{3n}{n}/(2n+1)$ and $q_n=4^n c_n$. Evaluating just the three boundary terms gives

$$\boxed{(n+1)(a_{n+1}+a_n)=4p(n)q_n.}$$

## Where the third order comes from

Combining the boxed identity with the factorial ratio of $q_n$ gives the following equation for $m\ge2$.

$$\begin{aligned}D_m={}&m(2m-1)p(m-2)(a_m+a_{m-1})\\&-6(3m-5)(3m-4)p(m-1)(a_{m-1}+a_{m-2})=0.\end{aligned}$$

This is Kotesovec’s second-order relation. Write $T_m$ for the left side minus the right side of the conjectured third-order relation in the entry. Its large coefficients come from two neighboring copies.

$$\begin{aligned}p(m-2)T_m={}&(m-1)(3098m-6455)D_m\\&-6(m-3)(991m-724)D_{m-1}.\end{aligned}$$

The factor on the left is positive for $m\ge3$. Thus $T_m=0$. The Lean statement gives every expanded coefficient.

## Two generating functions

Put $A=\sum a_n x^n$ and $B=\sum q_n x^n$. Use the numbers $R_{k,n}$ from the [staircase note](https://power-series-lean-notes.sparseridge256.chatgpt.site/PositiveStairs-en.html). For $U_k=\sum 4^n R_{k,n} x^n$ we have $U_0=1,\ U_1=B$ and $U_{k+1}=U_k+4xU_{k+3}$.

The difference $U_{k+1}-BU_k$ satisfies the same recursion and vanishes at $k=0$. Induct on degree and then on $k$ to see it vanishes throughout. Thus $U_k=B^k$ and in particular

$$B=1+4xB^3,\qquad [x^n]B^2=\frac{3n+1}{n+1}q_n.$$

The boxed identity now sums coefficient by coefficient. Differentiate the cubic and eliminate $B^3$ to simplify.

$$\begin{aligned}(1+x)A &=1+2x(14xB'+5B-B^2),\\ (3-2B)B'&=4B^4,\\ A&=\frac{1}{1+x}+\frac{2xB'}{2B-1}.\end{aligned}$$

The entry writes $B=f(4x)$, so $2xB'=8xf'(4x)$. Finally let $G$ be the ordinary generating function of A062747. Adjacent staircase rows give $(1+x)G=2B-1$. Hence $A-1=xG'/G$, and $G(0)=1$ determines

$$\boxed{G(x)=\exp\!\left(\sum_{n\ge1}\frac{a_n}{n}x^n\right).}$$

## Verification

Extract the project and run lake update. Then run lake build. The project includes PositiveStairs. ThirdColumn.bala verifies the third-order recurrence. ThirdColumn.generating clears the generating function denominators. ThirdColumn.exponential verifies the formal exponential substitution.

## Source and scope

Peter Bala · 2020-03-27 · [OEIS A333561](https://oeis.org/A333561) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A333/A333561.seq). The targets here are the recurrence and the two generating function assertions. The [public congruence formalization](https://lefttosolve.com/p/oeis-a333561) addresses a separate assertion about the same sequence. This note has not been peer reviewed and makes no claim of priority.
