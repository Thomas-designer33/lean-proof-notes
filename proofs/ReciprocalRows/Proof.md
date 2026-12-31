# Reciprocal coefficients keep the roots on the circle

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

An antidiagonal of the multiplication table reads $N,2(N-1),3(N-2),\ldots,N$. Invert each entry and use the results as coefficients starting at degree one. Every root except the origin lies on the unit circle.

## The question and a stronger theorem

For $N\ge1$ the polynomial in Peter Bala's question on A003991 is

$$B_N(z)=\sum_{j=1}^N\frac{z^j}{j(N+1-j)}.$$

After removing $z$, the coefficients are positive, symmetric, and nonincreasing from the ends to the middle. We prove that these three properties suffice for every root of a real polynomial $P$ to have modulus one.

## Splitting the row from both ends

Suppose $P$ has $N$ coefficients. Keep the left half and set the right half to zero, halving a central coefficient if present. The resulting list $b_0,\ldots,b_{N-1}$ is nonincreasing. Put $b_N=0$. Adding the reversed list to the original recovers the coefficients of $P$.

Take successive differences $w_k=b_{k-1}-b_k$. They are nonnegative and some weight is positive. Each weight contributes to the first and last $k$ places. Multiplication by $1-z$ leaves just the endpoints of each geometric sum.

$$(1-z)P(z)=\sum_{k=1}^N w_k(1-z^k)(1+z^{N-k}).$$

## A common half-plane

Fix $|z|<1$. Put $u=z^k$ and $v=z^{N-k}$. The product $uv=z^N$ is independent of $k$. Direct expansion gives

$$\begin{aligned}2\operatorname{Re}\!\left((1-u)(1+v)\overline{(1+uv)}\right)&=(1-|u|^2)|1+v|^2\\&\quad +(1-|v|^2)|1-u|^2.\end{aligned}$$

The first term is positive and the second nonnegative, including the endpoint $k=N$ where $v=1$. Multiplying the whole sum by the common factor $\overline{1+z^N}$ gives strictly positive real part. This rules out interior roots.

By symmetry $P(z)=z^{N-1}P(1/z)$. The reciprocal of any exterior root would be interior. Finally $j(N+1-j)$ increases on the first half of the original row, proving the claim.

## Verification

Run lake update after extracting the project. Rim.identity is the positive projection, Rim.decreasing is the general theorem and Rim.A003991 applies to the actual complex polynomial. The code uses $n=N-1$, covering all nonempty rows including a single monomial.

## Source and scope

Peter Bala recorded the conjecture in [OEIS A003991](https://oeis.org/A003991) on December 11, 2026. See the [OEIS Foundation entry snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A003/A003991.seq). This note handles coefficientwise reciprocals. The entry states a separate result for the original rows. The note has not been peer reviewed and makes no claim of priority for the proof or the general theorem.
