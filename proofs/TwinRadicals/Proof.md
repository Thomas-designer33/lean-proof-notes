# Two radicals from one substitution

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Two generating functions proposed on the same day involve a square root and a power of $3/2$. A linear factor and an index shift connect the two series.

## Start at the central binomial coefficients

Write $c_n=\binom{2n}{n}$. Define three formal series, with $B$ and $S$ using the coefficients of [A001700](https://oeis.org/A001700) and [A002457](https://oeis.org/A002457).

$$C(z)=\sum_{n\ge0}c_nz^n,\quad B(z)=\sum_{n\ge0}\binom{2n+1}{n+1}z^n,\quad S(z)=\sum_{n\ge0}(2n+1)c_nz^n.$$

Successive coefficients obey $(n+1)c_{n+1}=2(2n+1)c_n$. Thus $(1-4z)C'=2C$. The derivative of $(1-4z)C^2$ vanishes and its constant term is one. Pascal's identity and $C'=2S$ now give

$$C(z)=1+2zB(z),\qquad (1-4z)S(z)=C(z).$$

## Combine a shift and a scale

Set $D=1-at$ and $L=1-(a+4b)t$, and substitute $z=bt/D$. For any $f(z)=\sum f_kz^k$, the negative binomial expansion gives

$$[t^n]\frac{f(bt/D)}{D}=\sum_{k=0}^n\binom nk a^{n-k}b^k f_k.$$

Put $P=B(z)/D$ and $Q=S(z)/D$. Since $1-4z=L/D$, our identities reduce to one line

$$1+2btP=C(z)=LQ,\qquad L\,C(z)^2=D.$$

## Two specializations

With $(a,b)=(x,1)$, reversing the summation index gives A171814. Choose the square root with constant coefficient one. Subtracting one then leaves a numerator divisible by $t$.

$$\sum_{n\ge0}t^n\sum_{k=0}^n\binom nk\binom{2(n-k)+1}{n-k+1}x^k=\frac{\sqrt{(1-xt)/(1-(x+4)t)}-1}{2t}.$$

With $(a,b)=(-1,x)$, use $L^3Q^2=D$ and $Q(0)=1$ to obtain the conjecture in [A163945](https://oeis.org/A163945).

$$\sum_{n\ge0}t^n\sum_{k=0}^n(-1)^{n-k}\binom nk\frac{(2k+1)!}{k!^2}x^k=\frac{\sqrt{1+t}}{\bigl(1+(1-4x)t\bigr)^{3/2}}.$$

## Column zero of a separate formula

The [A163945 snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A163/A163945.seq) includes another expression dated 2023. As written, at $k=0$ it gives $n+1$ where the definition gives $(-1)^n$. Squaring gives a number greater than one versus one, disproving that expression for every positive $n$. The correct coefficients appear above.

## Verification

Extract the project and run lake update. Then run lake build. TwinRadicals.coefficient gives the general substitution. Theorems row171814 and row163945 check the rows, radical, radicalCube and unique handle the squares and branches, and correction checks column zero.

## Source and scope

Peter Bala · 2013-11-10 · [OEIS A171814](https://oeis.org/A171814) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A171/A171814.seq). Both generating functions are interpreted formally. The general theorem works in integral domains of characteristic zero, so the parameter itself may be an indeterminate. This note has not been peer reviewed and makes no claim of priority.
