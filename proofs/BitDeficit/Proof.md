# A unit of deficit for every one-bit

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Read the bits of $m$ as coefficients of a polynomial $P_m$ over the two-element field. Let $v(m)$ be the multiplicity of the root 1, with $v(0)=0$. Karttunen conjectured that $a(n)=n-S(n)$ stays positive at positive indices and takes the value one only at $n=1$, where $S(n)$ sums $v$ from zero through $n$.

## At most one per block

Fix $k>0$ and group integers by the quotient $\lfloor m/2^k\rfloor$. Two numbers in a block agree in all high bits. Their polynomial difference, if nonzero, has degree below $k$. If both polynomials are divisible by $(X+1)^k$, the difference must vanish and the numbers coincide.

The zero polynomial occupies this place in block zero and contributes no positive multiplicity. Hence at most $\lfloor n/2^k\rfloor$ indices from 1 through $n$ satisfy $v(m)\ge k$.

## Sum the multiplicities in layers

Write $s_2(n)$ for the number of one-bits. Each $m$ contributes to exactly $v(m)$ layers. Sum over the layers and apply the binary digit sum identity to get

$$S(n)\le\sum_{k\ge1}\left\lfloor n/2^k\right\rfloor=n-s_2(n),\qquad a(n)\ge s_2(n).$$

Thus the deficit is positive for $n>0$. If it is one, $P_n$ has just one term, so $P_n(1)=1$ and $S(n)=S(n-1)$. The preceding deficit must be zero, forcing $n=1$. The converse follows immediately.

## When iteration stops

Iterate $S$ from any natural number $n$. Each step subtracts at least two while the current value is at least two, and one goes directly to zero. Thus the iteration in [A268708](https://oeis.org/A268708) terminates within $\lceil n/2\rceil$ steps.

## Verification

Extract the project and run lake update. Then run lake build. BitDeficit.uniqueBlock is the block lemma, bound proves the digit sum bound, and positive, onlyOne and stop give the three consequences.

## Source and scope

Antti Karttunen · 2016-02-10 · [OEIS A268672](https://oeis.org/A268672) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A268/A268672.seq). See the [comments on A268672](https://oeis.org/A268672#COMMENTS), the [multiplicity definition](https://oeis.org/A268389) and its [partial sums](https://oeis.org/A268395). The convention at zero matches the entries. This note has not been peer reviewed and makes no claim of priority.
