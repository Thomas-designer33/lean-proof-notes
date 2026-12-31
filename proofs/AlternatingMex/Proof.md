# A diverging error and a convergent ratio

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Shift the alternating sum back two places. What remains is exactly the gap between two successive least unused numbers. This bounds the error from below and explains why it does not affect the limiting ratio.

## Adding two alternating sums

Start with $a_0=1,b_0=2$. Each round picks the least unused positive integer $b_n$ before computing $a_n$. Both entries have the form

$$T_n=\sum_{i=0}^n(-1)^i b_{n-i},\qquad a_n=m a_{n-1}+k b_n+T_n\quad(n\ge1).$$

[A298173](https://oeis.org/A298173) takes $(m,k)=(3,0)$ and [A298741](https://oeis.org/A298741) takes $(2,1)$. We allow any integers $m\ge2,k\ge0$.

The least unused numbers strictly increase. From $T_0=2$ and $T_{n+1}+T_n=b_{n+1}$, induction gives $1\le T_n\le b_n$. Subtracting neighboring identities gives

$$T_{n+2}-T_n=b_{n+2}-b_{n+1}\ge1.$$

Thus $2T_n\ge n+1$. At most $2n+2$ positive integers have been used before $b_{n+1}$ is chosen, so $b_{n+1}\le 2n+3$. Writing $D_n=a_{n+1}-m a_n$ gives

$$\frac{n+2}{2}\le D_n\le(k+1)(2n+3).$$

## A quadratic lower bound suffices

Since $a_{n+1}\ge2a_n$, induction gives $2a_n\ge n^2+2$. The induction step only needs $2(n^2+2)-((n+1)^2+2)=(n-1)^2$. Hence for $n\ge1$,

$$0\le\frac{a_{n+1}}{a_n}-m=\frac{D_n}{a_n}\le\frac{10(k+1)}n.$$

The ratio converges to $m$ while the difference tends to positive infinity. No density assumption on the complementary sequence was used.

## Verification

Extract the project and run lake update. Then run lake build. AlternatingMex.cancel expands the finite sum. Theorems bounds, divergent and ratio prove the two-sided estimate, divergence and ratio limit.

## Source and scope

Clark Kimberling · 2018-05-12 · [OEIS A298173](https://oeis.org/A298173) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A298/A298173.seq). See also the [comments on A298741](https://oeis.org/A298741). The result applies to any sequences satisfying the prescribed initial values and selection rule. This note has not been peer reviewed and makes no claim of priority.
