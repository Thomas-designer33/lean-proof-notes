# A fourth-order recurrence by telescoping

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A single quintic in the summation index explains a five-term recurrence. Normalizing five rows of binomial products to the same weight leaves a first difference.

## The recurrence

Let $F(n,k)=\binom{n+k}{k}\binom{n+k}{2k}$. The second factor equals $\binom{n+k}{n-k}$ when $k\le n$, and $F(n,k)=0$ for $k>n$. Write $a_n=\sum_{k=0}^n F(n,k)$. We prove $\sum_{j=0}^4p_j a_{n-j}=0$ for every $n\ge4$, with

$$\begin{aligned}p_0&=45n(n-1),&p_1&=-2(157n-66)(n-1),\\p_2&=12(-3n^2+21n-26),&p_3&=-2(14n+3)(n-2),\\p_4&=-4(2n-5)(n-3).\end{aligned}$$

## One common weight

Fix $n$ and use the following polynomials and weight.

$$\begin{aligned}X_i&=(n+k-i)^2,\qquad Y_i=(n-i)(n-k-i),\\D_j(k)&=\prod_{0\le i<j}Y_i\prod_{j\le i<4}X_i,\qquad G_k=\frac{F(n,k)}{D_0(k)}.\end{aligned}$$

The denominator is positive. Adjacent binomial identities give $F(n-j,k)=D_j(k)G_k$. Put $B(k)=2k^2(2k-1)$ and $A(k)=(n+k-3)^2(n-k)$. The corresponding shift in $k$ gives

$$B(k+1)G_{k+1}=A(k)G_k.$$

## Deriving the quintic

Set $L(k)=\sum_{j=0}^4p_jD_j(k)$ and write $T(R)=A(k)R(k+1)-B(k)R(k)$. The leading term of $T(k^d)$ is $-5k^{d+3}$. Thus we can eliminate the leading term of $L$ successively, starting in degree eight.

More precisely, start with residual $U=L$ and $R=0$. Use the following polynomial division for descending $d$ from five to zero.

$$c=-[k^{d+3}]U/5,\qquad R\gets R+ck^d,\qquad U\gets U-cT(k^d).$$

The residual vanishes identically. The expanded quintic is Paths.R in the source, and Paths.certificate verifies $T(R)=L$ directly. Multiply by $G_k$ and put $H_k=R(k)B(k)G_k$ to obtain

$$\sum_{j=0}^4p_j F(n-j,k)=H_{k+1}-H_k.$$

Sum from zero through $n$. The left side is the desired combination. On the right only $H_{n+1}-H_0$ remains. The first term vanishes because $F(n,n+1)=0$, the second because $B(0)=0$.

## Verification

Extract the project and run lake update. Run lake build. Paths.delta is the termwise difference. Paths.A137644 states the recurrence for the original natural-number binomial sum.

## Source and scope

Paul D. Hanna · R. J. Mathar · 2026-12-11 · [OEIS A137644](https://oeis.org/A137644) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A137/A137644.seq). The recurrence coefficients come from Mathar’s conjecture. Symbolic polynomial elimination produced the quintic. Lean verifies the identity and the boundary terms independently. This note has not been peer reviewed and makes no claim of priority.
