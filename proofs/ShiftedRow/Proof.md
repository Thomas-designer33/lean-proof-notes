# Raise the top index to telescope six binomial rows

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Dividing consecutive rows can fail where a binomial coefficient vanishes. Raising the top index by five allows one quadratic in the summation index to work on the entire interval.

## A six-term relation

Use zero for binomial coefficients outside their natural support. Put

$$F(n,k)=\binom{2k+2}{k}\binom{2k+2}{n-k},\qquad a_n=\sum_{k=0}^n F(n,k).$$

Mathar conjectured that $\sum_{j=0}^5p_j a_{n-j}=0$ for $n\ge5$, where

$$\begin{aligned}p_0&=-(n+2)(73n-24),\\p_1&=2(70n^2+184n+211),\\p_2&=1113n^2+126n+604,\\p_3&=4(456n^2-525n+122),\\p_4&=4(310n^2-696n+291),\\p_5&=2(79n-63)(2n-5).\end{aligned}$$

## Only positive denominators

Use the weight $G_k$ and polynomials $D_j$ below.

$$G_k=\frac{\binom{2k+2}{k}\binom{2k+7}{n-k}}{\prod_{i=3}^7(2k+i)},\qquad D_j=\prod_{i=0}^{j-1}(n-k-i)\prod_{i=j}^{4}(3k+3+i-n).$$

Raise the upper index using $m\binom{m-1}{s-1}=s\binom ms$ and $m\binom{m-1}s=(m-s)\binom ms$. This gives $F(n-j,k)=D_jG_k$. The same identities yield

$$\begin{aligned}(k+1)B(k+1)G_{k+1}&=(k+2)A(k)G_k,\\ A(k)&=4(2k+3)^2(k+2)(n-k),\\ B(k)&=(k+2)\prod_{i=5}^7(3k+i-n).\end{aligned}$$

## A quadratic and two endpoints

Comparing powers of $k$ gives the following $R$. Direct expansion verifies the identity.

$$\begin{aligned}R(k)={}&2(140n^2+517n+90)k^2\\&+2(6n^3+86n^2+697n-30)k\\&+12(n-4)(n-3)(n-2),\\(k+1)\sum_{j=0}^5p_jD_j={}&A(k)R(k+1)-B(k)R(k).\end{aligned}$$

Multiplying by $G_k/(k+1)$ and applying the shift identity gives

$$\sum_{j=0}^5p_j F(n-j,k)=H_{k+1}-H_k,\qquad H_k=\frac{B(k)G_kR(k)}{k+1}.$$

At the right endpoint $G_{n+1}=0$. At the left endpoint, undoing three of the raising steps gives $B(0)G_0=2\binom4n/(3\cdot4)=0$. Summation from $k=0$ to $n$ proves the recurrence.

## Verification

Extract the project and run lake update. Run lake build. Raised.shift handles the shifts, Raised.certificate checks the quadratic, Raised.delta proves the difference formula and Raised.A137637 proves the recurrence for the original sum.

## Source and scope

Paul D. Hanna · R. J. Mathar · 2026-12-11 · [OEIS A137637](https://oeis.org/A137637) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A137/A137637.seq). The question and coefficients are from Mathar’s conjecture. Symbolic algebra supplied the quadratic and Lean independently verified the identities. This note has not been peer reviewed and makes no claim of priority.
