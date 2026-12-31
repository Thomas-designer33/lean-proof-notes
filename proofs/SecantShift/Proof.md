# A divisibility rule switching with parity

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The coefficients proposed by Christopher Ernst have a parity-dependent divisibility pattern. For odd $n$, the integer $n$ divides $a_n$. For even $n$, the integer $n-1$ divides $a_n$. Retaining the leading term and its first correction reveals both factors.

## Two steps of reciprocal expansion

Write $H=e^{-x}$, $B=\cosh x$ and $S=1/B$. Divide both numerator and denominator by $2e^x$, then substitute $A=S-xHSA$ into itself once.

$$A=\sum_{n\ge0}a_n\frac{x^n}{n!}=\frac{2e^x}{e^{2x}+1+2x}=\frac1{B+xH}=S-xHS^2+x^2H^2S^2A.$$

From $B'=B-H$ we get $S'=-S+HS^2$. This turns the middle term into a derivative while keeping the full remainder

$$A=S-xS-xS'+x^2W,\qquad W=H^2S^2A.$$

## Why the remainder gives an integer multiple

Let $s_n=n![x^n]S$ and $w_n=n![x^n]W$. These numbers are integers. Products give binomial convolutions of exponential coefficients. A reciprocal with constant term one retains integrality by the product identity. Lean establishes both closure properties by differentiation and induction.

$$a_n=(1-n)s_n-ns_{n-1}+n(n-1)w_{n-2}\qquad(n\ge2).$$

Since $S$ is even, $s_n$ vanishes for odd $n$ and $s_{n-1}$ for even $n$. The remainder already contains both factors. For indices zero and one the divisors are respectively $-1$ and one.

## Verification

Extract the project and run lake update. Then run lake build. SecantShift.generating checks the original generating function, intW proves integrality of the remainder, congruence gives the exact identity, and ernst proves divisibility at all indices.

## Source and scope

Christopher Ernst · 2016-04-22 · [OEIS A272230](https://oeis.org/A272230) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A272/A272230.seq). See the [empirical observation in A272230](https://oeis.org/A272230#COMMENTS). All series manipulations take place in the ring of rational formal power series. This note has not been peer reviewed and makes no claim of priority.
