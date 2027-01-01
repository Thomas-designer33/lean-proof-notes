# An apparent exponential with growth rate zero

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Ratios of consecutive terms do not converge. Yet the average logarithmic growth per step has a limit, and that limit is zero. Each fact has a direct explanation.

## An empirical asymptotic

Let τ(n) count the positive divisors of n. Ctibor O. Zizka defined a recurrence whose backward jump is controlled by τ.

$$a_0=a_1=1,\qquad a_n=a_{n-1}+a_{n-\tau(n)}\quad(n\ge2).$$

The entry reports an empirical asymptotic equivalence with the function below. We prove that the ratio tends to zero.

$$F(n)=3.179662855437\,e^{0.3175n},\qquad \lim_{n\to\infty}\frac{a_n}{F(n)}=0.$$

## Two jump lengths already refute the fit

Set rₙ=aₙ/aₙ₋₁. All terms are positive. Suppose the ratios converge to r. An asymptotic equivalent C exp(cn) with C positive would force just such a limit r=exp(c) by division of consecutive terms. At a prime p the jump is two. At its square it is three. Divide each recurrence by the term reached by the jump.

$$r_p r_{p-1}=r_{p-1}+1,\qquad r_{p^2} r_{p^2-1} r_{p^2-2}=r_{p^2-1} r_{p^2-2}+1.$$

Letting primes grow gives both r²=r+1 and r³=r²+1. Multiplying the first identity by r and comparing it with the second gives r=1, contradicting the first. This finishes the short refutation.

## Short jumps have density zero

To determine the actual growth rate, fix K. Let B(K,N) count the integers from one to N with τ(n)≤K. For a finite set S of primes let X(n) count how many of them divide n, and let W be their reciprocal sum.

$$X(n)=\sum_{p\in S}\mathbf1_{p\mid n},\qquad W=\sum_{p\in S}\frac1p.$$

Each prime p contributes ⌊N/p⌋ multiples. Two distinct primes p and q have ⌊N/(pq)⌋ multiples in common. Expand the square, keeping the diagonal terms separate.

$$\sum_{n=1}^N X(n)\ge NW-|S|,\qquad\sum_{n=1}^N X(n)^2\le NW^2+NW.$$

$$\sum_{n=1}^N (W-X(n))^2\le(N+2|S|)W.$$

The sum of reciprocal primes diverges. Choose S first so that W>2K and is as large as desired. Each short jump has X(n)≤τ(n)≤K, contributing at least W²/4 to the last sum. Thus for N≥2|S| we get the following bound, which proves density zero by keeping the chosen S fixed as N grows.

$$\frac{B(K,N)}{N}\le\frac8W.$$

## Charging for the short jumps

Fix ε>0 and choose K so that exp(−εK)≤ε. We claim by induction that

$$a_n\le M_n=\exp\!\bigl(\varepsilon n+B(K,n)\bigr).$$

The initial values satisfy the bound. When τ(n)≤K both summands are at most Mₙ₋₁. The extra short jump increases the bound by a factor of at least e, enough to cover their sum.

When τ(n)>K the delayed term lies at least K steps before the previous one. Its bound is at most Mₙ₋₁ exp(−εK). Hence

$$a_n\le (1+\varepsilon)M_{n-1}\le e^\varepsilon M_{n-1}=M_n.$$

## The actual exponential rate

For each fixed ε the proportion of short jumps tends to zero. Since ε can be arbitrarily small, we get

$$0\le\frac{\log a_n}{n}\le\varepsilon+\frac{B(K,n)}n,\qquad \lim_{n\to\infty}\frac{\log a_n}{n}=0.$$

For any c>0 we eventually have aₙ≤exp(cn/2). Thus aₙ/exp(cn)≤exp(−cn/2)→0. This applies to the reported constants.

## Verification

Extract the project and run lake update. Then run lake build. Theorem no_ratio_limit gives the short proof. Theorems variance and small_delays prove the second-moment and density estimates. Theorems majorant, log_rate and subexponential control growth. Theorems A320357 and not_fit use the two reported decimal constants.

## Source and scope

Ctibor O. Zizka · 2018-10-11 · [OEIS A320357](https://oeis.org/A320357) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A320/A320357.seq). The refutation concerns the empirical asymptotic equivalence in the entry. For the second-moment method see [Turán's proof of the Hardy–Ramanujan theorem](https://cs.nyu.edu/~spencer/rg06/prime.pdf). We use a fixed finite prime set and the divergence of the prime reciprocal sum in mathlib. This note has not been peer reviewed and makes no claim of priority.
