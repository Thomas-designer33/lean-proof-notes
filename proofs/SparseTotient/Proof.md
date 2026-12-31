# Infinitely many terms of density zero

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Let $A(N)$ count the integers $1\le n\le N$ satisfying $\varphi(\sigma(n))+\sigma(\varphi(n))<n$. The proposed asymptotic is $A(N)\sim N/100000$. In fact $A(N)/N\to0$.

## A bound with an adjustable slope

Write $\varphi$ for Euler's totient and $\sigma$ for the sum of positive divisors. Only the second term is needed. For a fixed positive integer $C$, let $E_C(N)$ count positive $n\le N$ with $\sigma(\varphi(n))\le Cn$. For every positive integer $k$ we construct a positive integer $B$, independent of $N$, such that

$$kE_C(N)\le 3N+B.$$

For fixed $k$, letting $N$ tend to infinity bounds the upper density by $3/k$. Now take $k$ arbitrarily large. Since $A(N)\le E_1(N)$, this rules out the proposed asymptotic.

The density conclusion follows from earlier work. We give an independent finite counting argument and cite the precedent below.

## Forcing factors into the totient

Choose finitely many distinct primes whose reciprocals sum to more than $Ck^4$, and call their product $q$. For every positive multiple $m$ of $q$, the divisors include the corresponding $m/p$, giving

$$\sigma(m)\ge m\sum_{p\mid q}\frac1p>Ck^4m.$$

Next take distinct primes $p\equiv1\pmod q$ with reciprocal sum greater than $k$, and let their product be $B$. If any such $p$ divides $n$, then $q\mid p-1=\varphi(p)\mid\varphi(n)$. Hence numbers missing the required divisibility are coprime to $B$. Moreover

$$\frac{B}{\varphi(B)}=\prod_{p\mid B}\left(1+\frac1{p-1}\right)\ge1+\sum_{p\mid B}\frac1p>k.$$

Grouping by quotient and remainder gives at most $\lfloor N/B\rfloor+1$ blocks with at most $\varphi(B)$ coprime residues each. This accounts for at most $(N+B)/k$ exceptions. The illustration uses $B=6$ and $N=22$, with gold cells coprime to 6.

## Small totients force large divisor sums

Every remaining integer counted by $E_C(N)$ satisfies $Ck^4\varphi(n)\le\sigma(\varphi(n))\le Cn$. To turn $k^4\varphi(n)\le n$ into a lower bound for $\sigma(n)$, use

$$n^3\le\varphi(n)\sigma(n)^2.$$

Both sides are multiplicative. For $p^e$ with $e\ge1$, keep just the divisors $p^e,p^{e-1}$. It suffices that $p^3\le(p-1)(p+1)^2$, true for $p\ge2$. We get $\sigma(n)\ge k^2n$.

At most $N/k$ of them satisfy $n\le N/k$. Each of the others contributes at least $kN$, while reversing the sums gives

$$\sum_{n\le N}\sigma(n)=\sum_{d\le N}d\left\lfloor\frac Nd\right\rfloor\le N^2.$$

This bounds the last group by $N/k$ as well. Adding the three bounds gives the claimed inequality.

## Why both prime sets exist

Both choices use divergence of the prime reciprocal sum in the class $1\bmod q$, with modulus one for the first choice. Here is the analytic step formalized in Lean. Let $\Lambda_q$ be the von Mangoldt function restricted to this class. A Dirichlet series estimate in Mathlib gives a constant $D$ such that for $1<s\le2$,

$$(s-1)\sum_{n\ge1}\frac{\Lambda_q(n)}{n^s}\ge\frac1{\varphi(q)}-D(s-1).$$

As $s\downarrow1$, each summand on the left tends to zero. At a prime in the class, $t=(s-1)\log p$ satisfies $t\le e^t$, so its contribution is at most $1/p$. At nonprimes the bound $\Lambda_q(n)/n$ is summable, also proved in Mathlib. If the reciprocal prime sum converged, dominated convergence would force the left side to zero, contradicting the positive limit on the right.

## Verification

Extract the project and run lake update. Then run lake build. SparseTotient.diverges proves the analytic input. Theorems bridge and sigma_total give the elementary inequalities, finite_bound and counting_bound handle the count, and threshold_zero, density_zero and refutation check the limits and the conjecture.

## Source and scope

Farideh Firoozbakht · 2013-10-28 · [OEIS A230032](https://oeis.org/A230032) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A230/A230032.seq). The question comes from [the counting conjecture in A230032](https://oeis.org/A230032#COMMENTS). [Luca and Pomerance (2002)](https://www.impan.pl/shop/publication/transaction/download/product/87975) proved that $\sigma(\varphi(n))/n$ tends to infinity on a set of density one, which implies the density conclusion here. [Note 179](https://power-series-lean-notes.sparseridge256.chatgpt.site/FactorialGap-en.html) proves infinitude separately. The equality question remains outside this proof. This note has not been peer reviewed and makes no claim of priority.
