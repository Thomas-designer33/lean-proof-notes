# Each large prime needs a step of its own

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Partition $n$ into positive integers. At each step choose a partition that maximizes the new least common multiple. For both the all-ones and single-part starts the step count tends to infinity. In units of $n/\log n$ we obtain asymptotic lower and upper bounds of $1/2$ and $3/4$.

## What counts as a step

Let $L_n=\operatorname{lcm}(1,\ldots,n)$, with $L_0=1$. Start at $m=1$ or $m=n$, using $1$ in either case when $n=0$. One update is

$$m\longmapsto\max_{x_1+\cdots+x_r=n,\ x_i\ge 1}\operatorname{lcm}(m,x_1,\ldots,x_r).$$

Let $t$ count updates until the first visit to $L_n$. Each state divides $L_n$ and is a multiple of the preceding state. If some $1\le x\le n$ does not divide $m$, taking $x$ and filling the rest with ones forces a strict increase. The process therefore stops exactly at $L_n$.

## Two large primes cannot share a partition

Let $\pi(x)$ count primes up to $x$. When a prime $p>n/2$ first enters the least common multiple, some part must be a multiple of $p$. The only possibility is $p$ itself. At most one such prime fits at each step and at most one is present initially. Thus

$$\pi(n)-\pi(n/2)-1\le t.$$

This lower bound and the prime number theorem already settle the finite-occurrence conjectures in both entries. The maximizing rule gives an upper bound as well.

## Only the last small prime can enter alone

Write $\Omega(m)$ for the number of prime factors with multiplicity. Let $u(m)$ count the primes at most $n/2$ that do not yet divide $m$. Consider

$$V(m)=2\Omega(m)+\max\{u(m)-1,0\}.$$

Write an actual update as $m\mapsto mr$ with $r>1$. When $\Omega(r)\ge 2$, at most $\Omega(r)$ primes leave the missing set, so $V$ increases by at least two. If $r$ is prime and the missing set is unchanged, the increase is exactly two.

Otherwise $r$ itself fills one gap. If another small prime $q$ were still missing, then $r+q\le n$. Taking both parts and padding with ones would give a least common multiple strictly larger than $mr$, contradicting maximality. Thus the missing count can only change from one to zero in this case, and $V$ still increases by two.

The initial state contains at least $\pi(n/2)-u(m)$ prime factors, so $V(m)\ge\pi(n/2)-1$. At the endpoint $V=2\Omega(L_n)$. Subtracting gives

$$2t+\pi(n/2)\le 2\Omega(L_n)+1.$$

## Higher prime powers contribute a lower-order term

For $p\le n$ prime, its exponent in $L_n$ is $e_p=\lfloor\log_p n\rfloor$. Halving and rounding down gives $p^{\lfloor e_p/2\rfloor}\le\sqrt n$. All positive powers up to these halved exponents are distinct across all the primes. There are at most $\lfloor\sqrt n\rfloor$ of them, so

$$\Omega(L_n)=\sum_{p\le n}e_p\le\pi(n)+2\lfloor\sqrt n\rfloor.$$

By the prime number theorem, for every $\varepsilon>0$ the following holds simultaneously for both starts for all sufficiently large $n$.

$$\frac12-\varepsilon<\frac{t\log n}{n}<\frac34+\varepsilon.$$

For any fixed budget $k$, only finitely many $n$ finish in at most $k$ updates. Every attained step count therefore has a last occurrence. Whether all nonnegative integers occur or the record values ever skip an integer remains a separate question.

## Verification

Extract the project and run lake update. Then run lake build. LandauSteps.optimal and stationary describe the maximum and the fixed point. Theorem sandwich gives the finite inequalities, normalized verifies the asymptotic constants and karttunen gives both finiteness conclusions.

## Source and scope

Antti Karttunen · 2013-05-13 · [OEIS A225633](https://oeis.org/A225633) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A225/A225633.seq). The [all-ones rule](https://oeis.org/A225632) and [single-part rule](https://oeis.org/A225642) correspond to [A225633](https://oeis.org/A225633#COMMENTS) and [A225643](https://oeis.org/A225643#COMMENTS). The latter is also by Antti Karttunen, dated May 15, 2013. The limits use the [prime number theorem in mathlib](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/LSeries/WeakPNT.lean). This note has not been peer reviewed and makes no claim of priority.
