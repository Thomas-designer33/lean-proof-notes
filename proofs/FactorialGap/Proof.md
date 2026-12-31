# One factorial prime gives infinitely many counterexamples

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Does $\varphi(\sigma(n))+\sigma(\varphi(n))<n$ imply $6\mid n$? With $p=30!-1$, every $2p^{2k+1}$ satisfies the inequality and none is divisible by three.

## Why a factorial helps

Write $\varphi$ for Euler's totient and $\sigma$ for the sum of positive divisors. At $n=2p$ with $p$ an odd prime, the sum of the two compositions is

$$L(p)=\varphi(3(p+1))+\sigma(p-1).$$

For a small first term, it helps to put many small primes into $p+1$. Then $p-1$ avoids every odd prime among them, which helps with the second term. The known factorial prime $30!-1$ has both features.

We first prove that the slightly stronger bound $L(p)\le2(p-1)$ handles every odd exponent at once.

## Pairing consecutive powers

Let $k\ge0$ and take $n=2p^{2k+1}$. Put

$$S=1+p+\cdots+p^{2k},\qquad H=1+p^2+\cdots+p^{2k}.$$

Then $H\le S$. Grouping the powers as $(1,p),(p^2,p^3),\ldots$ gives $\sigma(n)=3(p+1)H$. Each reduced residue class modulo $m$ lifts to at most $h$ reduced classes modulo $hm$, so $\varphi(hm)\le h\varphi(m)$. Thus

$$\varphi(\sigma(n))\le S\varphi(3(p+1)).$$

The two factors of $\varphi(n)=p^{2k}(p-1)$ are coprime, so $\sigma(\varphi(n))=S\sigma(p-1)$. Adding the bounds gives

$$\varphi(\sigma(n))+\sigma(\varphi(n))\le SL(p)\le 2(p-1)S=n-2.$$

## One set of primality certificates

Take $p=30!-1$. Then $p-1=2ab$ with

$$a=6439742861,\qquad b=20594988459756689859259.$$

The numbers $p,a,b$ are prime. The first term uses just the prime factors of $30!$ and the second is $3(a+1)(b+1)$. Exact subtraction gives

$$2(p-1)-L(p)=6938571962749557345062611193636>0.$$

The specialization $k=0$ already gives the counterexample

$$n=530505719624382117272616959999998.$$

Since $p\equiv-1\pmod3$, the entire family satisfies $n\equiv1\pmod3$ and grows without bound.

The source includes Lucas certificates for independent checks. For each proposed prime $m$, the certificate factors $m-1$ and verifies a base of multiplicative order $m-1$. Repeated squaring handles the modular powers, and the smaller primality proofs ultimately reduce to two.

## Verification

Extract the project and run lake update. Then run lake build. FactorialGap.residue_spec verifies repeated squaring, large_prime certifies the factorial prime and all_odd proves the general criterion. Theorems family, exampleTerm and infinitelyMany check the family, the displayed counterexample and infinitude.

## Source and scope

Farideh Firoozbakht · 2013-10-28 · [OEIS A230032](https://oeis.org/A230032) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A230/A230032.seq). The [divisibility question in A230032](https://oeis.org/A230032#COMMENTS) motivates the construction. The factorial prime is listed via [A002982](https://oeis.org/A002982). We make no minimality claim and do not address the counting asymptotic or the equality question here. This note has not been peer reviewed and makes no claim of priority.
