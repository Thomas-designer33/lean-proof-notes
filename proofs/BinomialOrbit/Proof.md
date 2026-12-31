# Periods of five binomial-transform sequences

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Peter Bala proposed periods modulo powers of two for five consecutive parameters. For every nonnegative integer $N$, the equation below has a unique integral formal power series solution with constant term one. Modulo $2^k$, each $k\ge1$, the coefficients have $2^{k-1}$ as a period from the start.

## Undo the outer transform

Put $T_cF=(1-cx)^{-1}F(x/(1-cx))$, so $T_1$ is the ordinary binomial transform. The original and simplified equations are

$$F^{N+1}=\frac{(T_1T_1F)^N}{1-x},\qquad H=T_{-1}F,\qquad H^{N+1}=(T_2H)^N.$$

This uses $T_aT_b=T_{a+b}$ and multiplicativity of $(1-x)T_1$. At positive degree $i$ the new coefficient enters the two sides of the original equation with multipliers $N+1$ and $N$. Their difference is one, so each integral coefficient is determined without division. The code constructs the solution by stabilizing successive coefficients.

## Each difference gains another factor of two

Write $h_i=[x^i]H$. Assume $2^j\mid h_j$ for $j<i$. The coefficient of degree $i$ in $T_2H$ differs from $h_i$ by a multiple of $2^i$, since the contribution of degree $j$ carries another $2^{i-j}$. In either power every product involving only lower degrees also has enough factors of two.

$$(N+1)h_i\equiv Nh_i\pmod{2^i},\qquad 2^i\mid h_i.$$

Thus $a_n=[x^n]F=\sum_{j=0}^n\binom njh_j$ is odd. More generally every forward difference of order $i$ is divisible by $2^i$. Also $h_1=2N$ and $h_2=2N(3N+1)$. All coefficients are one modulo four for even $N$, and one modulo eight if $4\mid N$.

## Double the step

Write $J_r a(n)=a_{n+2^r}-a_n$. If each difference $\Delta^i a_n$ is divisible by $2^{s+i}$, then the corresponding difference of $J_r a$ is divisible by $2^{s+i+r+1}$. At step one this is simply one more difference. To double the step use

$$J_{r+1}=2J_r+J_r^2.$$

The first term gains a factor of two directly. The second is a sum of first differences of $J_r a$, so it gains that factor as well. Take $s=i=0,r=k-1$ for the period.

## When the period cannot shrink

For $N\equiv1,2\pmod4$, the difference $a_2-a_0=6N(N+1)$ is divisible by four but not eight. Applying the step estimate twice gives $2^{2r+2}\mid J_r^2a$ for $r\ge1$. Consequently the exponent of two in $J_ra(0)$ is exactly $r+1$ for all $r\ge1$.

This rules out the half-period. If another period lacked a factor of two, a multiple of it would be an odd multiple of that half-period, a contradiction. The least period is therefore $2^{k-1}$ for $k\ge3$. For $N\equiv1\pmod4$, the difference $a_1-a_0=2N$ gives the same conclusion for every $k\ge1$.

## Verification

Extract the project and run lake update. Then run lake build. BinomialOrbit.existence constructs the unique solution. Theorems differences and liftJump prove the divisibility estimates. Periods and sharpness are in periodic, exactLarge and exactPeriod. The code indexes the modulus by k+1.

## Source and scope

Peter Bala · 2015-05-28 · [OEIS A258377](https://oeis.org/A258377) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A258/A258377.seq). Parameters one through five correspond to [A258377](https://oeis.org/A258377), [A258378](https://oeis.org/A258378), [A258379](https://oeis.org/A258379), [A258380](https://oeis.org/A258380) and [A258381](https://oeis.org/A258381). We use the defining equation in the title. Comparing linear terms gives $[x]F=1+2N$. The comment on the type B equation in the cited snapshot lists $N$ instead. For parameters three and four we assert the proposed period bound and residues only. This note has not been peer reviewed and makes no claim of priority.
