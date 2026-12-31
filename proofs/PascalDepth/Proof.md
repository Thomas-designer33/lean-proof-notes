# Pascal depths are six modulo twelve after the first two

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The first $m$ rows of Pascal’s triangle have $m(m+1)/2$ entries with sum $2^m-1$. When the count divides the sum, Robert Israel predicted $m\equiv2\pmod4$ for $m>1$. Two uses of one least-prime lemma give a stronger restriction.

## Remove a factor from the exponent

Let $n>1$ be odd and $p$ its least prime divisor. If $n\mid2^{rn}-1$, Fermat’s little theorem gives

$$p\mid\gcd(2^{rn}-1,2^{r(p-1)}-1)=2^{r\gcd(n,p-1)}-1.$$

Any common prime divisor of $n$ and $p-1$ would be smaller than $p$, a contradiction. Hence $p\mid2^r-1$.

## First one, then two

The assumption implies $m\mid2(2^m-1)$. For odd $m>1$ the lemma with $n=m,r=1$ would make the least prime divisor divide one. Thus $m$ is even. The right side has a single factor of two, so $m=2u$ with $u$ odd. This proves the original prediction.

For $m>2$, we have $u>1$ and $u\mid2^{2u}-1$. This time take $n=u,r=2$. The least prime divisor divides three, hence equals three. Combining these facts gives

$$m>2\quad\Longrightarrow\quad m\equiv6\pmod{12}.$$

## Verification

Extract the project and run lake update. Then run lake build. PascalDepth.descent proves the lemma, original checks the prediction, and stronger verifies the refinement modulo twelve.

## Source and scope

Melvin Peralta · 2016-05-11 · [OEIS A272934](https://oeis.org/A272934) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A272/A272934.seq). [Sequence A272934](https://oeis.org/A272934#COMMENTS) records the equivalent divisibility condition $m^2+m\mid2^{m+1}-2$, which is Lean’s starting point. The conclusion is a necessary condition. This note has not been peer reviewed and makes no claim of priority.
