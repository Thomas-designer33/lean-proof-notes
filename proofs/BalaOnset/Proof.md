# The right period, one index too early

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Peter Bala observed a period of 6 modulo 3 in A362293 and gave $a(1)$ as its start. Yet $a(1)=1$ while $a(7)=2241$ is divisible by 3. The period really is 6, starting at $a(2)$ at the earliest. We also determine the earliest start for every positive modulus.

## A correction modulo 3 and the general rule

Write $b$ for this sequence to distinguish it from [A362300 in the previous note](https://power-series-lean-notes.sparseridge256.chatgpt.site/BalaPeriod-en.html). Its exponential generating function is

$$\sum_{n\ge0} b(n)\frac{x^n}{n!}=\exp\!\left((-W(-x^3))^{1/3}\right).$$

Here $W$ is Lambert W at the origin, and the formal cube root starts with $x$. Modulo 3 the sequence begins

$$1,\ 1,\ \underbrace{1,\ 1,\ 0,\ 2,\ 1,\ 0}_{6},\ \underbrace{1,\ 1,\ 0,\ 2,\ 1,\ 0}_{6},\ldots$$

Write $m=3^s d>0$ with $3\nmid d$. If $s=0$, period $m$ works from index zero. If $s\ge1$, period $2m$ works from the following index, and no positive period can start earlier

$$N_s=2+9\left\lfloor\frac{s-1}{2}\right\rfloor.$$

When $m=3^s$ and $s\ge1$, the positive eventual periods are precisely the positive multiples of $2\cdot3^s$. Modulo 3 and 9, both tails start at index 2, with least periods 6 and 18 respectively.

## A shifted weight from the published recurrence

Set $G_j=(3j)!/(3^j j!)$, $C(n,j)=\binom{n}{3j}G_j$ and $F_n(z)=\sum_{3j\le n}C(n,j)z^j$. The entry uses the weights $(3j+1)^jG_j$ of [A362292](https://oeis.org/A362292) in its recurrence

$$b(0)=1,\qquad b(n+1)=\sum_{3k\le n} C(n,k)(3k+1)^k b(n-3k).$$

The key identity is $b(n+1)=F_n(n+1)$. Put $B_0(t)=1$ and $B_j(t)=t(t+3j)^{j-1}$ for $j>0$. Our form of Abel’s binomial identity is

$$\sum_{k=0}^j\binom jk(3k+c)^k B_{j-k}(t)=(t+3j+c)^j.$$

Both sides are polynomials in $t$ and agree at zero. Since $B'_{i+1}(t)=(i+1)B_i(t+3)$, differentiation gives $j$ times the preceding identity at $t+3$. Induct on $j$.

Rewrite the candidate as $b(n)=\sum_{3j\le n}C(n,j)B_j(n-3j)$, including $n=0$. Substitute on the right of the recurrence and group by the total number $j$ of 3-cycles, using

$$C(n,k)C(n-3k,j-k)=C(n,j)\binom jk.$$

Now set $t=n-3j,c=1$. The inner sum becomes $(n+1)^j$, and uniqueness in the recurrence proves the claim.

## Checking the generating function

The same identity recovers the Lambert W expression in the entry. Set

$$V_t(x)=\sum_{j\ge0}\frac{B_j(t)x^j}{3^j j!},\qquad J_c(x)=\sum_{j\ge0}\frac{(3j+c)^j x^j}{3^j j!}.$$

Comparing coefficients, Abel’s identity reads $V_t J_c=J_{t+c}$. Also $V_t'=(t/3)J_{t+3}$. Thus $V_r V_t$ and $V_{r+t}$ have equal derivatives and constant terms. In particular $V_1^3=V_3$.

Take $T=xV_3$. Then $T'=J_3$ and $V_3'=J_6=V_3 T'$. The constant term 1 gives $V_3=\exp(T)$. Hence $T=x\exp(T)$, the defining equation for $-W(-x)$ at zero. Now set

$$U=xV_1(x^3),\qquad U^3=T(x^3),\qquad U'=J_1(x^3).$$

For the exponential generating function $L$ of $b$, the recurrence says precisely $L'=LU'$ with $L(0)=1$. Coefficient comparison gives uniqueness, so $L=\exp U$. All these identities are checked in the ring of formal power series over the rationals.

## The last nonzero exception

At fixed $z$ we have $F_{n+3}=F_{n+2}+(n+2)(n+1)zF_n$. The previous note proves $F_{m+n}\equiv F_m F_n\pmod m$. If $3\nmid m$, then $F_m\equiv1$. If $m=3^s$ and $z\not\equiv1\pmod3$, then $F_m^2\equiv1$. Thus the remaining case is $b(n)=F_{n-1}(n)$ with $n\equiv1\pmod3$. At zero use $F_i(0)=1$.

Again write $z=1+3u$ and $g_i=F_{9q+i}(z)/9^q$. The normalization from the preceding note gives $3\nmid g_0$ and

$$g_3\equiv 3(1+2u)g_0\pmod9,\qquad g_6\equiv9((1+2u)^2+2)g_0\pmod{27}.$$

The indices $9q+1,9q+4,9q+7$ now select $g_0,g_3,g_6$ with $u=3q,3q+1,3q+2$ respectively. Substitution yields

$$v_3(b(9q+1))=2q,\qquad 3^{2q+2}\mid b(9q+4),\qquad 3^{2q+3}\mid b(9q+7).$$

Among indices congruent to 1, the last term not divisible by $3^s$ occurs exactly at $N_s-1$. A period $p>0$ starting there or earlier would identify it with a zero residue $3p$ steps later. This proves the exact onset. Combining the periods modulo $d$ and $3^s$ gives the assertion for $m$.

## Two positions detect the least period

Let $p>0$ be an eventual period modulo $3^s$ with $s\ge1$. Far enough along, the zero residues modulo 3 occur exactly at indices congruent to 1, so $3\mid p$. Both other classes already have period $2\cdot3^s$ from the start. Translate indices 2 and 5 into the periodic tail and back to obtain

$$b(p+2)\equiv 1,\qquad b(p+5)\equiv41\pmod{3^s}.$$

If $p$ were odd, $p+2$ would equal 5 modulo 6, forcing $1\equiv41\pmod3$. Thus $2\mid p$. We also use two congruences modulo $3p$

$$b(p+2)\equiv(1+2p)F_p(p+2),\qquad b(p+5)\equiv41F_p(p+5).$$

For the first, expand $F_{p+1}(p+2)$ using $F_{p-2}(p+2)\equiv2F_p(p+2)\pmod3$. For the second, step back from $F_{p+5}(w)\equiv(1+20w)F_p(w)$ in the previous note by subtracting $(p+4)(p+3)wF_{p+2}(w)$ and taking $w=p+5$. Here $F_{p+2}(w)\equiv F_p(w)$ and $3p\mid p^2$.

Using the weight shift $F_p(p+5)\equiv(1+p)F_p(p+2)\pmod{3p}$ from the preceding binomial expansion gives

$$b(p+5)\equiv(41+p)b(p+2)\pmod{3p}.$$

If $3^r\mid p$ and $r<s$, reduce this identity and both period relations modulo $3^{r+1}$. This gives $41\equiv41+p$. Induction yields $3^s\mid p$, proving minimality.

## Verification

Extract the project and run lake update. Then run lake build. The preceding source is included. Theorem identify gives uniqueness for the recurrence, formal_description checks the formal generating function, general handles arbitrary moduli, and exact_periods and corrected_start prove the classification and correction.

## Source and scope

Seiichi Manyama · 2023-04-14 · [OEIS A362293](https://oeis.org/A362293) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A362/A362293.seq). The sequence and recurrence are from Seiichi Manyama’s entry. Peter Bala recorded the periodicity observation on April 16, 2023. The correction concerns the starting index of the example modulo 3 in that version. For general weighted shifts see [Ahaan Kallat’s preprint](https://arxiv.org/abs/2610.15849). For general moduli we give a valid period and the exact onset. This note has not been peer reviewed and makes no claim of priority.
