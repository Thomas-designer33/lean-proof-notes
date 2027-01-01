# Where does periodicity begin?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Peter Bala observed that A362300 modulo 9 appears to repeat every 18 terms from index 5. We show that both numbers are optimal. We also find a period and the exact starting index for every positive modulus.

## Every positive modulus

For $n$ starting at zero, set

$$a(n)=n!\sum_{j=0}^{\lfloor n/3\rfloor}\frac{(n/3)^j\binom{n-2j}{j}}{(n-2j)!}.$$

Write $m=3^s d>0$ with $3\nmid d$. For $s=0$, period $m$ works from index zero. For $s\ge1$ we have

$$a(n+2m)\equiv a(n)\pmod m\quad(n\ge N_s),\qquad N_s=2+3\left\lfloor\frac{3(s-1)}2\right\rfloor.$$

No positive period can start before $N_s$. For $m=3^s$ with $s\ge1$, we can classify all positive periods. For every $p>0$,

$$\big(\forall n\ge N,\ a(n+p)\equiv a(n)\pmod{3^s}\big)\iff \big(2\cdot3^s\mid p\ \land\ N\ge N_s\big).$$

Thus modulo 9 the least period is 18 and the earliest start is 5. For general moduli the existence of a period divisible by the modulus differs from that assertion for the least period. Modulo 2, for instance, every term is odd and the least period is 1.

## Separate the index from the weight

Put $G_0=1$ and $G_{j+1}=(3j+2)(3j+1)G_j$. For a nonnegative integer weight $z$, set

$$C(n,j)=\binom{n}{3j}G_j,\qquad F_n(z)=\sum_{3j\le n}C(n,j)z^j.$$

Since $3^j j!G_j=(3j)!$, we have $a(n)=F_n(n)$. Every coefficient of positive degree is even, explaining the example modulo 2. The polynomial counts permutations with only fixed points and 3-cycles, each 3-cycle carrying weight $z$. Separate the two possibilities for the last element to obtain

$$F_0=F_1=F_2=1,\qquad F_{n+3}=F_{n+2}+(n+2)(n+1)zF_n.$$

Fix $z$. Modulo $m$, the values $F_m,F_{m+1},F_{m+2}$ agree and the recurrence coefficients are unchanged by a shift of $m$. Hence

$$F_{m+n}\equiv F_m F_n\pmod m.$$

If $3\nmid m$, we have $m\mid C(m,j)$ for each $j\ge1$. When $3j\le m$, use

$$3^j C(m,j)=m\binom{m-1}{3j-1}\frac{(3j-1)!}{j!}.$$

Cancel $3^j$ to get $F_m\equiv1$. On returning to the original sequence, changing the weight by $m$ has no effect modulo $m$. This proves the coprime case.

## Combining three blocks

Suppose $3\mid m$. To lift from modulus $m$ to $3m$, combine two shifts by setting

$$Q_n=F_{2m+n}+F_m F_{m+n}.$$

Modulo $3m$, we have $m^2\equiv0$. Apply $F_{i+1}-F_i=i(i-1)zF_{i-2}$ at $i=2m+n$ and $m+n$. Write $x=F_{2m+n-2}$ and $y=F_m F_{m+n-2}$. The ordinary shift gives $x\equiv y\pmod3$, so the linear correction $m(2n-1)z(2x+y)$ also vanishes.

Thus the first three values of $Q$ agree modulo $3m$ and it follows the recurrence for $F$. At $n=m$, cancel the common product in $Q_m\equiv Q_0 F_m$ to obtain

$$F_{3m}(z)\equiv F_m(z)^3\pmod{3m}.$$

If $z\not\equiv1\pmod3$, the square of $F_3=1+2z$ is 1 modulo 3. When $x\equiv1\pmod m$, the product $x^3-1=(x-1)(x^2+x+1)$ is divisible by $3m$. Inductively $F_{3^s}^2\equiv1\pmod{3^s}$. Two shifts now handle every index outside the class 1 modulo 3.

## Two factors every nine steps

It remains to handle $z=1+3u$. Fix the weight and write $g_i=F_{9q+i}(z)/9^q$. Our invariant says that all $g_i$ are integral, $3\nmid g_0$ and $g_1\equiv g_2\equiv g_0\pmod9$. It holds at $q=0$. With $A=1+2u$, the recurrence gives

$$g_3\equiv g_5\equiv3A g_0,\qquad g_4\equiv6u g_0\pmod9.$$

Three more steps give the following congruences modulo 27

$$g_6\equiv9(A^2+2)g_0,\qquad g_7\equiv9(A^2+2+2u)g_0,\qquad g_8\equiv9(A^2+4+6u)g_0.$$

For $g_6$, expand $g_5$ back to $g_3$. The coefficient of $g_3$ is $1+20z$ modulo 27. The coefficients of $g_1,g_2$ are multiples of 3 summing to $2(9q+3)^2z$, so the previous information modulo 9 suffices. The key cancellation is

$$g_9\equiv g_8+2z g_6\equiv18g_0\pmod{27}.$$

The next two increments each contain $9q+9$ and one of $g_7,g_8$. Thus $g_{10}$ and $g_{11}$ both equal $g_9$ modulo 81. Every term from $g_9$ on is divisible by 9, and division restores the invariant. The calculation holds simultaneously for all $q,u$.

Return to the diagonal $z=n$. The indices $9q+1,9q+4,9q+7$ have $u=3q,3q+1,3q+2$, respectively. The congruences for $g_1,g_4,g_7$ give exactly zero, one and two factors of 3 beyond $9^q$. Together they give

$$v_3(a(3j+1))=\left\lceil\frac{2j}{3}\right\rceil.$$

## The last exception

Among indices congruent to 1, the last one whose term is not divisible by $3^s$ is $b=1+3\lfloor3(s-1)/2\rfloor$. Any positive period $p$ beginning at or before $b$ would force $a(b)$ and $a(b+3p)$ to agree modulo $3^s$, a contradiction.

From $b+1$ onward that entire class vanishes modulo $3^s$. The other two classes already have period $2\cdot3^s$. Period $d$ works modulo $d$, giving the common period $2m$ modulo $m$.

## Two positions prove minimality

Let $p$ be any positive eventual period modulo $3^s$. Far enough along, exactly the indices congruent to 1 vanish modulo 3, since both other classes have square 1 modulo 3. Hence $3\mid p$. The class containing 2 and 5 repeats with step $2\cdot3^s$ from the start. Translating far enough forward brings the eventual period relation back to these two positions

$$a(p+2)\equiv a(2)=1,\qquad a(p+5)\equiv a(5)=101\pmod{3^s}.$$

The period must be even. Otherwise $p+2\equiv5\pmod6$, and the first congruence would identify 1 with 101 modulo 3. For every positive multiple $p$ of 3 we claim

$$a(p+5)\equiv(101+p)a(p+2)\pmod{3p}.$$

Expand each power in $F_p(z+3)$. Mark $i$ of the 3-cycles with weight 3 and give the rest weight $z$. This gives $C(p,j)\binom ji=C(p,i)C(p-3i,j-i)$. For $i\ge2$, the quotient $(3i-1)!/i!$ contains the factor $3(i-1)$, so $3p\mid3^i C(p,i)$. Only the constant and linear contributions remain

$$F_p(z+3)\equiv F_p(z)+p(p-1)(p-2)F_{p-3}(z)\pmod{3p}.$$

Set $z=p+2$. The ordinary shift gives $F_p(z)\equiv(1+2z)F_{p-3}(z)\equiv2F_{p-3}(z)\pmod3$, reducing the right side to $(1+p)F_p(z)$. For any weight $w$ the recurrence also gives

$$F_{p+2}(w)\equiv F_p(w),\quad F_{p+5}(w)\equiv(1+20w)F_p(w)\pmod{3p}.$$

The first identity uses $F_{p-1}\equiv F_{p-2}\pmod3$ and $3p\mid p^2$. For the second, take three more steps. The three coefficients sum to $3p^2+15p+20$ after removing $w$. The one multiplying $F_{p+1}$ is divisible by 3, so $F_p$ can replace $F_{p+1}$. Combine with the weight shift and use $(1+20(p+5))(1+p)\equiv101+p\pmod{3p}$.

Now if $3^r\mid p$ and $r<s$, reduce the claimed relation and the two period relations modulo $3^{r+1}$ to obtain $101\equiv101+p$. Induction gives $3^s\mid p$. Together with evenness this proves minimality.

## Verification

Extract the project and run lake update. Then run lake build. Theorem oeis identifies the original sum, staircase gives the exact valuation, bala handles every modulus, and classification and nine give the full results for powers of three and for nine.

## Source and scope

Seiichi Manyama · 2023-04-15 · [OEIS A362300](https://oeis.org/A362300) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A362/A362300.seq). Seiichi Manyama introduced the sequence. The question is Peter Bala’s observation of April 16, 2023. Compare the fixed-weight shift and lifting with [Ahaan Kallat’s general theorems](https://arxiv.org/abs/2610.15849) and the unweighted case with [Piotr Miska and Maciej Ulas](https://arxiv.org/abs/1904.03395). We derive the needed congruences directly and go on to prove the exact onset for the diagonal sequence and the least period for powers of three. For general mixed moduli we give a working period and the exact onset. This note has not been peer reviewed and makes no claim of priority.
