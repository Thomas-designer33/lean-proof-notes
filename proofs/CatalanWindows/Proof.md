# Why runs of the second Catalan bit grow longer

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Write the Catalan numbers $C_n$ in binary, left aligned, and read the second column. Consecutive ones form runs. Chai Wah Wu observed that after two equal initial runs their lengths appear to increase strictly. Two cubic polynomials suffice for a proof over the rationals.

## Turning digits into intervals

The second bit is one precisely when $3\cdot2^r\le2C_n<4\cdot2^r$ for some $r\ge0$. Set $W_n=(4^n/C_n)^2$. Invert and square, putting $j=2n-r-1$. The condition becomes

$$4^j<W_n\le\frac{16}{9}4^j.$$

The Catalan recurrence gives the ratio below. Thus $W_n$ increases strictly, and induction gives $W_n\ge n+1$. For $n\le2$ the Catalan numbers are at most two, while $W_3=4096/25>16\cdot4^3/9$. Hence only $j\ge4$ can contribute.

$$\frac{W_{n+1}}{W_n}=\left(\frac{2n+4}{2n+1}\right)^2.$$

Let $p(x)$ be the first index with $W_n>x$ and $q(x)=p(16x/9)$. At $x=4^{k+4}$ the candidate for run $k+1$ is $[p(x),q(x))$, of length $d(x)=q(x)-p(x)$.

## Two cubic bounds

Take $L_n=4n+3$ and $U_n=10n+7$. Cross-multiplying the ratio shows that $W_n/L_n^3$ increases and $W_n/U_n^3$ decreases from $n=1$. After removing common positive factors the first difference has numerator $80n^2+200n+89$. The reversed second difference at $n=m+1$ gives $600m^3+2740m^2+2994m+279$. Both are positive.

Write $p=p(x)$, $q=q(x)$ and $p'=p(4x)$. Applying the bounds at opposite ends gives

$$L_{q-1}<1.212L_p,\quad U_q>1.211U_{p-1},\quad U_{p'}>1.587U_{p-1}.$$

For example, $W_q>16x/9\ge16W_{p-1}/9$ and $1.211^3<16/9$. The other comparisons use $1.212^3>16/9$ and $1.587^3<4$. All decimals here denote exact rationals. Substitution gives

$$0.211p-1.0633<d(x)<0.212p+1.159,\qquad p'>1.587p-1.1761.$$

For $p\ge21$, substitution gives $d(4x)>d(x)$. For $16\le p\le18$, integrality gives $d(x)\le4$, $p'\ge25$ and $d(4x)\ge5$.

## One reference value suffices

With the single reference value $W_4=16384/49$, every $n\ge4$ satisfies

$$W_4\left(\frac{4n+3}{19}\right)^3\le W_n\le W_4\left(\frac{10n+7}{47}\right)^3.$$

This gives $p(256)=4$, $q(256)=5$, together with $p(1024)\ge7$, $q(1024)\le8$, $p(4096)\ge11$, $q(4096)\le13$. The lower length bound now gives the first three lengths as 1, 1, 2. The next run starts between 16 and 18 and has length at least three. The following start is at least 25, placing all later runs in the general range.

Finally, since $q\ge5$, the ratio gives $W_q\le(9/4)W_{q-1}\le4x$. Hence $q(x)<p(4x)$, leaving at least one zero between successive runs. The intervals therefore describe all maximal runs.

## Verification

Extract the project and run lake update. Then run lake build. CatalanWindows.exactly, nonempty and separated identify the runs from the bit condition. Theorems first, second and Wu prove the initial equality and subsequent strict growth. Lean indexes runs from zero.

## Source and scope

Benedict W. J. Irwin · 2016-12-12 · [OEIS A279026](https://oeis.org/A279026) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A279/A279026.seq). The [observation posted by Chai Wah Wu on December 22, 2016](https://oeis.org/A279026#COMMENTS) is treated using the binary second bit as defined. The separate question about a combinatorial interpretation is outside the scope of this note. This note has not been peer reviewed and makes no claim of priority.
