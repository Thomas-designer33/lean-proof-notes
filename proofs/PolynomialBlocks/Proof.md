# Why floors of harmonic means on polynomial blocks satisfy a recurrence

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

When the block endpoints eventually agree with a polynomial, the floors below satisfy a linear recurrence with constant coefficients. The delicate case is an integer approximation, where even a tiny error can change the floor.

## A stronger conclusion than recurrence

Let $g$ be a strictly increasing sequence of nonnegative integers that eventually agrees with a real polynomial. Take integers $u,v,w$ such that $f(j)=u/(vj+w)$ is defined and positive for every positive integer $j$. Put

$$\ell=g(n+1)-g(n),\qquad M_n=\frac{\ell}{\sum_{j=g(n)+1}^{g(n+1)} f(j)}.$$

The choice $u=v=1,w=0$ gives ordinary harmonic means. We prove that for some fixed positive integer $c$ and integer polynomial $Q$, every sufficiently large $n$ satisfies

$$\left\lfloor M_n\right\rfloor=\left\lfloor\frac{Q(n)}{c}\right\rfloor.$$

If $v=0$ the mean is constant. Otherwise change both signs if necessary so that $v,u>0$. Interpolating the degree-$d$ polynomial at $d+1$ distinct integer points in the tail gives an integer $b>0$ for which $b g(n)$ eventually agrees with an integer polynomial.

Set $D=bv,\ U=bu,\ Y=b(vg(n+1)+w),\ L=D\ell$. We may now treat $Y,L$ as integer polynomials of degrees $d,e$ with $d>e$. Reverse the order of the terms and write

$$w_j=\frac1{Y-Dj},\quad S=\sum_{0\le j<\ell}w_j,\quad M_n=\frac{\ell}{US}.$$

## The error as a weighted average

Put $B_r(x)=\prod_{i=0}^{r-1}(x-Di)$ and $W_r=B_r(L-D)$. On $0,D,2D,\ldots$, the values of $B_r$ are nonnegative and nondecreasing. The difference identity below proves this by induction and gives the sum by telescoping.

$$B_{r+1}(x+D)-B_{r+1}(x)=D(r+1)B_r(x).$$

$$(r+1)\sum_{j=0}^{\ell-1}B_r(Dj)=\ell W_r.$$

Define two sequences of integer polynomials by $F_0=1,\ G_0=0$ and

$$F_{r+1}=(r+1)(Y-rD)F_r,$$

$$G_{r+1}=(r+1)(Y-rD)G_r+U r!\,W_r.$$

The key identity is

$$F_r-M_n G_r=\frac{r!}{S}\sum_{j=0}^{\ell-1}w_j B_r(Dj).$$

The base case is immediate. For the induction step split $Y-rD$ into $(Y-Dj)+(Dj-rD)$. The first part cancels $w_j$. The sum formula and $M_nUS=\ell$ then cancel the extra term in the recurrence. The second part advances $B_r$ to $B_{r+1}$.

All weights are positive. Bounding the average by its last entry gives, at every order $r$,

$$0\le F_r-M_nG_r\le r! W_r.$$

## First get within one integer unit

For $r\ge1$ the recurrences give $\deg F_r=rd$ and $\deg G_r=(r-1)d$, both with positive leading coefficient, while $W_r$ has degree at most $re$ or vanishes. Taking $r=d+1$ gives

$$\deg W_r\le(d+1)(d-1)<d^2=\deg G_r.$$

The figure uses $d=3,e=2$. Gold shows the denominator degree and green bounds the error degree. By step four the first is strictly larger.

Divide $F_r$ by $G_r$ at this order and clear denominators. This gives a positive integer $c$ and an integer polynomial $P$ of degree $d$ such that $R_r=cF_r-PG_r$ has smaller degree than $G_r$. The error bound gives

$$R_r-c\,r!\,W_r\le(cM_n-P)G_r\le R_r.$$

Both outer expressions have smaller degree than $G_r$, so eventually $-1<cM_n-P(n)<1$. It remains to decide on which side of zero the difference lies.

## A prime order decides the sign

Keep $c,P$ fixed and change the order of the estimate. For every order $s$ write $R_s=cF_s-PG_s$. If $e=0$ the length is eventually constant and $W_s=0$ for $s$ at least that length. A fixed polynomial then decides the sign, including possible identically zero error.

If $e>0$, choose a prime $p$ dividing none of $U$ and the leading coefficients of $P,L$. The factor $p$ in the recurrences at step $p$ leaves only

$$R_p\equiv-P\,U(p-1)!\,W_{p-1}\pmod p.$$

The leading coefficient on the right is nonzero modulo $p$, since $W_{p-1}$ is a product of $p-1$ polynomials with the same leading term as $L$. Consequently

$$\deg R_p\ge d+(p-1)e>pe=\deg W_p.$$

Thus $R_p$ and $R_p-c\,p!\,W_p$ have the same leading term. For sufficiently large $n$ they have the same sign and $G_p>0$. Hence $cM_n-P(n)$ eventually has a fixed sign. The degree of the endpoint polynomial is unrestricted.

## From floors to a recurrence

If the difference is eventually nonnegative, then $\lfloor cM_n\rfloor=P(n)$. If eventually negative, then $\lfloor cM_n\rfloor=P(n)-1$. Take $Q=P$ or $Q=P-1$ accordingly. Using $\lfloor x/c\rfloor=\lfloor\lfloor x\rfloor/c\rfloor$ gives the formula claimed at the start.

Write $a_n=\lfloor M_n\rfloor$. Since $Q(n+c)\equiv Q(n)\pmod c$, eventually

$$c(a_{n+c}-a_n)=Q(n+c)-Q(n).$$

The right side is polynomial, so repeated unit differences annihilate it. This gives a homogeneous integer recurrence. Shifting the recurrence forward and assigning zero coefficients to the earliest lags absorbs the finite initial exceptions.

## Verification

Extract the project and run lake update. Then run lake build. PolynomialBlocks.residual_identity and residual_bound verify the weighted estimate. Theorems prime_separation and clear_endpoints handle the leading coefficient and integer-valued endpoints. Theorems polynomial_floor and kimberling give the floor representation and existence of a recurrence valid from the first index.

## Source and scope

Clark Kimberling · 2013-07-01 · [OEIS A227012](https://oeis.org/A227012) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A227/A227012.seq). This addresses the [general recurrence conjecture in the comments of A227012](https://oeis.org/A227012#COMMENTS). An independent public proof already gives [the explicit formula for cubic endpoints](https://lefttosolve.com/p/oeis-a227012). We claim neither minimal order nor verification of the separate coefficient lists proposed for special cases. This note has not been peer reviewed and makes no claim of priority.
