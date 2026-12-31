# Why the rounded area ratio has aperiodic differences

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Two unit circles have centers $1/n$ apart. Following the entry’s formula, divide the area of the disk by the area of the lune and round down to get $a(n)$. The differences $a(n)-a(n-1)$ appear to repeat $1,2,1,2,1,2,2$ from index ten. The proposed block averages $11/7$. The true mean is $\pi/2$.

## A tangent at the half-angle

Put $c=1/n$, $u=\arcsin(c/2)$ and $s=\cos u$. The difference of the two inverse cosines in the formula is $2u$. The radical contributes $cs$. A bound on the arc now controls the area $A$ of one lune.

$$A=cs+2u,\qquad \sin u\le u,\qquad u(1+s)\le 2\sin u=c.$$

The last inequality comes from $u/2\le\tan(u/2)$. Since $0\le s\le1$, we have $s\ge s^2=1-c^2/4$, giving the lower bound. Multiply the area by $1+s$ and use $s^2\le s$ again for the upper bound.

$$2c-\frac{c^3}{4}\le A\le2c,\qquad 0\le \frac{\pi}{A}-\frac{\pi n}{2}\le\frac{\pi}{14n}<\frac1{4n}.$$

Here $A\ge 7c/4$. After rounding down, the sequence stays within one unit of the line of slope $\pi/2$.

## Why 219 and 233

For $n\equiv2\pmod7$ the fractional part of $11n/7$ is $1/7$. Near $n=226$, the drift $n(11/7-\pi/2)$ is almost exactly that fraction. Moving seven positions to either side lets the bounds determine both floors.

$$a(219)=344,\qquad a(233)=365,\qquad 365-344=21\ne2\cdot11.$$

The rational bounds $3.141592<\pi<3.141593$ suffice for both floors. Suppose some positive period $d$ works on a tail. Every full block there has the same integer sum $k$. At block endpoints the following error must remain bounded.

$$a(N+md)-\frac{\pi}{2}(N+md)=a(N)-\frac{\pi N}{2}+m\left(k-\frac{\pi d}{2}\right).$$

This forces $2k=\pi d$, contradicting the irrationality of $\pi$.

## What survives

The bounds put every difference strictly between zero and three, leaving only one and two. Let $T_m$ count twos among the first $m$ differences. Since $a(1)=1$, we have $a(m+1)=1+m+T_m$. Substituting gives

$$\left|T_m-\left(\frac{\pi}{2}-1\right)m\right|<1,\qquad\lim_{m\to\infty}\frac{T_m}{m}=\frac{\pi}{2}-1.$$

Let $F(x)=\sum_{n\ge1}a(n)x^n$, with constant coefficient zero. The denominator conjectured by Colin Barker factors as $(1-x)(1-x^7)$. Multiplication by $1-x$ takes first differences. The second factor compares differences seven places apart. A polynomial result would have all sufficiently high coefficients zero, forcing an eventual period. No integer polynomial numerator can work with this denominator.

## Verification

Extract the project and run lake update. Then run lake build. LuneDrift.angle simplifies the formula, window bounds the ratio, and witness certifies the two values. Theorems noPeriod, density and barker give the nonperiodicity, limiting frequency and generating function obstruction.

## Source and scope

Kival Ngaokrajang · 2014-06-17 · [OEIS A243989](https://oeis.org/A243989) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A243/A243989.seq). The [formula](https://oeis.org/A243989#FORMULA) specifies disk area divided by lune area, starting at $n=1$. Lean starts with the given area expression. Its geometric derivation is outside this proof. The claims addressed are the [difference pattern](https://oeis.org/A243989#COMMENTS) and the empirical generating function. This note has not been peer reviewed and makes no claim of priority.
