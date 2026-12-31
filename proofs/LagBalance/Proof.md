# A reflection identity for every positive lag

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A moving sum of $2d$ consecutive counts has a special property. At every flat step its deviation is the negative of a deviation at an earlier or equal index. This controls every positive lag $d$ at once.

## The fixed-lag conjecture

Start at $1$ and take the least permitted integer larger than the previous term. Every pair of terms at index distance $d$ forbids its sum. Write $a_n$ for term $n$ and $f_k=a_k+a_{k+d}$ for forbidden value $k$. Indices $n,k$ start at one. We use $a_0=0$ only as a sentinel.

**Theorem.** For all positive integers $d,k,n$,

$$\left\lfloor\frac{d-1}{2}\right\rfloor\le f_k-3k\le d-1,$$

$$0\le\Delta_d(n):=\left\lfloor\frac{3n-1}{2}\right\rfloor-a_n\le\left\lfloor\frac d2\right\rfloor.$$

The two endpoints of the second bound occur at $n=1$ and $n=d+1$, respectively. The upper bound in the first occurs at $k=1$. The proof imposes no residue condition on $d$.

## Interchanging terms and holes

Each new forbidden sum exceeds the current term. Only finitely many old sums need to be avoided, so the sequence continues indefinitely. Successive forbidden values differ by at least $2$. Every skipped integer is forbidden, and each forbidden integer is skipped. Hence the gaps of $a$ are $1$ or $2$.

Set $\eta(n)=a_n-n$, the number of holes below $a_n$. Each step adds $0$ or $1$ to this count. For $i\ge1$ put

$$B_i=f_i-i=d+i+\eta(i)+\eta(i+d).$$

There are exactly $B_i$ selected integers below hole $i$. Consequently

$$i\le\eta(n)\iff B_i<n,\qquad \eta(B_i)=i-1.$$

Successive $B_i$ differ by between $1$ and $3$. Initially $\eta(1)=\cdots=\eta(d+1)=0$.

## Reflection at a flat step

Put $K=d(d-1)/2$. Define a moving sum and its linear correction by

$$H(n)=\sum_{j=0}^{2d-1}\eta(n+j),\qquad F(n)=H(n)-d(n-1).$$

Its increment is

$$v(n)=F(n+1)-F(n)=\eta(n+2d)-\eta(n)-d.$$

**Reflection identity.** If $v(n)=0$ and $i=\eta(n)$, then

$$F(n)+F(i+1)=K.$$

Count the same region in the opposite direction. The first position counts $i$ holes and the position just past the window counts $i+d$. Each new hole $i+t$ starts contributing at index $B_{i+t}+1$. Hence

$$H(n)=2di+\sum_{t=1}^{d}\big(n+2d-1-B_{i+t}\big).$$

Expanding $B_{i+t}$ joins two sums of $\eta$ into exactly $H(i+1)$. It follows that

$$H(n)+H(i+1)=d(n+i)+\frac{d(d-3)}{2}.$$

Subtract the linear terms to obtain the identity. The reflected index $i+1$ is at most $n$.

## A discrete maximum principle

Let $T(n)=F(n)-K/2$. We claim $|T(n)|\le |T(1)|$ for every $n\ge1$. Two facts do the work.

First, $v$ is integer valued and changes by at most one per step. Second,

$$B_{n+d}-B_n=2d+v(n).$$

If $v(n)>0$, then $B_n+2d<B_{n+d}$. The inverse relation and $\eta(B_n)=n-1$ give $v(B_n)\le0$. Likewise $v(n)<0$ implies $v(B_n)\ge0$. Since $B_n>n$, a flat step must eventually interrupt any run of strictly positive or strictly negative increments.

Suppose $n$ is the first escape from the initial absolute bound. For an upward escape $v(n-1)>0$, hence $v(n)\ge0$. Take the first $m\ge n$ with $v(m)=0$. Throughout the interval from $n$ to $m$ the value stays above the upper barrier. Reflection gives $T(\eta(m)+1)=-T(m)$, requiring a value below the lower barrier at or before $m$. This is impossible both before $n$ and from $n$ to $m$. The downward case follows by changing signs.

## Estimating only the first window

For $1\le t\le d$ we have

$$\left\lfloor\frac t2\right\rfloor\le\eta(d+t),\qquad 3\eta(d+t)\le2t-1.$$

For the first inequality put $j=\lfloor t/2\rfloor$. If $j>0$, then $\eta(j)=0$ and $\eta(d+j)\le j-1$, giving $B_j<d+t$. For the second put $i=\eta(d+t)$. If $i>0$, then $B_i<d+t$ gives $i+\eta(d+i)<t$, in particular $i<t$. Apply the first inequality at $i$. The zero cases are immediate.

The first half of the initial window vanishes. The second half consists of these $d$ counts. Sum the lower estimates using $\lfloor t/2\rfloor\ge(t-1)/2$, and note that the upper estimate is strict at $t=1$. This yields

$$K/2\le F(1)<d^2/3.$$

The maximum principle now gives the common strict upper bound

$$H(n)<d(n-1)+d^2/3.$$

## Recovering the pointwise bounds

If $\eta(k)=0$, use $\eta(k+d)\le k-1$ directly. Otherwise at least one new hole occurs every three indices from $k$ onwards, since successive $B_i$ differ by at most $3$. Thus

$$\eta(k+t)\ge\eta(k)+\left\lfloor t/3\right\rfloor.$$

Apply this to the two halves of the window separately. Three consecutive integers divided by three and rounded down have sum equal to the first integer. This gives $6\sum_{t=0}^{d-1}\lfloor t/3\rfloor\ge d(d-3)$. Hence

$$H(k)\ge d\big(\eta(k)+\eta(k+d)\big)+d(d-3)/3.$$

Comparison with the strict upper bound gives $\eta(k)+\eta(k+d)<k$, precisely $f_k-3k\le d-1$.

Now $n\le B_{\eta(n)+1}$ implies $n\le2\eta(n)+d+1$. Add this estimate at $k$ and $k+d$ to obtain $2(f_k-3k)\ge d-2$. Rounding gives the first lower bound. It also implies $B_i\ge2i$, so $2\eta(n)\le n-1$. The two bounds on $\eta(n)$ yield the stated conclusion for $\Delta_d(n)$.

## Verification

The archive contains BoundedGaps.lean and LagBalance.lean. Run lake update once in the extracted directory. The Lean quantity energy equals $12T$, keeping all arithmetic integral. The main theorem applies directly to the recursively generated sequence.

| Theorem | Role |
| --- | --- |
| Gaps.Lag.infinite | Every step succeeds |
| Gaps.Lag.Run.inverse | Inversion between terms and holes |
| Gaps.Lag.Run.reflection | Reflection at a flat step |
| Gaps.Lag.Run.maximum | Initial absolute bound |
| Gaps.Lag.Run.mass_bound | Strict moving-sum estimate |
| Gaps.Lag.all_lags | Both inequalities and attainment of the maximum error |

## References and scope

Question 6 at the end of Chapter 2 of Hoang Xuan Thanh's [Volume I, version 2.1](https://doi.org/10.5281/zenodo.25410610) asks for the boundedness conjecture. That chapter covers odd lags, lags congruent to $2$ modulo $4$, and positive multiples of four up to $32$. The proof here includes all remaining multiples of four $d\ge36$ and establishes part (a) of that conjecture.

This note addresses the fixed-lag error bound. Automaticity of the error in Chapter 1 requires a further finite-state argument. Part (b) of the Chapter 2 conjecture is outside the theorem. AI-generated text and code, without peer review or a claim of priority.
