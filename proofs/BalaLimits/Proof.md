# Positive roots still converge after nonreal roots appear

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The [preceding note](https://power-series-lean-notes.sparseridge256.chatgpt.site/BalaRoots-en.html) showed that rows of large degree cannot have all their roots real. Order just the distinct positive real roots. Each fixed index eventually exists, is simple and has an explicit limit.

## A ratio of two zeros

Let $R_n$ be the row polynomial of the inverse of [A111636](https://oeis.org/A111636), and let $r_{n,i}$ be its $i$th distinct positive root, starting at index one. Write $\xi_1<\xi_2<\cdots$ for the positive zeros of the following signed deformed exponential.

$$\Phi(x)=\sum_{j\ge0}\frac{(-x)^j}{j!\,2^{\binom j2}}.$$

For every fixed $i$ we will prove

$$\lim_{n\to\infty}r_{n,i}=\frac{\xi_i}{\xi_1},\qquad \xi_{i+1}>2\xi_i.$$

No row is required to have $n$ positive roots. The index $i$ stays fixed as $n$ grows.

## Move the ratio to half the interval

Put $f_n(x)=R_n(x)/((-1)^n n!2^{\binom n2})$. The inverse matrix recurrence and coefficient formula give

$$f_0=1,\qquad f_{n+1}(1)=0,\qquad f_{n+1}'(x)=-f_n(x/2).$$

Induction by the mean value theorem gives $f_n>0$ on $[0,1)$. Put $d_n=f_{n+1}/f_n$. Apply Cauchy’s mean value theorem to $f_{n+2}$ and $f_{n+1}$ on $[x,1]$ to obtain

$$d_{n+1}(x)=d_n(c/2),\qquad x<c<1.$$

Each $d_n$ is nonincreasing there. Start with $d_0(x)=1-x$. If $d_n$ is nonincreasing, apply the same theorem separately on $[x,y]$ and $[y,1]$. The ratio of increments on the first interval is at least the ratio on the second. The full ratio is their weighted average, with weights given by the decreases of $f_{n+1}$.

On $[0,1/2]$ the ratios remain between $1/2$ and $1$, and $d_{n+1}(0)\le d_n(0)$. Thus $\lambda_n=1/d_n(0)$ increases to a limit $\lambda\in[1,2]$.

## The normalized limit

Let $g_n=f_n/f_n(0)$ and $a_{n,j}=[x^j]g_n$. Since $g'_{n+1}(x)=-\lambda_n g_n(x/2)$, we have

$$a_{n,0}=1,\qquad a_{n+1,j+1}=\frac{-\lambda_n a_{n,j}}{(j+1)2^j},\qquad |a_{n,j}|\le\frac{2^j}{j!}.$$

Induction on $j$ gives coefficientwise convergence. For $|x|\le M$ the series is dominated by $\sum_j(2M)^j/j!$. Both functions and first derivatives converge uniformly on bounded closed intervals, the latter also by the derivative recursion. The limit satisfies

$$F(x)=\Phi(\lambda x),\qquad F'(x)=-\lambda F(x/2),\qquad F(0)=1,\quad F(1)=0.$$

## Rolle’s theorem twice

Suppose $0<a<b$ are zeros of $F$ with $b\le2a$. Rolle gives $c\in(a,b)$ with $F'(c)=0$. Then $d=c/2$ is another zero and $a/2<d<b/2\le a$. Applying the argument again to $(d,a)$ gives another pair with the same closeness property, now with upper endpoint $d<b/2$. Iteration gives zeros approaching zero, impossible by continuity and $F(0)=1$.

Consequently consecutive positive zeros have ratio strictly greater than two. Every positive zero is simple, since a multiple zero would have its half as another zero. As $F$ is nonnegative on $(0,1)$, a simple zero there is impossible. The first positive zero of $F$ is therefore $1$ and $\lambda=\xi_1$.

The positive zeros are unbounded. Otherwise take $G=F$ or $G=-F$ so that it is eventually positive. Its derivative relation makes it eventually decreasing. For sufficiently large $t$, the mean value theorem on $[t,2t]$ gives $t<c<2t$ with

$$G(2t)=G(t)-t\lambda G(c/2)\le (1-t\lambda)G(t)<0.$$

## Why the index is preserved

Around each positive zero of $F$, take a short closed interval where its derivative never vanishes. The endpoint signs are opposite. Convergence of functions and derivatives ensures that $g_n$ is eventually strictly monotone there and retains those signs. It has exactly one zero there, and that zero is simple. Shrinking the interval proves convergence.

On the closed gaps between consecutive intervals, $|F|$ is bounded away from zero. Eventually no extra zeros occur there. The first positive root is already $1$ for $n\ge1$. Induction thus identifies the tracked zero as precisely the $i$th positive root of the row.

## Verification

Extract the project and run lake update. Then run lake build. BalaLimits.rate_converges and joint verify convergence of the normalization and functions. Theorems separated and unbounded describe the zeros. Ordered indexes the first zero by zero. Theorems first_phi, fixed_index and successive_limits give the first zero, the individual limits and their separation.

## Source and scope

Peter Bala · 2013-04-09 · [OEIS A224069](https://oeis.org/A224069) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A224/A224069.seq). This answers the fixed-index question in the [formulas of A224069](https://oeis.org/A224069#FORMULA) with the ordering restricted to positive real roots. The deformed exponential has an established zero theory, see [Wang and Zhang](https://arxiv.org/abs/1709.04357). [Ralaivaosaona, page 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol225-aofa2022/LIPIcs.AofA.2022.17/LIPIcs.AofA.2022.17.pdf#page=2), also discusses this function and its first positive zero in the enumeration of acyclic digraphs. Here we derive the required limits and ordering from the row recursion. This note has not been peer reviewed and makes no claim of priority.
