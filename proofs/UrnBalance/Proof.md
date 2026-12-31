# How long until the two bins balance?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Put all $2n$ balls in one bin. At each step choose a ball uniformly from all the balls and move it to the other bin. Stop when both bins hold $n$ balls. Write $E_n$ for the mean time. An averaging identity gives the exact answer. We then bound the error at every order of the expansion proposed by Jon E. Schoenfield.

## Removing the time limit

Let $N=2n$ and let $k$ count the balls in the initially empty bin. Let $f_t(k)$ be the expected number of moves made with at most $t$ steps left. Start with $f_0=0$ and set the value at $k=n$ to zero. For $k<n$ condition on the next move.

$$f_{t+1}(k)=1+\frac{(N-k)f_t(k+1)+k f_t(k-1)}{N}.$$

At $k=0$ omit the term of weight zero. To find an upper bound, introduce normalized differences $d_N$ and their partial sums $S_N$.

$$d_N(0)=0,\qquad (N-k)d_N(k+1)=1+k\,d_N(k),\qquad S_N(m)=\sum_{i=1}^m d_N(i).$$

Substitution shows that $N(S_N(n)-S_N(k))$ is nonnegative for $0\le k\le n$ and is a fixed point of the update. The update preserves order, so $f_t$ increases and stays below this bound. For the first balancing time $T$, the variables $\min(T,t)$ increase to $T$. Monotone convergence identifies the limiting mean with the expectation of $T$. This limit is a fixed point too. Successive differences and the zero boundary value determine it, giving $E_n=N S_N(n)$.

## Add one ball, then another

Compare the recurrences for two successive urn sizes. Averaging two neighboring differences for the larger urn gives the difference for the smaller one. For $0\le m\le N$, summing over $i=1,\ldots,m$ leaves just two boundary terms.

$$2d_N(i)=d_{N+1}(i)+d_{N+1}(i+1),\qquad 1\le i\le N.$$

$$2S_N(m)=2S_{N+1}(m)+d_{N+1}(m+1)-d_{N+1}(1).$$

The first identity follows by induction from $i=1$. At the center the recurrence also gives $d_{2n+1}(n+1)=d_{2n+2}(n+1)+d_{2n+2}(1)$. Use the sum identity with $m=n$ for $N=2n$ and $N=2n+1$ to obtain

$$2S_{2n+2}(n+1)-2S_{2n}(n)=\frac{1}{2n+1}.$$

$$E_n=n\sum_{i=1}^n\frac1{2i-1}=n\left(H_{2n}-\frac{H_n}{2}\right).$$

## One derivative term survives

Let $B_j(t)$ denote the Bernoulli polynomials and put $B_j=B_j(0)$. For $m\ge1$ and $x>0$ correct the logarithm on the unit interval. Since $B_j'=jB_{j-1}$, consecutive derivative terms cancel.

$$G_m(x,t)=\log(x+t)-\sum_{j=1}^m\frac{B_j(t)}{j(x+t)^j},\qquad \partial_t G_m(x,t)=\frac{B_m(t)}{(x+t)^{m+1}}.$$

Set $R_m(n)=H_n-G_m(n,0)$. The endpoint values agree except for $B_1$, whose unit jump absorbs the harmonic increment. By the mean value theorem there is a $t$ with $0<t<1$ such that

$$R_m(n)-R_m(n+1)=\frac{B_m(t)}{(n+t)^{m+1}}.$$

The numerator is bounded on the closed interval. For $n\ge1$ the right side below telescopes. Using $R_m(n)\to\gamma$ yields $R_m(n)-\gamma=O(n^{-m})$. Apply this one order higher and move the last term back to improve the bound to $O(n^{-m-1})$.

$$\frac1{n^{m+1}}\le2\left(\frac1{n^m}-\frac1{(n+1)^m}\right).$$

## Recovering every coefficient

Take $m=2r+1$ and substitute into the exact mean. The two contributions from $B_1$ cancel, and all higher odd Bernoulli numbers vanish. For each integer $r\ge0$ put

$$c_j=\frac{B_{2j}(2^{2j-1}-1)}{j\,2^{2j+1}}\quad(j\ge1),\qquad P_r(n)=\frac n2\log n+\left(\log2+\frac\gamma2\right)n+\sum_{j=1}^r\frac{c_j}{n^{2j-1}}.$$

A single constant $K_r$ works for all $n\ge1$. Taking one further term recovers the next coefficient as a limit.

$$|E_n-P_r(n)|\le\frac{K_r}{n^{2r+1}},\qquad\lim_{n\to\infty}n^{2r+1}(E_n-P_r(n))=c_{r+1}.$$

The order stays fixed as the number of balls grows. No convergence of the infinite series is assumed.

## Verification

Extract the project and run lake update. Then run lake build. UrnBalance.capped_limit and exactMean derive the mean from finite horizons. Theorem derivative gives the cancellation. Theorems allOrders and coefficientLimit give the error bounds and limits.

## Source and scope

Aaron Clark & Stephen Gueble · 2014-04-19 · [OEIS A233470](https://oeis.org/A233470) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A233/A233470.seq). This addresses the [asymptotic observation](https://oeis.org/A233470#COMMENTS) for the ratio of A233470 to [A234600](https://oeis.org/A234600). Lean defines the expectation by the supremum of finite-horizon means. For the known exact formula see [Stenlund and Wan, (23) and Remark 8](https://cs.uwaterloo.ca/journals/JIS/VOL22/Wan/wan2.pdf#page=8). The expansion also follows from [DLMF 5.4.14](https://dlmf.nist.gov/5.4#E14) and [5.11.2](https://dlmf.nist.gov/5.11#E2). This note has not been peer reviewed and makes no claim of priority.
