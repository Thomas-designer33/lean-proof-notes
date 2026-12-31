# Counting squares leads to a circle

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Count the squares in a row of rectangles and use the counts as polynomial coefficients. Every root lies on the unit circle, even after replacing each coefficient by its reciprocal.

## Two conjectures

Entry $k$ of row $n$ counts axis-aligned squares in a $(k+1)\times(n-k+1)$ grid. Group them by side length $j+1$ and put $h=\min(k,n-k)$.

$$c_k=\sum_{j=0}^h(k+1-j)(n-k+1-j)=\frac{(3n+3-4h)(h+1)(h+2)}{6}.$$

Write $P(z)=\sum_{k=0}^n c_kz^k$. The questions ask about $P$ and $\sum_{k=0}^n z^k/c_k$. The counts increase toward the middle, so the theorem for symmetric decreasing coefficients in the previous note handles the reciprocal case.

## Two geometric sums

Take $p=\lfloor(n+1)/2\rfloor$ and $q=n+1-p$. Use the two sums

$$G_m=\sum_{j=0}^m z^j,\qquad D_m=\sum_{j=0}^m(m-2j)z^j=mG_m-2zG_m'.$$

Subtract adjacent coefficients, including the two endpoints. The coefficient of $z^k$ in $(1-z)P$ is $(n+1-2k)(1+\min(k,n+1-k))$. The second factor counts pairs $i+j=k$ with $0\le i\le p$, $0\le j\le q$. Consequently

$$(1-z)P(z)=D_pG_q+G_pD_q.$$

## Where strictness enters

Inside the unit disk $G_m$ is nonzero. Expand using $(1-z)G_m=1-z^{m+1}$ and $(1-z)D_m=(m+1)(1+z^{m+1})-(1+z)G_m$.

$$\begin{aligned}|1-z|^2\operatorname{Re}(D_m\overline{G_m})&=(1-|z|^2)\left((m+1)\sum_{j=0}^m|z|^{2j}-|G_m|^2\right)\\&=(1-|z|^2)\sum_{0\le i<j\le m}|z^i-z^j|^2.\end{aligned}$$

For $m\ge1$ the final sum contains $|1-z|^2>0$. Thus $D_p/G_p+D_q/G_q$ has positive real part since $q\ge1$. There are no interior roots, and reciprocal symmetry rules out exterior ones.

## Verification

Extract the project and run lake update. Squares.count_form starts with the square count and covers both polynomials. Squares.variance uses the equivalent sum of squared distances from the mean.

## Source and scope

Peter Bala · 2026-12-06 · [OEIS A115262](https://oeis.org/A115262) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A115/A115262.seq). The entry asks both questions separately. This note treats them together. This note has not been peer reviewed and makes no claim of priority.
