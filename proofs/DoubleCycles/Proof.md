# Parity limits on opposite sides of the geometric mean

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The two recurrences have the same leading term. Shifting the complementary term by a single index moves the even ratio limit across $\sqrt2$. The geometric mean of the two parity limits remains exactly $\sqrt2$.

## A recurrence of stride two

Take strictly increasing sequences partitioning the positive integers with $a_0=1,a_1=3,b_0=2$. Set $a_{n+2}=2a_n+b_{n+s}$. Use $s=1$ for [A295066](https://oeis.org/A295066) and $s=0$ for [A295067](https://oeis.org/A295067).

Telescope along each parity class. Writing $X_r$ for the limit of $a_{2n+r}/2^n$, the convergence bound below gives

$$X_r=a_r+\frac12W_{r+s},\qquad W_t=\sum_{j\ge0}\frac{b_{t+2j}}{2^j}.$$

The even and odd consecutive ratios tend to $X_1/X_0$ and $2X_0/X_1$. Their product is two, so locating one relative to $\sqrt2$ places the other as well.

## How the complementary term affects the ratios

The position $a_i$ affects $W_t$ starting at step $K_i=\max(0,\lceil(a_i-i-t-1)/2\rceil)$. Since $a$ grows by at least three per step from its third term, the [rank estimate](https://power-series-lean-notes.sparseridge256.chatgpt.site/RankSeries-en.html#tail) gives

$$0\le W_t-2(t+1)-4-2\sum_{i<J}2^{-K_i}\le8\cdot2^{-K_J}.$$

The first split is already decisive for the initial ranks. With $s=1$, $b_1=4$ forces $a_2=6$. With $s=0$, $a_2=4$ forces $b_1=5$. The rank relation $a_i\le i+t+1\iff b_t>i+t+1$ gives the truncation points used below.

$$\begin{array}{c|c|cc}s&(J,a_J)&X_1/X_0&2X_0/X_1\\\hline1&(6,47)&(1.3940,1.3941)&(1.4346,1.4347)\\0&(7,67)&(1.6718,1.6719)&(1.1963,1.1964)\end{array}$$

Both rows verify the two predicted decimal prefixes and identify the parity associated with each.

## Verification

Extract the project and run lake update. Then run lake build. DoubleCycles.A295066 and A295067 prove the two rows. RankSeries.two converts normalized limits to ratio limits.

## Source and scope

Clark Kimberling · 2017-11-19 · [OEIS A295066](https://oeis.org/A295066) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A295/A295066.seq). See also the [comments on A295067](https://oeis.org/A295067). We assume the stated increasing complementary solutions. Interval endpoints are exact rational numbers. This note has not been peer reviewed and makes no claim of priority.
