# An extra complementary term reverses the order of two limits

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Start with $a_0=1,a_1=3$. Replacing $b_n$ in the recurrence by $b_n+b_{n+1}$ moves the even limit from above two to below two. Each of the four limits lies in a rational interval of width one ten-thousandth.

## A common weighted sum

The zero-indexed increasing sequences partition the positive integers. Write $a_{n+2}=4a_n+c_n$. In the first problem $c_n=b_n$. In the second, [A295063](https://oeis.org/A295063), $c_n=b_n+b_{n+1}$. Put

$$W_t=\sum_{j\ge0}\frac{b_{t+2j}}{4^j}.$$

Telescope along each parity class. The limits $X,Y$ of $a_{2n}/4^n$ and $a_{2n+1}/4^n$ satisfy

$$\begin{array}{c|cc}c_n&4(X-1)&4(Y-3)\\\hline b_n&W_0&W_1\\ b_n+b_{n+1}&W_0+W_1&W_1+W_2\end{array}$$

Thus $a_{n+1}/a_n$ tends to $Y/X$ for even $n$ and $4X/Y$ for odd $n$. Their product is always four.

## Why the enclosures are narrow

In both cases $b_0=2,b_1=4,b_2=5$. The first gives $a_2=6,a_3=16,a_4=29$, the second $a_2=10,a_3=21$. Subsequent gaps are at least two, so apply the [remainder bound of Note 96](https://power-series-lean-notes.sparseridge256.chatgpt.site/RankSeries-en.html#tail) with $J=4,3$ respectively.

Specifically put $K_i=\max(0,\lceil(a_i-i-t-1)/2\rceil)$. After removing the linear term and the first $J$ hole contributions from $W_t$, the remainder satisfies

$$0\le W_t-\frac{4(t+1)}3-\frac89-\frac43\sum_{i<J}4^{-K_i}\le\frac{32}9\,4^{-K_J}.$$

Substitution and cross multiplication give the open intervals below, without floating-point rounding.

$$\begin{array}{c|cc}&Y/X&4X/Y\\\hline\text{A295062}&(2.3274,2.3275)&(1.7186,1.7187)\\\text{A295063}&(1.8263,1.8264)&(2.1901,2.1902)\end{array}$$

## Verification

Extract the project and run lake update. Then run lake build. FourthRatios.A295062 and A295063 give the two rows. Theorem sumOfTwo proves the limit formula with two summands.

## Source and scope

Clark Kimberling · 2017-11-18 · [OEIS A295062](https://oeis.org/A295062) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A295/A295062.seq). See the [source record for A295063](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A295/A295063.seq). Both results assume increasing complementary solutions as in the entries. This note has not been peer reviewed and makes no claim of priority.
