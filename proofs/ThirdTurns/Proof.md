# Three ratio limits with product eight

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Shifting the complementary subscript by one changes the limits of all three ratio subsequences. We enclose six limits for two recurrences, with the residue class specified in each case.

## Rescaling every three steps

Use strictly increasing sequences partitioning the positive integers, indexed from zero with $a_0=1,a_1=3,a_2=5$. Write $a_{n+3}=8a_n+b_{n+s}$. Take $s=2$ in [A295064](https://oeis.org/A295064) and $s=1$ in [A295065](https://oeis.org/A295065).

Put $z=1/8$. Dividing by successive powers of eight and telescoping along one residue class gives

$$X_r=\lim_{n\to\infty}z^n a_{r+3n}=a_r+zW_{r+s},\quad W_t=\sum_{j\ge0}b_{t+3j}z^j.$$

Since $X_3=8X_0$, the three ratio limits multiply to eight.

$$\frac{X_1}{X_0}\cdot\frac{X_2}{X_1}\cdot\frac{8X_0}{X_2}=8.$$

## Six open intervals

Complementarity gives $b_1=4,b_2=6,b_3=7$. The pair $(a_3,a_4)$ is $(14,31)$ for $s=2$ and $(12,30)$ for $s=1$. Subsequent gaps of $a$ are at least two. Set $K_i=\max(0,\lceil (a_i-i-t-1)/3\rceil)$. The count in [Note 96](https://power-series-lean-notes.sparseridge256.chatgpt.site/RankSeries-en.html#tail) gives, for stride three,

$$0\le W_t-\frac{t+1}{1-z}-\frac{3z}{(1-z)^2}-\sum_{i<4}\frac{z^{K_i}}{1-z}\le\frac{3z^{K_4}}{(1-z)^2}.$$

This also proves convergence. Substituting in the ratios of positive quantities gives these intervals for the limits of $a_{n+1}/a_n$. The column is the remainder of $n$ modulo three.

$$\begin{array}{c|ccc}s&0&1&2\\\hline 2&(2.11685,2.11686)&(1.52808,1.52809)&(2.47315,2.47316)\\1&(2.37498,2.37499)&(1.54656,1.54657)&(2.17801,2.17802)\end{array}$$

## Verification

Extract the project and run lake update. Then run lake build. ThirdTurns.assemble proves the product identity. A295064 and A295065 package convergence, product and rational bounds together.

## Source and scope

Clark Kimberling · 2017-11-19 · [OEIS A295064](https://oeis.org/A295064) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A295/A295064.seq). The second set of predictions is in [A295065](https://oeis.org/A295065). Each row assumes the increasing complementary solution in the corresponding problem. This note has not been peer reviewed and makes no claim of priority.
