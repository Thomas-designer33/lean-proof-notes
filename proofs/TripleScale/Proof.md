# Subtracting the complementary term changes both predicted limits

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Three recurrences each have two convergent ratio subsequences whose limits multiply to three. The first two predictions hold, while both prefixes in A295140 require correction. The key is to prove from complementarity that subtraction leaves enough space between main terms.

## Why the gaps survive subtraction

The strictly increasing sequences $a,b$ partition the positive integers, starting at index zero. Consider [A295140](https://oeis.org/A295140), with $a_0=1,a_1=3$ and $a_{n+2}+b_n=3a_n+4$. Complementarity gives $a_2=5,a_3=9,a_4=13$. We claim all gaps from $a_1$ onwards are at least two.

Suppose $n\ge2$ and the gap bound holds through $a_{n+2}$. Then $a_{n+1}\ge2n+3$, so at least $n+1$ of the first $2n+2$ positive integers belong to $b$, giving $b_n\le2n+2$. If $b_{n+1}-b_n\ge3$, both $b_n+1,b_n+2$ belong to $a$ and are below $a_{n+2}\ge2n+5$, contrary to the known gaps. Subtraction now gives

$$a_{n+3}-a_{n+2}=3(a_{n+1}-a_n)-(b_{n+1}-b_n)\ge4.$$

## Limits for the three added terms

Write $a_{n+2}=3a_n+c_n$. The other two problems [A295138](https://oeis.org/A295138) and [A295139](https://oeis.org/A295139) start with $a_0=1,a_1=2$ and add positive complementary terms. Their gaps follow directly from the recurrence. For $r=0,1$ telescoping gives

$$X_r=\lim_{n\to\infty}\frac{a_{2n+r}}{3^n}=a_r+\frac13\sum_{j\ge0}\frac{c_{2j+r}}{3^j}.$$

Use the [rank bound in Note 96](https://power-series-lean-notes.sparseridge256.chatgpt.site/RankSeries-en.html#tail) at $(J,a_J)=(4,27),(5,37),(6,35)$ respectively. In the subtraction row the constant contributes $4\sum_{j\ge0}3^{-j}=6$ before subtracting the corresponding series for $b$. Taking ratios gives

$$\begin{array}{c|cc}c_n&X_1/X_0&3X_0/X_1\\\hline b_{n+1}&(1.4507,1.4508)&(2.0678,2.0679)\\ b_n&(1.5240,1.5241)&(1.9683,1.9684)\\4-b_n&(1.9892,1.9893)&(1.5081,1.5082)\end{array}$$

The columns refer to $a_{n+1}/a_n$ for even and odd $n$. Every convergent subsequence tends to one of the two values, so the last row rules out both proposed prefixes $1.40\ldots$ and $2.13\ldots$.

## Verification

Extract the project and run lake update. Then run lake build. TripleScale.negative handles gaps under subtraction. The three theorems named for the entries establish the rows. RankSeries.onlyTwo excludes other limits.

## Source and scope

Clark Kimberling · 2017-11-19 · [OEIS A295138](https://oeis.org/A295138) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A295/A295138.seq). The decimals are from the [A295140 source record](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A295/A295140.seq). The results concern increasing complementary solutions as specified in the entries. This note has not been peer reviewed and makes no claim of priority.
