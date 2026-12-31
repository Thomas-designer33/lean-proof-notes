# The first prefix skipped by triangular numbers

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Jon E. Schoenfield asked for the least positive integer that begins no triangular number of a prescribed length. We prove the even-length formula. With $X=10^m$ and $m\ge1$, the answer for $2m$ digits is $X/2+\lfloor\sqrt X+1/2\rfloor$.

## Shorter prefixes are guaranteed

Write $T_i=i(i+1)/2$. Padding a prefix $k$ to the required length gives an interval $[kB,(k+1)B)$ with $B$ a power of ten. When $2k\le B$, we have $T_B\ge kB$. The first triangular number reaching the lower endpoint has index at most $B$. Its final increment is at most $B$, so it cannot clear the entire interval.

For $k\le X/2$, the width is at least $X$. This covers all shorter prefixes and those of the same length up to $X/2$.

## A half interval of slack

Now write $k=X/2+s$. For $k<X$ the width is exactly $X$. Expanding the triangular number gives

$$T_{X+s}=(X/2+s)X+\frac{X+s(s+1)}2.$$

While $s(s+1)<X$ the displayed value lies inside the required interval. Let $j$ be the least nonnegative integer with $j(j+1)\ge X$. At $s=j$ the value reaches or passes the right endpoint. Its predecessor is still in the preceding interval, so this prefix is genuinely skipped.

## Why nearest-integer rounding appears

Since $j(j-1)<X\le j(j+1)$ and $X$ is integral, $(j-1/2)^2<X<(j+1/2)^2$. Hence $j$ is the nearest integer to $\sqrt X$. We also have $2j<X$, so the argument never crosses the prefix length boundary.

## Verification

Extract the project and run lake update. Then run lake build. TrianglePrefix.block identifies the width, nearest verifies the rounding, and evenLength proves both absence and minimality. The first argument of begins is the exclusive upper power of ten.

## Source and scope

Jon E. Schoenfield · 2015-05-03 · [OEIS A254313](https://oeis.org/A254313) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A254/A254313.seq). See the conjectures at [A254313](https://oeis.org/A254313#FORMULA). This note handles all even lengths. Odd lengths require a separate rounding argument. This note has not been peer reviewed and makes no claim of priority.
