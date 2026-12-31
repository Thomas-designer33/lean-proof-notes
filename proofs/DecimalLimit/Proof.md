# Why the digit sum stops at 39

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Write $s$ for the decimal digit sum. If $0\le k\le n^2$ and $s(nk)=n$, then $n\le39$. The bound is attained since $39\cdot1282=49998$ has digit sum $39$ and $1282\le39^2$.

## From length to the leading digit

Put $x=nk\le n^3$. Begin with Robert Israel’s estimate. If $n$ has $d\ge3$ digits, the sum for $x$ is at most $27d<10^{d-1}\le n$. The strict inequality follows by induction from $d=3$.

For $46\le n<100$, start at $46^3<100000$ and use the following cubic bound to get $n^3<100000(n-45)$. Hence $s(x)\le45+\lfloor x/100000\rfloor<n$.

$$n^3-a^3=(n-a)(n^2+na+a^2)\le3b^2(n-a)\quad(a\le n\le b).$$

## What a missing digit unit costs

It remains to exclude $40\le n\le45$. For $n=40$ the final zero leaves at most 36 from the other four digits. Now $41\le n\le45$. Write $x=10000t+u$ with $0\le u<10000$. Then $s(x)=n$ implies $t\ge n-36$.

Going from 9999 to $u$ loses a total of $36+t-n$ digit units. Each unit costs at most 1000 in value, so

$$x\ge10000t+9999-1000(36+t-n)=9000t+1000n-26001.$$

## Four forced nines

If $t\ge n-35$, then $x\ge10000n-341001$. At 41 this bound is 68999, already above $41^3=68921$, and the cubic slope stays at most $3\cdot45^2<10000$. Thus $t=n-36$, forcing four trailing nines.

$$x=10000n-350001,\qquad n\mid350001.$$

Starting instead at 43, the inequality $43^3<79999$ excludes the rest with $n\ge43$. Divisibility forces $n$ to be odd, leaving 41, yet $350001$ leaves remainder 25 modulo 41.

## Verification

Extract the project and run lake update. Then run lake build. DecimalLimit.threeDigits formalizes the length bound, deficit gives the cost inequality, and cutoff and sharp establish the maximum.

## Source and scope

Jordan G. Fischer · 2016-02-15 · [OEIS A268864](https://oeis.org/A268864) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A268/A268864.seq). See [A268864](https://oeis.org/A268864#COMMENTS). The entry reports a computational check below 100 and Israel’s proof for large inputs. Here the smaller range also has an inequality proof. This note has not been peer reviewed and makes no claim of priority.
