# Move one unit to the next digit

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

For a positive integer $n$, let $a(n)$ be the least $k>n$ with the same digit sum as $n$ in some common base. Sigrist conjectured that $a(n)/n$ tends to one. We prove a stronger bound. If the gap $g=a(n)-n$ exceeds eighteen, then $(g-3)^3\le64n$.

## What can block the move

In base $b$, transfer one unit from the last digit to the digit immediately to its left. The number increases by $b-1$ and the digit sum stays fixed. Two obstructions are possible. A zero last digit means $b\mid n$. If the next digit is full, a multiple of $b^2$ lies just ahead, so

$$n<m b^2\le n+b\quad\text{for some }m\ge1.$$

Take $B\ge16$ with $64n<B^3$. Among the four integers in $[B,B+3]$, the two obstructions can cover at most two and one respectively.

## Three close divisors are impossible

Suppose $x<y<z$ all divide $n$. Write $n=zq$. Then $y\mid(z-y)q$, so write $(z-y)q=yt$. From $x\mid zyt$ subtract $x$ from both factors to get $x\mid(z-x)(y-x)t$. All factors are positive. Hence

$$B^3\le xyz\le (z-x)(y-x)(z-y)n\le27n,$$

contrary to $64n<B^3$.

## Two square multiples cannot both be close

Suppose $B\le b<c\le B+3$ and $m b^2,k c^2$ both lie in their respective short intervals. We must have $k<m$, since otherwise they differ by at least $c^2-b^2>c$. Also $kB^2\le n+B+3$, so $16k\le B$ by $B\ge16$. It follows that

$$m b^2-k c^2\ge b^2-k(c^2-b^2)\ge B^2-8Bk\ge B^2/2>b.$$

This too is impossible. Some base therefore permits the move, giving $g\le B+2$. If $g>18$ and $(g-3)^3>64n$, choose $B=g-3$ for a contradiction. Thus $g=O(n^{1/3})$, which implies the conjecture.

## Verification

Extract the project and run lake update. Then run lake build. DigitTransfer.transfer verifies the digit sum, noThree and noTwo control the obstructions, least verifies minimality, cubic proves the gap bound and A287076 proves the limit.

## Source and scope

Rémy Sigrist · 2017-05-19 · [OEIS A287076](https://oeis.org/A287076) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A287/A287076.seq). See the [asymptotic conjecture in the source record](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A287/A287076.seq). The estimate allows unbounded gaps. No optimality of the exponent is claimed. This note has not been peer reviewed and makes no claim of priority.
