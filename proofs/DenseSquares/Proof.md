# How many zeros suffice for a square with many ones?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Fix $n\ge3$ with $n\ne4$. Can we construct a square with exactly $n$ ones and $m$ zeros in binary for every sufficiently large $m$? Existence was already known. We give a sublinear bound. Either $m\ge n$ or $m^3\ge256n^2$ suffices, so the least threshold is $O(n^{2/3})$.

## Length and parity suffice

Write $w$ for the binary digit sum and $L$ for the length without leading zeros. If a square has $n$ ones and length at most $n+m$ of the same parity as $n+m$, a power of four appends exactly the missing zeros.

First suppose $m\ge n$. For even length use $(2^n-1)^2$, with $n$ ones in $2n$ positions. For odd length the [preceding note](https://power-series-lean-notes.sparseridge256.chatgpt.site/SquareWeight-en.html) gives $y<2^{\lfloor n/2\rfloor}$ with $w(y)+w(y^2)=n-1$. Explicitly, set $j=\lfloor n/2\rfloor$. Take $y=2^j-1$ for odd $n$ and $y=2^j-3$ for even $n$. The three blocks below are disjoint and have total binary length $2n+1$.

$$(2^n+y)^2=2^{2n}+2^n(2y)+y^2.$$

## Making long runs of ones by borrowing

Take $p\ge4$ and set $B=2^k$. To fill most binary positions with ones, arrange for many coefficients of a square to be small negative numbers. After borrowing they lie close to $B$. Put $a=A2^r$ and $b=2^t$ with $A$ equal to three or five, $p\le r,t\le2p$ and $k\ge6p$.

$$X=aB^{p+1}-(B+B^2+\cdots+B^p)+b.$$

In increasing order, the bottom, middle and top entries of $X^2$ are $b^2,2ab+p-1,a^2-1$. Each intervening run contains $p$ entries. Write $e_i$ for one at $i=0$ and zero elsewhere. The entries at offset $i$ in the two runs are

$$B-1-2b+i+e_i,\qquad B-1-2a+(p-1-i)+e_i,\qquad 0\le i<p.$$

The squared geometric sum has triangular coefficients. The first entry in each run has no incoming borrow, accounting for $e_i$. The bounds keep every lower entry in $[0,B)$, and the top may be read as one final block.

## A linear equation for the count

Count each block by $w(B-1-u)=k-w(u)$. The first run loses $t+1-w(\max(i-1,0))$ ones per entry relative to a full block. The second loses $r+2-w(p-2-i+e_i)$ except at its last entry, since $w(A-1)=1$. The last entry loses $w(A)$, exactly offset by a contribution from the middle.

$$F=1+w(A^2-1)+w(p-1)+\sum_{i=0}^{p-1}w(\max(i-1,0))+\sum_{i=0}^{p-2}w(p-2-i+e_i).$$

The top consists of $A^2-1$ followed by $2r$ ones. Thus $F$ depends only on $A,p$ and satisfies $F\le4p^2$ by $w(u)\le u$. Writing $W=w(X^2)$ and $T=L(X^2)$ gives

$$W+p(r+t)+3p-2=2pk+3r+F,\qquad T=2(p+1)k+2r+L(A^2-1).$$

## Hitting the target exactly

Choose $p=3h+1$ and suppose for now that $n\ge16p^2$. Use $A=3$ for even length and $A=5$ for odd length, since eight and twenty-four have lengths four and five. It remains to solve $W=n$. Put $N=n+3p-2-F$. Since $3(2h+1)=2p+1$, take

$$r=p+\big((2h+1)N\bmod p\big),\quad q=\frac{N-3r}{p},\quad t=p+\big((q+p+r)\bmod2\big),\quad k=\frac{q+r+t}{2}.$$

Then $p\le r<2p$ and $p\le t\le p+1$. Since $N\ge12p^2$, we have $q\ge10p$ and $k\ge6p$. Substitution gives $W=n$. Eliminating $2pk$ from the equations and using $r+t\le3p$ and $L(A^2-1)\le5$ yields

$$pT\le pn+n+3p^3+4p^2+9p\le pn+n+5p^3.$$

Thus $pm\ge n+5p^3$ ensures the required length and parity.

## Why the exponent is two thirds

The sufficient bound is $m\ge n/p+5p^2$. Balancing the two terms suggests taking $p$ near $n^{1/3}$. For $n\ge256$ choose the largest positive $p$ congruent to one modulo three with $4p^3\le n$. Then $p\ge4$, so

$$16p^2\le4p^3\le n<4(p+3)^3<22p^3.$$

If $m^3\ge256n^2$, comparison of cubes using $64\cdot256>729\cdot22$ gives $4pm\ge9n$, enough for $pm\ge n+5p^3$. When $n<256$ the same cubic condition already implies $m\ge n$. Consequently the least threshold $a(n)$ satisfies

$$a(n)\le n,\qquad \big(\max(a(n)-1,0)\big)^3<256n^2.$$

## Verification

Extract the project and run lake update. Then run lake build. DenseSquares.linearBound gives the linear bound. Theorems counts and budget count the bits and prove the tunable estimate. Theorems sublinear, threshold and anyFraction give the cubic condition, the least threshold bound and sufficiency of any fixed positive reciprocal eventually.

## Source and scope

N. J. A. Sloane · 2013-11-19 · [OEIS A231898](https://oeis.org/A231898) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A231/A231898.seq). The [original conjecture](https://oeis.org/A231898#COMMENTS) asks about finiteness at the remaining positive integers. An [earlier Lean proof by avivorly](https://github.com/lefttosolve2/open-math-agents/pull/31906) establishes existence. These quantitative bounds do not determine the exact threshold or revisit the exceptions one, two and four. This note has not been peer reviewed and makes no claim of priority.
