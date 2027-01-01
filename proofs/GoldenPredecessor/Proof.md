# Delete the last summand to find the previous smaller value

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Write a positive integer as a sum of odd-indexed Fibonacci numbers, always taking the largest one that fits. Delete the last summand. The sum that remains is A395009. This proves the proposed zero set and gives the exact time to reach zero under iteration.

## The predecessor of a fractional part

Let $x$ be positive and irrational and let $f(n)=\{nx\}$ be the fractional part. For $n>0$, look left from $n$ until a strictly smaller fractional part appears. Its index is

$$a_x(n)=\max\{0\le j<n:f(j)<f(n)\},\qquad a_x(0)=0.$$

Since $f(0)=0$, the maximum exists. We call $L>0$ a record index if $a_x(L)=0$. Its fractional part is smaller than at every earlier positive index, since the fractional parts are distinct.

For $x=\varphi=(1+\sqrt5)/2$ the records are exactly $1,2,5,13,34,\ldots$. For example, $38=34+2+2$. Removing the rightmost summand at each step gives $38\to36\to34\to0$. The same operation works with the record indices of any positive irrational.

## Bracketing the slope

Take nonnegative integers $P,Q$ and positive integers $L,U$ with

$$\frac PL<x<\frac QU,\qquad LQ-UP=1.$$

Put $\alpha=Lx-P>0$ and $\beta=Q-Ux>0$. Then $L\beta+U\alpha=1$, so $0<\alpha<1$ and $f(L)=\alpha$.

For $0<i<L$ the left side below is a positive integer.

$$iQ-U\lfloor ix\rfloor=i\beta+U f(i).$$

It is at least one, while $i\beta<L\beta$. Thus $f(i)>\alpha$, and $L$ is a record.

## Why the whole following block translates

For $0\le s<U$ set $t=\lfloor sx\rfloor+1$ and consider the two integers

$$\begin{aligned}u&=sQ-Ut=s\beta-U(1-f(s)),\\v&=Lt-sP=s\alpha+L(1-f(s)).\end{aligned}$$

Since $v>0$ we have $v\ge1$. But $Lu+Uv=s<U$, forcing $u\le-1$. Hence $U(1-f(s))\ge1+s\beta>U\alpha$. Addition does not cross an integer, so

$$f(L+s)=\alpha+f(s)\qquad(0\le s<U).$$

For $s>0$, position $L$ itself already supplies a smaller value. No earlier position can be the answer. Translation preserves every comparison in the block, giving

$$a_x(L)=0,\qquad a_x(L+s)=L+a_x(s)\quad(0<s<U).$$

## From records to a decomposition

For every $n\ge1$ such a bracket exists with $L\le n<L+U$. Start with the consecutive integers surrounding $x$. While $L+U\le n$, insert the mediant $(P+Q)/(L+U)$ and keep the side containing $x$. Irrationality excludes equality. The determinant stays one, the left denominator stays at most $n$, and the denominator sum strictly increases.

The recurrence makes $L$ the last record at most $n$. Write $n=L+s$. If $s=0$, remove the sole summand. Otherwise delete the last term of the decomposition of $s$ and put $L$ back. This deletes exactly the last summand of the full decomposition.

Each retained choice stays maximal when the remainder decreases, since it still fits. Thus the shortened decomposition is still greedy. Induction gives the number of summands as the first hitting time of zero.

## All records for the golden ratio

Take $L=F_{2k+1}$, $U=F_{2k+2}$, $P=U$, $Q=F_{2k+3}=L+U$. Cassini’s identity gives determinant one. Since $\psi=(1-\sqrt5)/2<0$, the alternating sign in the next identity gives the two strict inequalities.

$$F_{j+1}-\varphi F_j=\psi^j.$$

The intervals $[L,L+U)=[F_{2k+1},F_{2k+3})$ abut and cover the positive integers. Only the left endpoint is a record in each block. Hence

$$a_\varphi(n)=0\quad\Longleftrightarrow\quad \exists k\ge0,\ n=F_{2k+1}\qquad(n\ge1).$$

## Verification

Extract the project and run lake update. Then run lake build. Theorem GoldenPredecessor.sigrist proves the zero-set conjecture and block gives the full recurrence. Theorems erase_formula and steps apply to every positive irrational. Theorems odd_records and golden_rule specialize the decomposition and stopping time to the golden ratio.

## Source and scope

Rémy Sigrist · 2026-04-09 · [OEIS A395009](https://oeis.org/A395009) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A395/A395009.seq). The empirical observation is from Rémy Sigrist’s [A395009](https://oeis.org/A395009#FORMULA). [A001519](https://oeis.org/A001519) lists the odd-indexed Fibonacci numbers. We prove the bracketing properties directly and use mathlib for the golden-ratio power identity. This note has not been peer reviewed and makes no claim of priority.
