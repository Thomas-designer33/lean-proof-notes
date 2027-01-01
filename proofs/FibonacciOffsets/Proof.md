# The last new factor of the Fibonacci word

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

How much of the Fibonacci word must we read to see every length-$n$ factor? The answer is the position of the $n$th word ending in one in another ordering. We prove the empirical identity recorded by Rémy Sigrist in A399022 and determine the entire row of first occurrences.

## Two intervals give the whole row

Put $b_k=F_{k+2}$, starting with $1,2,3,5,8,\ldots$. The Fibonacci word is the limit of $W_0=0$, $W_1=01$, $W_{k+2}=W_{k+1}W_k$. Keep the earliest start of each distinct length-$n$ factor, measured from zero. In increasing order these are $T(n,0),\ldots,T(n,n)$.

For $n\ge1$ choose the unique $k$ with $b_k\le n<b_{k+1}$. The row consists precisely of the integers in these two half-open intervals.

$$[0,b_k)\ \cup\ [b_{k+2}-n-1,b_{k+1}).$$

The last new factor therefore starts at $b_{k+1}-1$. The shortest prefix containing every factor has length

$$T(n,n)+n=n+b_{k+1}-1=\mathrm{A344953}(n).$$

For $n=10$ the first starts are $0$ through $7$ and $10$ through $12$. The last new factor occupies offsets $12$ through $21$, so we need $22$ letters.

## Swapping two blocks changes only the end

Interchanging $W_k$ and $W_{k+1}$ swaps only the last two letters, which are distinct. For $k=0$ compare $001$ and $010$. Both concatenations at the next step start with $W_{k+1}$. Removing it leaves the preceding pair in reverse order.

Write $f$ for the infinite word. Compare the letters at offset $b_k+i$ in $W_{k+2}=W_{k+1}W_k$ and its exchanged version. This gives

$$f_i=f_{b_k+i}\quad(0\le i<b_{k+1}-2),\qquad f_{b_{k+1}-2}\ne f_{b_{k+2}-2}.$$

Consequently a start $s\ge b_k$ with $s+n+2\le b_{k+2}$ can move back by $b_k$ without changing its factor. This removes the gap between the two intervals. If $s\ge b_{k+1}$, choose $\ell$ with $b_\ell\le s<b_{\ell+1}$. Then $n<b_\ell$ gives $s+n+2\le b_{\ell+2}$, so again the factor occurs earlier.

## Why every remaining start is needed

Choose $k$ large enough that the common part above has at least $n$ letters. Take the last $n$ letters just before the first mismatch. The same factor now has two distinct right extensions. Every factor has at least one right extension, so each unit increase in length increases the number of factors by at least one.

Beginning with the unique empty factor, we need at least $n+1$ starts. The two intervals contain exactly $b_k+b_{k+1}-(b_{k+2}-n-1)=n+1$ integers, so every one must occur.

## Last letters in the other ordering

In Clark Kimberling’s A341258, positions start at one. The first words are $0,1$. Write $\varphi=(1+\sqrt5)/2$. Prepending $0$ or $1$ to the word at position $m$ gives words at the respective positions

$$C_\varphi(m),\quad C_{\varphi+1}(m),\qquad C_r(m)=\lfloor(m+1)r\rfloor.$$

The two Beatty sequences are complementary. Every position above two comes from an earlier position and retains its last letter. We claim that the word at $m$ ends in one exactly when

$$m+1\in \bigcup_{j\ge0}[b_{j+1},2b_j).$$

The first interval is empty. Position one fails the test and position two passes. It remains to show that both prefix operations preserve it.

## Both endpoints move together

Set $e_j=b_j\varphi-b_{j+1}$. The identity $\varphi^2=\varphi+1$ gives $e_{j+1}=-(\varphi-1)e_j$. Using $8/5<\varphi<13/8$ and starting with $e_0=\varphi-2$ yields

$$-2/5<e_j<1/4.$$

Take $(r,d)=(\varphi,1)$ or $(\varphi+1,2)$. Both give $rb_j-b_{j+d}=e_j$. For $c=1,2$ put $x=cb_j$, $y=cb_{j+d}$. Then $-1\le rx-y<r-1$, so the integer threshold survives rounding.

$$C_r(m)+1\ge y\quad\Longleftrightarrow\quad m+1\ge x.$$

Indeed $r(x-1)<y-1\le rx$. When $m+1$ lies in $[b_{j+1},b_{j+2})$, the new position plus one lies in the corresponding interval with index increased by $d$, on the same side of the transported cut $2b_j$. This proves the last-letter test.

Finally, as $n$ runs through $[b_k,b_{k+1})$, the values $n+b_{k+1}$ run through $[b_{k+2},2b_{k+1})$ exactly once. Subtracting one lists all the positions in A344953 in order, precisely the shortest prefix lengths found above.

## Verification

Extract the project and run lake update. Then run lake build. Theorems FibonacciOffsets.row_formula and row_size determine the row and its size. Theorem ends_iff proves the last-letter test and position_formula gives the nth position. Theorem sigrist compares the two sides defined using Nat.nth.

## Source and scope

Rémy Sigrist · 2026-08-16 · [OEIS A399022](https://oeis.org/A399022) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A399/A399022.seq). The question is from Rémy Sigrist’s [A399022](https://oeis.org/A399022#FORMULA). See the [Fibonacci word](https://oeis.org/A003849), Clark Kimberling’s [induced order](https://oeis.org/A341258#COMMENTS) and [positions of words ending in one](https://oeis.org/A344953). The target is the identity linking the two enumerations. Beatty complementarity uses Rayleigh’s theorem in mathlib. This note has not been peer reviewed and makes no claim of priority.
