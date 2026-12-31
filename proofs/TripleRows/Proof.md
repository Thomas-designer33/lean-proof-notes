# Removing one number from each block of seven

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Each round takes the two smallest unused positive integers $a_n,b_n$ in order, then inserts a weighted sum $c_n$. Interlacing the first two sequences reduces six empirical bounds in two versions to a single count.

## One missing number

Start at zero. The rules are $c_n=2a_n+b_n$ and $c_n=a_n+2b_n$. Put $X_{2n}=a_n$ and $X_{2n+1}=b_n$. The minimum rule makes $X$ strictly increasing, so $a,b$ grow by at least two per step and $c$ by at least six. Since $c_n>b_n$, the third sequence is disjoint from $X$. Each positive integer is eventually used.

Write $C_q=c_q-7q$. If $3\le C_q\le6$, any preceding third-column term is at most $7q$ and the next is at least $7q+9$. Of the seven integers starting at $7q+1$, only position $C_q$ is missing from $X$. Counting earlier entries gives

$$X_{6q+j}=7q+j+1+[j+1\ge C_q]\quad(0\le j<6).$$

## Reducing the index by a factor of three

Put $n=3q+r$ with $0\le r<3$ and let $u=[2r+1\ge C_q]$, $v=[2r+2\ge C_q]$. The two errors and the third-column offset are

$$\begin{aligned}3a_n-7n&=3-r+3u,\\3b_n-7n&=6-r+3v,\\C_n&=4-r+2u+v\quad\text{or}\quad5-r+u+2v.\end{aligned}$$

Initially $a_0=1,b_0=2$, so $C_0$ is four or five respectively. For $n>0$, we have $q<n$ and use strong induction. If $v=0$ then $r\le1$. If $u=1$ then $r\ge1$, and under the second rule $C_q\ge4$ even forces $r\ge2$. Together with $u\le v$ these yield the bounds below and preserve the required range of $C$.

$$\begin{array}{c|ccc}c_n&3a_n-7n&3b_n-7n&c_n-7n\\\hline 2a_n+b_n &[1,5]&[5,8]&[3,6]\\a_n+2b_n &[1,4]&[5,8]&[4,6]\end{array}$$

## Verification

Extract the project and run lake update. Then run lake build. TripleRows.partition derives complementarity from the minimum rule. See row for the block formula and A304497 and A304500 for the two conclusions.

## Source and scope

Clark Kimberling · 2018-05-16 · [OEIS A304497](https://oeis.org/A304497) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A304/A304497.seq). The second rule is [A304500](https://oeis.org/A304500). [Kimberling and Moses, p. 107](https://www.fq.math.ca/Papers1/57-5/kimberling-moses.pdf#page=12) discuss this type of extension. The weights here follow the definitions in the respective OEIS entries. This note has not been peer reviewed and makes no claim of priority.
