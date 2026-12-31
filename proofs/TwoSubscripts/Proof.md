# Two subscripts and four exact ranges

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Two increasing sequences partition the positive integers. One is a sum of two dilates of the other. Pairing remainders gives four exact ranges and identifies incorrect slopes in related entries.

## Complementarity turns rank into value

Index from zero and take $b_0=1$, $a_n=b_{hn}+b_{kn}$ with $1\le h<k$ and $d=h+k$. If exactly $i$ terms of $a$ precede $i+j+1$ and it is absent from $a$, then it equals $b_j$. Just count all smaller positive integers.

Write $a_q=(d+1)q+c_q$. Steps in $a$ are at least $d$. Whenever $c_q$ is two or three, the count gives

$$b_{dq+r}=(d+1)q+r+1+[r+1\ge c_q]\qquad(0\le r<d).$$

For $n>0$, divide $hn$ and $kn$ by $d$. Both quotients are smaller than $n$. The remainders sum to zero or $d$. In the former case both indicators vanish, giving $c_n=2$. In the latter at least one remainder is at least two, so at least one indicator is one and $c_n\in\{2,3\}$. Start the induction at $c_0=2$.

## Attaining the bounds

All intervals here are integer intervals, and every indicated value occurs.

$$\begin{aligned}a_n-(d+1)n&\in[2,3],\\db_n-(d+1)n&\in[d-1,2d-1],\\a_{n+1}-a_n&\in[d,d+2],\\kb_n-b_{kn}&\in[k-2,2k-2].\end{aligned}$$

The first two rows follow from the first block and $b_{d+1}=d+3$. For the third, $c_0=2,c_1=3,c_d=2$ give a rise and a fall. Without equal neighbors the values must alternate, forcing $d$ even. Then $k-h\ge2$ and the formula gives $c_2=3$, a contradiction.

The fourth bounds follow by combining the second at $n$ and $kn$. Since $k<d$, the block formula gives $b_{m+k}\le b_m+k+1$. The last expression can fall by at most one per step. It goes from its maximum at index one to its minimum at $d+1$ and cannot skip an integer between them.

## Which slopes need correction

For example [A304801](https://oeis.org/A304801) uses $(h,k)=(1,3)$. The slope is five, and $a_1=8$ already rules out four. The same correction to $h+k+1$ applies to [A304803](https://oeis.org/A304803), [A304805](https://oeis.org/A304805), [A304813](https://oeis.org/A304813) and [A304815](https://oeis.org/A304815). The identity $a_1=d+4$ rules out every smaller slope at once.

## Verification

Extract the project and run lake update. Then run lake build. TwoSubscripts.rangeA, rangeB, rangeGap and rangeDilation prove the four exact ranges. Theorem wrongSlope supplies the counterexamples.

## Source and scope

Clark Kimberling · 2018-05-19 · [OEIS A304799](https://oeis.org/A304799) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A304/A304799.seq). Prior work includes [Theorem 17 of Kimberling and Moses](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=13) and [Gupta's broader dilation result](https://projectdiderot.com/papers/9c4fa2e4-67bc-41e9-b6f1-4bbbf4d7ba6b). This independent formalization and correction assumes an increasing complementary solution. This note has not been peer reviewed and makes no claim of priority.
