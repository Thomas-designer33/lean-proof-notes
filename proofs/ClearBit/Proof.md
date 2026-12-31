# The first clear bit and a single run of ones

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Given a nonnegative integer $n$, find the smallest positive $m$ sharing no set bit with it. Michel Marcus suggested the largest power of two dividing $n+1$. There is a description of all admissible $m$ at once.

## Strip the low bits together

Write $D(x,y)$ when the bitwise AND is zero. If $x$ is odd, the last bit of $y$ must vanish. Removing both last bits gives an equivalent condition. Iterating $k$ times when $n+1=2^k l$ gives

$$D(n,m)\iff \exists u,\quad m=2^ku\quad\text{and}\quad D(l-1,u).$$

For odd $l$, the number $l-1$ is even, so $u=1$ works. Every admissible positive integer is a multiple of $2^k$, proving minimality.

## Restore the multiple condition

The original problem also requires $m$ to be a multiple of $n$. Suppose $n=2^r(2^w-1)$ with $w>0$, so its binary expansion has a single run of ones. Write $m=nj$ and shift both numbers right by $r$ places. The equivalence above now requires $2^w$ to divide $(2^w-1)j$.

Consecutive integers are coprime. The permitted positive multipliers are exactly the positive multiples of $2^w$, and the least $m$ equals $2^w n$.

## Verification

Extract the project and run lake update. Then run lake build. ClearBit.split gives the equivalence, marcus proves the unrestricted conjecture, and multiplier and leastMultiple cover a single run.

## Source and scope

Paul Tek · 2015-09-05 · [OEIS A261892](https://oeis.org/A261892) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A261/A261892.seq). See the comment on [A261892](https://oeis.org/A261892#COMMENTS), [A006519](https://oeis.org/A006519) and the multiplier sequence [A261891](https://oeis.org/A261891). The solution with the additional multiple condition covers the single-run family. This note has not been peer reviewed and makes no claim of priority.
