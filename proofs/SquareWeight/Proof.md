# Counting the ones in a number and its square

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Write $w(n)$ for the number of ones in the binary expansion of $n$ and set $A(n)=w(n)+w(n^2)$. Starting at $n=0$, the range contains every nonnegative integer except one and three. For five and every target at least eight, there are infinitely many solutions even when $n$ must be odd.

## Why one and three are missing

Doubling appends a zero and appends two zeros to the square. Remove all factors of two from any positive input. An odd part of one gives a total of two. A larger odd part and its square each have distinct leading and trailing ones, giving at least four in all. Zero gives zero.

## Two nearly full binary blocks

Set $M_k=2^k-1$, a string of $k$ ones. For $1\le q\le2^k$ the two blocks below are complementary when written in $k$ positions each.

$$M_k q=(2^k-q)+2^k(q-1),\qquad w(M_kq)=k.$$

Setting $q=M_k$ gives $A(M_k)=2k$ for $k>0$, and zero handles $k=0$. This covers the even targets. For an odd target remove one more bit from a full block. With $Q_k=2^k-3$ and $k\ge3$,

$$Q_k^2=2^{k+1}Q_{k-1}+9.$$

Since $9<2^{k+1}$ the blocks are disjoint. There are $k-2$ ones in $Q_{k-1}$ and two in nine. Hence $w(Q_k)=k-1$ and $w(Q_k^2)=k$, giving $2k-1$. This constructs every odd target from five onward.

## Gaps of arbitrary length

Fix a positive integer $a$ and a positive odd integer $b$. Take $2^t$ larger than $b,b^2,2ab$, and put $b$ below $a$ with a gap. The square has three disjoint blocks. Doubling the cross term leaves its digit sum unchanged.

$$(b+2^ta)^2=b^2+2^t(2ab)+2^{2t}a^2,\qquad A(b+2^ta)=A(a)+A(b)+w(ab).$$

For a multiple $s=3k$ of three with $s\ge8$, take $a=Q_k,b=1$. The right side is $(2k-1)+2+(k-1)=3k$. If $s=5$ or $s\ge8$ and $3\nmid s$, choose

$$\ell=3-(s\bmod 3),\qquad k=\frac{s-2\ell}{3},\qquad a=M_k,\qquad b=M_\ell.$$

Now $1\le\ell\le k$. Complementarity gives $w(ab)=k$, so the total is $3k+2\ell=s$. Increasing $t$ gives arbitrarily large odd witnesses. This stronger assertion leaves the number of odd witnesses for six and seven undecided here.

## Verification

Extract the project and run lake update. Then run lake build. SquareWeight.image gives the range, oddFamily constructs the odd targets uniformly, and oddWitnesses gives arbitrarily large odd witnesses. The project includes the block lemmas from [BitCycles](https://power-series-lean-notes.sparseridge256.chatgpt.site/BitCycles-en.html).

## Source and scope

Jon Perry · 2013-11-20 · [OEIS A232245](https://oeis.org/A232245) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A232/A232245.seq). The existence part of the [range observation](https://oeis.org/A232245#COMMENTS) also follows from [avivorly’s earlier proof for A231898](https://github.com/lefttosolve2/open-math-agents/pull/31906), which uses the two-block formula as well. Here $2^k-3$ handles all odd targets at once and gives the additional construction of unbounded odd witnesses. This note has not been peer reviewed and makes no claim of priority.
