# The eventual cycles of the binary sorting map

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The [previous note](https://power-series-lean-notes.sparseridge256.chatgpt.site/BitCycles-en.html) constructed missing three-cycles. Here we classify all eventual cycles for positive starting values. Every positive integer eventually enters a cycle of the following form with least period exactly three. Put $M_w=2^w-1$. Sorting a number with $w$ ones and $z$ zeros and adding the two values gives $P(w,z)=M_w(2^z+1)$.

## The exact parameter conditions

Take odd $w$ and even $z$ with $0\le z<w$. Define $q=(2^{z+1}+1)/3$ and require $3\nmid q$. The complete family is

$$qM_w\longrightarrow P(w,z)\longrightarrow P(w,z+1)=3qM_w\longrightarrow qM_w.$$

By the complementary-block identity, $qM_w$ has $w$ ones and $z$ zeros, while $P(w,z)$ has $w$ ones and $z+1$ zeros. Only the third member is divisible by three. The entries increase strictly before the return, forcing exact period three. Setting $z=0$ gives the original family and $z=4$ gives the previous counterexamples.

## Compare each descent with the starting value

For a positive starting value $n$ of length $l=w+z$, we have $2^l\le2n$. When $z>0$,

$$2P(w,z)=2(2^w-1)(2^z+1)<3\cdot2^{w+z}\le6n.$$

For $z=0$ the sorted sum is $2n$. Thus if either $n$ or its sorted sum is divisible by three, at most two steps take us below $n$ while remaining positive. Otherwise $w$ is odd and $z$ is even, since $3\mid P(w,z)$ holds exactly when $w$ is even or $z$ is odd.

## Do the two bit blocks overlap?

If $w<z$, the number $P(w,z)$ consists of two disjoint blocks of ones. It has $2w$ ones and $z-w>0$ zeros, still with length $l$. The next sorted sum is therefore below $3n$ and divisible by three, giving a descent.

If $z<w$, complementary blocks take the orbit through $P(w,z)$, $P(w,z+1)$ and $qM_w$. If $3\nmid q$, the cycle has been reached. Otherwise $qM_w$ still has length $l$ and division by three takes it below $n$. Opposite parities preclude equal widths. Strong induction on the positive starting value finishes the proof.

## Verification

Extract the project and run lake update. Then run lake build. BitDescent.orbit and ordered certify the family. Theorems classify and everyPositive prove that every positive start reaches it, and eventuallyThree excludes shorter periods.

## Source and scope

N. J. A. Sloane · 2016-04-16 · [OEIS A271498](https://oeis.org/A271498) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A271/A271498.seq). See the map [A271497](https://oeis.org/A271497) and the original orbit conjecture [A271498](https://oeis.org/A271498#COMMENTS). The proof uses actual binary lengths and digit sums. Zero is a separate fixed point outside the positive domain. This note has not been peer reviewed and makes no claim of priority.
