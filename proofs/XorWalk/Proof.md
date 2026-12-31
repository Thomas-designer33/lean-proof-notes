# Three greedy XOR walks visit every natural number

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

At each step choose the least allowed XOR increment leading to an unvisited point. Primes, Fibonacci numbers and positive cubes all make this walk a permutation of the nonnegative integers.

## The range is governed by generation

These questions come from [A340406](https://oeis.org/A340406), [A340447](https://oeis.org/A340447) and [A340446](https://oeis.org/A340446). Start at zero and move from $x$ to $x\oplus d$ with the least available $d\in S$. For infinite $S$ only finitely many moves are ever blocked at a given step, so the walk continues indefinitely.

The range consists precisely of finite XOR sums of elements of $S$. One inclusion follows from the steps themselves. For the converse we need to see why greed cannot strand the walk.

## A translated copy of the first half

Let $m=2^k$ and suppose the first $m$ points form an XOR-closed set $B$, initially $\{0\}$. The next point $a_m$ lies outside it, so $a_m\oplus B$ misses $B$.

$$a_{m+i}=a_m\oplus a_i\qquad(0\le i<m).$$

Induct along the copy. The original next step remains available after translation, while every smaller allowed step would return to an earlier point of the copy. The union of the two halves is again closed under XOR.

The step leaving $B$ is the smallest element of $S$ outside $B$. It belongs to the doubled set. The exit steps thus increase strictly and every permitted number eventually belongs to a prefix.

## Three choices of increments

One representative in each $[2^k,2^{k+1})$ suffices. XOR with it clears the target's highest bit, leaving a smaller integer. Consecutive positive Fibonacci numbers grow by at most a factor of two. For primes use Bertrand's postulate at $2^k-1$ and $2\oplus3=1$ for the bottom bit.

The XOR span of cubes is stable under multiplication by eight since $8r^3=(2r)^3$. Thus it suffices to produce $1,2,4$. Use four explicit combinations of cubes and shifts.

$$\begin{aligned}u&=3^3\oplus8\oplus1=18,\\v&=5^3\oplus1\oplus8\oplus64=52,\\w&=13^3\oplus1=2196,\\d&=19^3\oplus4096\oplus512\oplus64\oplus8\oplus1=2178.\end{aligned}$$

Set $h=w\oplus v\oplus8v\oplus64v$. The next two identities supply the remaining two classes of binary positions.

$$2=h\oplus64u\oplus8u\oplus u,\qquad 4=w\oplus d\oplus u.$$

## Verification

Extract the project and run lake update. Then run lake build. XorWalk.translate, block and contains establish the common mechanism. Theorems fibonacci, primes and cubic prove the three bijections.

## Source and scope

Rémy Sigrist · 2021-01-07 · [OEIS A340447](https://oeis.org/A340447) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A340/A340447.seq). The least-increment convention follows the examples in the entries. Lean proves bijectivity for every infinite sequence satisfying the greedy specification. The finite obstruction argument for existence is given above. The prime case uses Bertrand's theorem in mathlib. This note has not been peer reviewed and makes no claim of priority.
