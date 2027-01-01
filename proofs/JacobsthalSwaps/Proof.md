# Why are all the jumps Jacobsthal numbers?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Rémy Sigrist’s permutation starts quietly. At 11 it sends three consecutive inputs forward by three, pairing 11, 12 and 13 with 14, 15 and 16. The next three inputs reverse the pairs. The number three measures how long a single signed digit can persist.

## Disjoint negative digits

Write $x\ge0$ in signed binary with digits in $\{-1,0,1\}$ and no adjacent nonzero digits. Let $M(x)$ be the sum of the positive weights of its negative digits, zero for an empty sum. For example,

$$11=16-4-1,\quad 14=16-2,\qquad M(11)=5,\quad M(14)=2.$$

Call $x,y$ compatible when the bitwise AND of $M(x)$ and $M(y)$ is zero. A377980 is the lexicographically first injective sequence of nonnegative integers with $x$ compatible with $a(x)$ for every $x$. Put

$$J_0=0,\qquad J_1=1,\qquad J_{k+2}=J_{k+1}+2J_k.$$

Sigrist observed that every jump $|a(x)-x|$ is a Jacobsthal number. We prove this and show that every $J_k$ occurs infinitely often. The permutation is an involution and $a(x)\le2^k$ exactly when $x\le2^k$.

## The interval occupied by a digit

Write $p=2^i$. The digit of weight $p$ is negative precisely when there is an integer $q\ge0$ with

$$8p+12pq<3x<10p+12pq.$$

The negative digit appears around $3p$ and repeats every $4p$. At the units place this means $x\equiv3\pmod4$. To remove a digit, halve an even input. For an odd input, first subtract one at residue 1 modulo four or add one at residue 3, then halve. The resulting quotient $u$ is even in the odd case. This forces the choice of sign.

To pass from $u$ back to $x=2u$, double the inequalities. If $x=2u\pm1$, both $3u$ and the endpoints are even, and neither endpoint is divisible by three. Thus $3u$ is at least two units from either endpoint. Doubling and then shifting by three cannot change either comparison. This proves the interval formula by induction.

The first interval is centered at $3p$. Its start and number of integers are

$$s_i=\left\lfloor\frac{8p}{3}\right\rfloor+1,\qquad m=2\left\lfloor\frac p3\right\rfloor+1=J_{i+1}.$$

For the last equality, induction gives $J_i+J_{i+1}=2^i$ and $|3J_i-2^i|\le1$. Thus $J_{i+1}$ is the nearest integer to $2p/3$.

## One shift clears every conflict

Take $s_i\le x<s_i+m$. We show that $x$ and $x+m$ are compatible. No higher negative digit has yet appeared in $x$. A shared negative digit of weight $b=2^j\le p$ would give two interval indices $q,r$. Subtract the inequalities and use the fact that the endpoints and the interior values are integers to get

$$|12bq+3m-12br|\le2b-2.$$

Since $|3m-2p|\le1$, replacing $3m$ by $2p$ costs at most one. The resulting integer is divisible by $2b$ and has absolute value strictly below $2b$. It must vanish, forcing $3\mid2p$, a contradiction.

Suppose all values below the start, and only those, have been used. Every pair in the first interval shares the negative digit $p$. The earliest unused value in the second interval is exactly the translate just proved compatible. In the second interval the first interval's values are taken back in order. The rule is forced.

$$[s_i,s_i+m)\quad\longleftrightarrow\quad [s_i+m,s_i+2m).$$

## Between exchanges

Put $e_i=s_i+2m$. The formulas give $4p\le e_i\le4p+1$. From $e_i$ up to but excluding $s_{i+1}$, every lower digit pattern repeats after $4p$ and the higher digits have yet to appear. Subtracting $4p$ preserves compatibility throughout the gap.

$$s_{i+1}-4p=\left\lfloor\frac{4p}{3}\right\rfloor+1.$$

For $i\ge1$ the right side is $s_{i-1}$, and for $i=0$ it is two. Each gap copies a shorter prefix, possibly skipping the fixed point zero. Starting with the three fixed points before $s_0=3$, strong induction joins the prefixes. Each block exhausts its own values. Minimal choices make overlapping prefixes agree and ensure lexicographic minimality on the infinite sequence.

Every swap is an involution. At its end the used values reach $4p$ or stop just before it. In the latter case the copied zero fixes $4p$. This explains the cut at each power of two. Finally, every positive $J_k$ appears in exchange $k-1$, and zero occurs at $x=1$. For any fixed positive index $x$, all sufficiently large $i$ place its translate in the copied prefix, so

$$a(4\cdot 2^i+x)=4\cdot 2^i+a(x).$$

Both ends move by the same amount. The jump is preserved, giving infinitely many occurrences of each one.

## Verification

Extract the project and run lake update. Then run lake build. Theorems unique_mask and unique_sigrist establish uniqueness of the negative part and existence and uniqueness of the sequence. Theorems a377980 and a377980_strong prove the observation and the infinite-occurrence refinement.

## Source and scope

Rémy Sigrist · 2024-12-28 · [OEIS A377980](https://oeis.org/A377980) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A377/A377980.seq). For the negative part see Joerg Arndt’s [A184616](https://oeis.org/A184616). The Jacobsthal numbers are [A001045](https://oeis.org/A001045). The proof starts with signed digits and uses no tabulated terms as hypotheses. This note has not been peer reviewed and makes no claim of priority.
