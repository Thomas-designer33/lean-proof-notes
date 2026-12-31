# Why does a greedy sequence count in Fibonacci numbers?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Record only the membership of even numbers, as a string of zeros and ones. The counts of two short words, $11$ and $001$, explain why doubling the interval advances the discrepancy by one Fibonacci step.

## The question and the answers

Take the lexicographically first strictly increasing sequence of positive integers starting with $1,2$ in which every three consecutive entries $a,b,c$ forbid the value $2(c+b-a)$ anywhere in the sequence. This is [OEIS A403651](https://oeis.org/A403651). Let $A(x)$ count its terms at most $x$, and put $F_0=0,\ F_1=1,\ F_{m+2}=F_{m+1}+F_m$.

For every integer $m\ge0$ the exact formula is

$$\boxed{A(12\cdot 2^m-1)=9\cdot 2^m-F_m.}$$

Set $\varphi=(1+\sqrt5)/2$ and $\theta=\log_2\varphi$. For every real $x\ge191$ we obtain

$$\boxed{\frac{x^\theta}{64}\le\frac{3x}{4}-A(x)\le x^\theta.}$$

The exponent in the upper bound is therefore sharp. The constants and cutoff were chosen for a short proof.

## The greedy rule in two lines

The forbidden value is strictly larger than $c$. Scan the positive integers in order, accepting each value unless some earlier triple already forbids it. A later triple cannot invalidate a choice. At the first difference this rule takes the smaller possible term.

All odd numbers are present, so successive gaps are one or two. Let $e_i$ indicate that $2i$ is present. Write $Y_i,B_i,W_i$ for the indicators of the words $11,00,001$ ending at position $i$, respectively. We begin with $e_1e_2e_3=111$ and $e_4$ through $e_8$ all zero. Indeed the integers one through seven all enter, and their consecutive triples forbid the five indicated evens.

For $i\ge3$ the entire rule takes the form

$$e_{2i}=B_{i-1},\qquad e_{2i+1}=1-B_{i-1}-Y_i.$$

Consider $4i=2(c+b-a)$. If $b-a=1$ then $c=2i-1$. The two entries just before it are consecutive integers exactly when $2i-2$ or $2i-4$ is present. If $b-a=2$ then $c=2i-2$ is itself present. Hence $4i$ enters precisely in the two-zero case.

For $4i+2$ a gap of one requires $c=2i$ and both $2i-2,2i$ present. A gap of two requires $c=2i-1$ and $b$ odd, since an even $b$ has an odd immediate predecessor. The triple must be $2i-5,2i-3,2i-1$, with the two intervening even numbers absent. These two obstructions are disjoint.

## How the two words grow

A pair $e_{2i},e_{2i+1}$ contains at most one $1$. Thus a new $11$ must straddle two pairs. Substitution gives

$$Y_{2i+1}=0,\qquad Y_{2i+2}=e_{i-2}B_i.$$

The last product recognizes $100$, the start of a run of at least two zeros. The indicator $W_i$ detects the end of just such a run. Their difference is a boundary term.

$$Y_{2i+2}+B_{i-1}=W_i+B_i.$$

The other relation is

$$W_{2i+2}=0,\qquad W_{2i+3}=Y_i+W_i.$$

For the first identity, $e_{2i+2}=1$ would require $B_i=1$ while an all-zero preceding pair would require $Y_i=1$. For the second, note that every $11$ after the initial run is preceded by $10$. Indeed, if $Y_{2k+2}=1$ then the generating word is $e_{k-2}e_{k-1}e_k=100$. The two-line rule gives $e_{2k-1}e_{2k}=10$.

It follows that $Y_{i+1}=1$ implies $e_{2i+1}=1$. Thus $001$ ends at $2i+3$ exactly when $e_{2i+1}=0$ and $B_i=0$. The zero in the first condition comes from either $Y_i=1$ or $B_{i-1}=1$. The latter together with $B_i=0$ is precisely $W_i=1$.

## One step per doubling

Set $P(N)=\sum_{3\le i<N}Y_i$ and $R(N)=\sum_{3\le i<N}W_i$. Adding the two lines of the rule shows that each pair contributes $1-Y_i$. Including the odd numbers gives

$$A(4N-1)=3N-P(N)\qquad(N\ge3).$$

Sum the preceding word identities. The starting and ending terms telescope, giving for $N\ge5$

$$\begin{aligned} P(2N)&=1+R(N-1)+B_{N-2},\\ R(2N-1)&=P(N-2)+R(N-2). \end{aligned}$$

Take $N=6\cdot2^j$. Here $e_{N-3}e_{N-2}=10$, since this holds for $N=6$ and the rule carries the marker to the same place relative to $2N$. Hence $B_{N-2}=0$ and the second right-hand side is $P(N)+R(N-1)$.

Now set $U=P(N)$ and $V=1+R(N-1)$. They start at $(1,1)$. Each doubling performs

$$(U,V)\longmapsto(V,U+V).$$

Consequently $P(3\cdot2^m)=F_m$, including the empty sum for $m=0$. Substitution gives the first assertion.

## An interval of constant discrepancy

There is room to move the cutoff. For every integer $24\cdot2^j\le N\le25\cdot2^j$ we have

$$A(4N-1)=3N-F_{j+3}.$$

A short alternating word explains why. The rule gives $e_{21}e_{22}e_{23}e_{24}=1010$. More generally, if $a$ is even, $a\ge6$ and $e_i=i\bmod2$ for $a-3\le i<b$, the same alternation holds for $2a-3\le i<2b$. Interior pairs follow from $B_{i-1}=Y_i=0$. The first bit follows from $e_{a-3}=1,e_{a-2}=0$.

Starting with $a=24,b=25$, doubling preserves alternation. No new $11$ appears in this interval, so $P(N)$ stays constant there. The right endpoint recovers the formula $A(100\cdot2^j-1)=75\cdot2^j-F_{j+3}$ from the author's book.

## The sharp order of the error

For an integer $n$ with $12\cdot2^m\le n+1\le12\cdot2^{m+1}$, round $n+1$ down and up to the nearest multiples of four. Each shift is at most three, the count changes by at most one per step, and $P$ is nondecreasing. Thus

$$F_m-\frac32\le\frac{3n}{4}-A(n)\le F_{m+1}.$$

For real $x\ge191$ take $n=\lfloor x\rfloor$. We can choose $m\ge4$ and need add at most $3/4$ to the upper bound. Induction using $\varphi^2=\varphi+1$ gives $F_{k+1}\le\varphi^k\le F_{k+2}$. Since $2^{m+2}\le x\le2^{m+5}$,

$$F_{m+1}+1\le\varphi^{m+2}\le x^\theta\le\varphi^{m+5}\le32 F_m.$$

The last step uses $\varphi^7\le32$. Since $F_m\ge3$, we have $F_m-3/2\ge F_m/2$, proving both bounds.

## Verification

A403651.lean uses only the standard library for the greedy construction, lexicographic minimality and exact counts. Its first term has index zero. RealBound.lean uses mathlib 4.37.1 to pass to real cutoffs and prove the asymptotic statements. The bundle includes the separate check records and reproduction instructions.

| Theorem | Meaning |
| --- | --- |
| Greedy.legal | Initial terms, strict increase and the avoidance rule |
| Greedy.lexicographic_minimum | Minimality at any first difference |
| Greedy.index_iff | Sequence indices and prefix counts agree |
| Greedy.fibonacci_endpoint | OEIS endpoint formula |
| Greedy.Rule.plateau | A full interval of constant discrepancy |
| Greedy.book_endpoint | The endpoint in the book |
| Greedy.real_bounds | Explicit two-sided real bounds |
| Greedy.exact_order | Sharp asymptotic order |
| Greedy.conjectured_error | The stated big O estimate |

## Sources and scope

[Revision 29 of Hoang Xuan Thanh’s entry](https://github.com/oeis/oeisdata/blob/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A403/A403651.seq) records the endpoint formula and the error estimate as conjectures. Chapter 5 of [the author’s book, version 2.1](https://doi.org/10.5281/zenodo.25410610) reports a finite-state certificate for the other endpoint and the upper bound, and asks for a hand proof.

This proof derives the counting laws from two short words without constructing a state table. The full spectrum of the book's specific transition matrix and conjectures for other coefficient vectors are outside its scope. The text and code were generated by AI and have not been peer reviewed. No claim of priority is made.
