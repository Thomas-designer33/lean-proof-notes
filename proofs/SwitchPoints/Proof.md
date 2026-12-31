# Why the turns occur at doublings of seven

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Start with 1 and 2. Choose the least unused positive integer whose distance from the last term has also never appeared as a term. Robert Israel conjectured a step of three except at the first step and $n=7\cdot2^k-3$. Two arithmetic progressions capture the entire history.

## When a turn is possible

For $n\ge2$ let $p=a_n$ and let $q$ be the largest used number in the other nonzero residue class modulo three. Maintain that the terms seen are exactly the initial segments of these two classes through $p,q$, with $p\le2q+6$. Initially $(p,q)=(2,1)$.

The move to $p+3$ always works since the difference is three. Any smaller admissible $x$ must satisfy $x<p$, because distances one and two have already appeared. A number in the class of $p$ has been used. A multiple of three would make $p-x$ already used. Thus both $x$ and $p-x$ are unused in the class of $q$.

$$2q+6\ge p=x+(p-x)\ge(q+3)+(q+3).$$

A turn therefore requires equality and $x=q+3$. Conversely the endpoint and distance then coincide and are both unused. The state becomes $(q+3,p)$. Otherwise it becomes $(p+3,q)$, still within the bound since $p\equiv2q\pmod3$. This completes the induction.

## A closed form from the two endpoints

Counting the two segments gives $p+q+3=3n$. A turn occurs at $p=2q+6$, equivalently $n+3=q+6$. Initially $q+6=7$. It stays fixed on a forward move and doubles on a turn. Consequently

$$n+3\le 7\cdot2^k<2(n+3),\qquad a_n=3n+3-7\cdot2^k\quad(n\ge2).$$

The inequalities determine a unique $k\ge0$. They also characterize both exceptional sets in the entry, with $j$ a nonnegative integer in each line.

$$\begin{aligned}a_n\ge2n&\iff n+3=7\cdot2^j\ \text{for some }j,\\a_n<n&\iff n+2=7\cdot2^j\ \text{for some }j.\end{aligned}$$

Finally both endpoints are at least $n-3$. Every positive nonmultiple $x$ of three therefore appears by term $x+3$, and multiples of three never appear.

## Verification

Extract the project and run lake update. Then run lake build. SwitchPoints.Israel verifies the conjecture in both directions. See closedForm, estimates and coverage for the formula, the two exceptional sets and the coverage bound.

## Source and scope

Robert G. Wilson v · 2019-07-18 · [OEIS A309252](https://oeis.org/A309252) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A309/A309252.seq). The formula was [proposed by Robert Israel on December 31, 2025](https://oeis.org/A309252#FORMULA). Only previous terms are excluded as distances. A new term may equal the distance it just traveled. This note has not been peer reviewed and makes no claim of priority.
