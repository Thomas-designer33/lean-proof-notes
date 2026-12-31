# Which changes preserve every residue?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Replacing the row index $n$ by a freely chosen integer $c_n$ gives infinitely many ways to preserve all the coefficients modulo four. A binary test decides which changes are possible.

## The question

Let $A_c(0)=1$ in the ring of integer formal power series. For every positive integer $n$, require

$$[x^n]\,\frac{1}{A_c(x)-c_n x}=0.$$

The bracket extracts the coefficient of $x^n$. In row $n$, the expression on the left is $-a_n$ plus an integer depending only on lower coefficients. Thus a unique integral solution exists for every choice of the parameters.

For $c_n=n$, Paul D. Hanna's [A393170](https://oeis.org/A393170) asks whether $a_n$ has residue 2 modulo 4 precisely when

$$n=2(2^i+2^j),\qquad 0\le i<j.$$

For $c_n=n^2$ we get [A393173](https://oeis.org/A393173). Both special cases have been proved. The question here concerns all integer sequences of parameters.

## A necessary and sufficient condition

Write $b(m)$ for the number of ones in the binary expansion of a positive integer. The series $A_c$ agrees coefficientwise with A393170 modulo 4 if and only if the following two rules hold for every $n\ge1$.

**Parity rule.** Set $k=\lfloor n/2\rfloor$. If $b(k+1)\le 2$, then $c_n$ must have the same parity as $n$.

**Exceptional rows.** If $n=4j+1$ and $j+1$ is a power of two, then $c_n$ cannot be 3 modulo 4. Here $j\ge0$, so this includes row 1.

All remaining choices are independent. For instance, at $n=13$ we have $k+1=7$, whose binary expansion is 111. The parity rule is silent. But $13=4\cdot3+1$, so the allowed residues are 0, 1 and 2.

## Why binary digits appear

Set $P(t)=\sum_{i\ge0}t^{2^i}$ and $H(t)=t-P(t)^2$. Expanding the square gives

$$H(t)=t-\sum_{i\ge0}t^{2^{i+1}}-2\sum_{0\le i<j}t^{2^i+2^j}.$$

Two different powers occur in both orders, contributing $-2$. Binary uniqueness leaves no further contributions. Thus the coefficient of $t^m$ is nonzero modulo 4 exactly when $b(m)\le 2$.

Also $H\equiv P\pmod 2$, so $H^2\equiv P^2\pmod4$. Consequently

$$H+H^2\equiv t\pmod4.$$

## Two inverses suffice

Put $T=1+H(x^2)$ and $R=H(x^2)/x^2$. Then $T=1+x^2R$ and $TR\equiv1\pmod4$. Our candidate is $B=T+x$. Work over the integers modulo 4 throughout this step.

Write $s=1-c_n$. Direct multiplication gives

$$\frac1{B-c_nx}=\begin{cases}1-sxR,&s\equiv1\pmod 2,\\ R-sxR^2,&s\equiv0\pmod 2.\end{cases}$$

The first identity uses $s^2=1$, the second $s^2=0$. Since $R$ has only even powers, writing $h=[t^{k+1}]H(t)$ gives the following diagonal coefficients.

| Row | Even $c_n$ | Odd $c_n$ |
| --- | --- | --- |
| $n=2k>0$ | $0$ | $h$ |
| $n=2k+1$ | $(c_n-1)h$ | $(c_n-1)[x^{2k}]R^2$ |

The first three entries enforce the parity rule exactly when $h$ is nonzero modulo 4. In the last entry $c_n-1$ is even, so only the parity of the square's coefficient matters. Squaring modulo 2 doubles exponents. Thus $[x^{2k}]R^2$ is odd exactly when $k=2j$ and $j+1$ is a power of two. This is precisely where the residue $c_n\equiv3\pmod4$ must be excluded.

All diagonal coefficients therefore vanish exactly under the two rules. The same triangular uniqueness argument works modulo 4, proving both directions. The parameters $c_n=n$ and $c_n=n^2$ satisfy the rules, and both original conclusions follow from $B=1+x+H(x^2)$.

## Verification

Check A393170.lean with Lean 4.37.1 and its bundled Std library. Hanna.existence_unique proves existence and uniqueness. Hanna.same_as_hanna gives the equivalence. Hanna.hanna_mod_four and Hanna.hanna_square_mod_four prove the two special cases.

## Sources and scope

Paul D. Hanna posed the questions in [A393170](https://oeis.org/A393170) and [A393173](https://oeis.org/A393173). [Shunpei Shimizu's 2026 note](https://doi.org/10.5281/zenodo.23455285) proves the two special cases modulo four. [A research draft by @amsorokin](https://github.com/amsorokin/open-math-agents/pull/1) studies their residues modulo eight.

This note gives the criterion for arbitrary parameters and a formal proof in Lean. No priority claim is made. This AI-assisted work has not been peer reviewed.
