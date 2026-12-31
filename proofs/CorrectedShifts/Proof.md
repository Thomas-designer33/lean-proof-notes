# Two shifts in Conjecture 6

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Conjecture 6 of Kimberling and Moses proposes recurrences and residue classes for two complementary sequences. We construct the unique solution, prove the first recurrence, correct the modulus and show that the proposed second lag is five short.

## One reserved place in each block

Two strictly increasing sequences partition the positive integers. Index from zero with $b_0=1$, $a_n=b_{hn}+b_{khn}$ and $h,k\ge2$. Set $s=k+1$ and $d=hs$. In block $q$ of length $d+1$ reserve place $c_q$ for $a_q$ and take the remaining entries in order for $b$. Brackets denote indicators.

$$\begin{aligned}c_q&=2+[s\nmid q],\\a_q&=(d+1)q+c_q,\\b_{dq+r}&=(d+1)q+r+1+[r+1\ge c_q]\qquad(0\le r<d).\end{aligned}$$

Write $n=su+v$ with $0\le v<s$. If $v=0$ both indices are multiples of $d$, the quotients sum to $n$ and both entries start their blocks. Otherwise the remainders $hv$ and $h(s-v)$ are at least two, so both skip the reserved place. They sum to $d$, the quotients sum to $n-1$ and the entries sum to $(d+1)n+3$.

This verifies the construction. Conversely, the count in [Note 91](https://power-series-lean-notes.sparseridge256.chatgpt.site/TwoSubscripts-en.html) forces this block form for any solution, with the reserved place either two or three. The same calculation uses only that bound, forcing the displayed solution.

## Shifts and recurrences

Put $P=(d+1)s$ and $M=ds$. The reserved places repeat after $s$ blocks, so

$$a_{n+s}=a_n+P,\qquad b_{n+M}=b_n+P.$$

Subtract at adjacent indices to obtain periods $s,M$ for the first differences. This gives the stated recurrence for $a$ and the corrected one for $b$. Also $a_0=2$ and $a_i=(d+1)i+3$ for $1\le i\le k$. The positive integers congruent to these initial values modulo $P$ form exactly the first sequence.

## Where the printed formulas fail

The printed modulus $P'=s(2k+h+1)$ works when $h=2$. For $h>2$ we have $P'<P$. If $P'+2=a_i$, then $0<i<s$, so $P'=(d+1)i+1$. Now $2P'+2$ lies strictly between $a_{2i}$ and $a_{2i+1}$. The class of two alone gives a contradiction.

The printed lag is $m=(k+2)hk+h-5=M-5$. At $n=M+1$ the actual difference is $b_1-b_0=2$. The printed recurrence requires $b_6-b_5=1$ instead, since $d\ge6$. This rules it out for every allowed pair.

## Verification

Extract the project and run lake update. Then run lake build. CorrectedShifts.solution and uniqueness verify existence and uniqueness. See recurrences and membership for the corrected statements and badModulus and badLag for the failures.

## Source and scope

C. Kimberling & P. J. C. Moses · 2021. [Complementary Equations with Advanced Subscripts, p. 8, Conjecture 6](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=8). For related dilation bounds see [Gupta](https://projectdiderot.com/papers/9c4fa2e4-67bc-41e9-b6f1-4bbbf4d7ba6b). No minimality of the periods is asserted. This note has not been peer reviewed and makes no claim of priority.
