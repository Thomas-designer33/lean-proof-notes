# Where does the block pattern first fail?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Read the coefficients of a first-kind Chebyshev polynomial from low degree to high. In degree four the greedy sequence takes $1$ through $16$, then $29,30$. The block pattern predicts $31$ next. Exactly there, a trial produces itself as a forbidden value. What determines this position?

## Two formulas for the first disagreement

Write $A_i$ for the coefficient of $x^i$ in $T_j(x)$. Let $j=4k+r$ with $k\ge1$ and $r=0$ or $1$. Use the ascending vector $(A_r,\ldots,A_j)$, dropping the initial zero in odd degree and retaining all internal zeros. Set

$$W=j-r,\qquad D=j(j-1),\qquad L=j^2-r=W+D,\qquad M=L+D.$$

Take $1,\ldots,W$ first. At every step, append a trial and take the dot product of the last $W+1$ terms with the vector to get a new forbidden value. A trial must exceed the last term and avoid all earlier forbidden values. Its new forbidden value must avoid the trial and every earlier term. Choose the least eligible integer.

The block pattern predicts the first $L$ positive integers of every row of length $M$. The first positive integer $Y$ at which actual membership differs from this prediction is given below. In both cases the pattern includes $Y$ and the sequence rejects it.

| Degree | First disagreement $Y$ | Example |
| --- | --- | --- |
| $j=4k$ | $2j^2-1$ | $31$ for $j=4$ |
| $j=4k+1$ | $(2j^3-3j^2+2j-3)/2$ | $91$ for $j=5$ |

## Locating the first collision

Number rows and columns from zero. Suppose a complete window of the predicted pattern ends at $x=qM+u+1$ with $0\le u<L$. Moving back $i$ terms crosses a gap of length $D$ if $i>u$. Using $T_j(1)=1$ and $T'_j(1)=j^2$ gives its forbidden value

$$f=x+D H_u,\qquad H_u=\sum_{i=0}^{\min(u,W)} A_{j-i}.$$

For $u\ge W$ we have $H_u=1$. The forbidden values from these windows cover the entire skipped run of that row. All have been produced by the end of its occupied run, so no skipped integer can enter the greedy sequence.

If no window endpoint and its forbidden value are both predicted terms below $Y$, then agreement holds strictly below $Y$. Indeed, at each step no earlier value can block the next predicted term, and its new value can hit neither that term nor an earlier one. Induction reduces the problem to finding the first collision.

## Just two columns remain

Consider $u<W$. The last two columns $u=W-2,W-1$ have

$$H_u=1-A_r=\begin{cases}0&r=0,\\1-j&r=1.\end{cases}$$

The key is a uniform bound for all the other crossing windows.

$$u+2<W\quad\Longrightarrow\quad |H_u|\ge j.$$

Both proposed formulas satisfy $Y\le jD$. In these columns the endpoint and forbidden value are therefore at least $Y$ apart. They cannot both lie between $1$ and $Y$ inclusive.

## Controlling cancellation

The Chebyshev differential equation gives

$$(p+1)(p+2)A_{p+2}=-(j^2-p^2)A_p.$$

Nonzero coefficients occur two degrees apart and alternate in sign. The absolute ratio $(j^2-p^2)/((p+1)(p+2))$ decreases with $p$. Cut the list between the part summed in $H_u$ and its complement. From at least one end we can approach this cut with nondecreasing magnitudes.

**From the high end.** The first term is $2^{j-1}\ge j$. If at least two terms are present, the range in question forces $j\ge6$. The second magnitude is $j/4$ times the first, exceeding it by at least $j$.

**From the low end.** Use the total sum $1$ and compute $-H_u$. Start at $A_r-1$ and add $A_{r+2},A_{r+4},\ldots$. The first correction satisfies $A_{r+2}\le-2j$, while $0\le A_r-1<j$. If a second correction is needed then $j\ge r+6$, and the recurrence gives $A_{r+4}\ge2|A_{r+2}|$.

The same induction works at either end. Write $b$ for the last summand and $s$ for the partial sum. After two steps $s$ lies between $0$ and $b$, at distance at least $j$ from both. If the next summand $c$ has the opposite sign and magnitude at least $|b|$, then $s+c$ lies between $0$ and $c$ with both margins preserved. This proves the bound.

## Why degree 4k fails in the second row

Here $A_0=1$, so each of the last two crossing columns produces the endpoint itself as its forbidden value. Those positions in the first row occur too early to complete a window. In the second row the earlier one is $u=W-2$, giving

$$Y=M+W-1=2j^2-1.$$

A trial at $Y$ forbids itself, so it is rejected.

## Why degree 4k + 1 takes longer

Here $A_1=j$. The last two crossing columns shift the forbidden value back by $D(j-1)$. Put $Q=(j-1)/2$. The first collision occurs in row $Q$ at column $W-2$.

$$Y=QM+W-1,\qquad Y-D(j-1)=\frac{j^2-3}{2}.$$

The right side is a positive integer in the first row. One row earlier, even the later of the two columns has forbidden value at most $(j^2-3)/2+1-M\le0$. Thus no earlier collision occurs and the trial at $Y$ hits an already selected term. Expanding $QM+W-1$ gives the cubic formula.

## Checking the proof

The archive has four Lean files. Run lake update in the extracted project first. The proof starts from Polynomial.Chebyshev.T in mathlib and includes existence of an infinite run, agreement for every positive integer below the cutoff and rejection at the cutoff itself.

| Theorem | Content |
| --- | --- |
| Departure.Rows.mark | Forbidden value of a window |
| Departure.Cut.first | First disagreement from a collision certificate |
| Departure.recurrence | Coefficient recurrence |
| Departure.Degree.remote | Uniform bound for crossing windows |
| Departure.fourth | Quadratic formula for $j=4k$ |
| Departure.fourth_plus_one | Cubic formula for $j=4k+1$ |

## References and scope

Hoang Xuan Thanh, [Volume I, version 2.1](https://doi.org/10.5281/zenodo.25410610), Chapter 6, gives the block criterion and the two experimental formulas. Question 6 asks for general proofs. We prove both formulas here. A full classification of degrees congruent to $2$ or $3$ modulo four remains outside this result.

AI-generated proof and code, without peer review or a claim of priority.
