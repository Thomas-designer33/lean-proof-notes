# Take half a row, skip half a row

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Read the coefficients of the first-kind Chebyshev polynomial $T_j$ in descending order. Whenever $j$ is a positive multiple of four, the greedy sequence starts at $1$, takes $j^2$ consecutive integers, skips $j^2$ more and repeats. The decisive information is the parity of the coefficients on the old terms.

## A question starting with degree four

For $T_4(x)=8x^4-8x^2+1$, the descending vector is $(8,0,-8,0,1)$. Start with $1,2,3,4$. For each new trial, append it and take the dot product of the last five terms with the vector to get a new forbidden value.

A trial must exceed the last term and avoid all previous forbidden values. Its own forbidden value must avoid both the trial and all earlier terms. Choose the least eligible trial. In this example we take $1$ through $16$, skip $17$ through $32$ and resume at $33$.

## The weighted distance into the past

In chronological order write the coefficient vector as $(b_W,\ldots,b_1,1)$ with total sum $1$, so $\sum b_i=0$. The weight $b_i$ acts on the term $i$ places before the trial. Assume

$$L=\sum_{i=1}^W i b_i,\qquad L\ge W\ge1.$$

**Criterion.** Under these assumptions the following three conditions are equivalent.

| Condition | Meaning |
| --- | --- |
| Parity | Every $b_i$ is even |
| Blocks from the start | An infinite greedy sequence exists and alternately takes and skips $L$ integers, starting at $1$ |
| Eventual blocks | An infinite greedy sequence exists and has that pattern after a finite prefix and a translation |

When these hold, the sequence is unique. Numbering terms from $0$, it is $a_n=n+1+L\lfloor n/L\rfloor$. Even the third condition forces this formula from the first term.

## Crossing a row boundary

Write the positive integers in rows of $2L$ and take the first $L$ columns of each row, numbered from $0$. Let $x$ in column $u$ be the end of a full window. Moving back $i$ terms usually gives $x-i$, but if $i>u$ we also cross the skipped half of a row, giving $x-i-L$. Since $W\le L$, this happens at most once.

Writing $B_u=\sum_{i>u}b_i$ gives the forbidden value

$$f=x-L(1+B_u).$$

If every old weight is even, then $1+B_u$ is odd. This shift takes every selected term into the other half of a row. All prescribed terms therefore meet the three restrictions.

## Why the skipped positions cannot be inserted

At the last selected term $y$ of a row, try $y+d$ with $1\le d\le L$. The preceding $W$ terms all lie in that row, and the trial has coefficient $1$. Its forbidden value is

$$y+d-L.$$

This is exactly the $d$-th selected term of the current row. Each intervening trial is rejected. The next available position is the first term of the next row. The other steps all have length one, so the displayed sequence is greedy.

## Why parity is necessary

Suppose only that the pattern appears eventually. If some $B_u$ is odd, the formula shifts the term through a whole number of rows to the same column. Choose the row sufficiently far out and both source and target lie in the stable part. But a forbidden value can never be a term.

Thus every $B_u$ is even. Taking differences gives $b_i=B_{i-1}-B_i$, so all the old weights are even. Our construction now applies from the first step and uniqueness gives the conclusion.

## Applying the criterion to Chebyshev polynomials

Let $j=4k>0$. The constant coefficient is $T_j(0)=1$ and the sum of coefficients is $T_j(1)=1$. The double-angle identity

$$T_{2m}=2T_m^2-1$$

shows that all nonconstant coefficients are even. In descending order each exponent is exactly the lag of its term from the trial. Thus $W=j$ and $L=T'_j(1)=j^2$. The criterion applies. A positive integer $x$ is selected precisely when $(x-1)\bmod(2j^2)<j^2$.

Each row has exactly one step of length $L+1$. Every other step has length one. Therefore the least positive gap period is $L$, with span $2L$ and density $1/2$.

## Checking the proof

The project includes the earlier general greedy rules, the residue criterion and the new proof. Run lake update in the extracted project first. The formalization uses Polynomial.Chebyshev.T from mathlib. The old weights in Lean are numbered from zero, so $w_i=b_{i+1}$.

| Theorem | Content |
| --- | --- |
| HalfBlock.Shape.formula | Identity for the forbidden value across a boundary |
| HalfBlock.Shape.reject | A skipped trial reproduces an old term |
| HalfBlock.Shape.necessary | Eventual blocks force every old weight to be even |
| HalfBlock.criterion | Equivalence and uniqueness |
| HalfBlock.cheb_shape | Coefficient sum, derivative and window width |
| HalfBlock.chebyshev_blocks | All positive degrees divisible by four, membership and least period |

## References and scope

Hoang Xuan Thanh, [Volume I, version 2.1](https://doi.org/10.5281/zenodo.25410610), Chapter 6, Questions 2 and 6, records the descending block pattern. The proof covers the full stated family of degrees. The general criterion assumes final coefficient $1$, coefficient sum $1$ and $L\ge W$, with equal occupied and skipped runs of length $L$. Ascending vectors require a separate analysis.

AI-generated proof and code, without peer review or a claim of priority.
