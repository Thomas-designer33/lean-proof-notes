# A reversible rule for greedy gaps

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Greedy sequences with coefficient sum one can have extraordinarily long periods. For every pair $(p+1,-p)$ a reversible operation on lists proves that the gaps are periodic from the start, their maximum is exactly $p+1$, and their least period is even.

## A single backward test

Fix a positive integer $p$. Begin at $a_0=1$ and write $g_i=a_{i+1}-a_i$. When the current term is $x$, trying $x+d$ produces the value

$$(p+1)x-p(x+d)=x-pd.$$

It is smaller than $x$, and all previous values are below the current term. The new term therefore avoids all old values automatically, and the new value cannot equal the new term. It remains to ask whether $x-pd$ was selected. Choose the least positive $d$ for which it was absent. Sufficiently large $d$ always work.

## One recurrence bounds every gap

If $a_n-p$ is absent, then $g_n=1$. If $a_n-p=a_i$, the first trial fails and all subsequent trials repeat those previously made from $a_i$. Hence

$$a_n=a_i+p\quad\Longrightarrow\quad g_n=1+g_i.$$

Since $a_{i+1}\le a_n$, we have $g_i\le p$. All gaps are therefore at most $p+1$. The harder point is that equality must occur.

## A reversible operation on gap words

Record any consecutive list of gaps actually occurring in the sequence with sum $p$. The first $p$ gaps are all one, so the list $1^p$ occurs. Here $1^r$ denotes a string of $r$ ones.

Suppose the list starts at index $i$ with parts $x,y$, followed by a list $u$, and ends at the term $a_n$. Then $a_n=a_i+p$, so the next gap is $x+1$ and $a_{n+1}=a_{i+1}+p+1$. Looking back by $p$ from there visits the $y-1$ empty positions strictly between $a_{i+1}$ and $a_{i+2}$. This forces $y-1$ successive unit gaps.

Moving the start forward by two indices gives another list of sum $p$. For the singleton $[p]$, the next gap is $p+1$, followed by $p$ unit gaps. Together the two cases give

$$T(x,y,u)=(u,x+1,1^{y-1}),\qquad T([p])=1^p.$$

Read from the right to undo this operation. Count the trailing ones and add one to recover $y$. Subtract one from the last part greater than one to recover $x$. The remaining prefix is $u$. An all-ones list has the unique predecessor $[p]$.

## Why the maximum occurs

The set of such lists actually occurring is finite since all parts are positive and the sum is fixed. The map $T$ sends this set into itself and is injective by the decoding rule. It is therefore a bijection. The list of all ones has a predecessor, so $[p]$ occurs, followed by a gap of length $p+1$.

Beyond this gap, looking back by $p$ cannot reach any of the old terms. The recurrence proves by induction that the entire gap word starts afresh. This gives periodicity from the first step.

## Least period and span

Each turn advances two gaps. The gap at an even index is the first part of a list, hence at most $p$. The next gap is $p+1$ exactly when the list is $[p]$. Every positive period must end in a maximal gap. Indeed, translate any maximal gap forward by that period, then use the restart following the original maximal gap.

Let $r$ be the first positive return time of $1^p$ under $T$. Put $w(x,y,u)=x+y$ and $w([p])=2p+1$. The least gap period $\pi$ and the corresponding translation $\sigma$ of the terms satisfy

$$\pi=2r,\qquad \sigma=\sum_{j=0}^{r-1} w(T^j(1^p)),\qquad a_{n+\pi}=a_n+\sigma.$$

This exact formula is expressed through a finite orbit. Numerical evaluation still requires finding its first return. The proof needs neither a parameter search nor a computed period.

## Verification

Run lake update once in the extracted directory. The first term is indexed by zero. The book's $c_0$ is $p+1$ here.

| Theorem | Role |
| --- | --- |
| Backward.allowed_iff | Reducing the three greedy rules to a backward test |
| Backward.Run.link | Gap recurrence |
| Backward.Run.bijective | Bijection on lists actually occurring |
| Backward.Run.attained | The maximal gap occurs |
| Backward.Run.period_formula | Characterization of all periods |
| Backward.Run.primitive | Least period and span |
| Backward.backward_pairs | Combined result in the original rules |

## References and scope

Chapter 6, Question 1 of Hoang Xuan Thanh's [Volume I, version 2.1](https://doi.org/10.5281/zenodo.25410610) singles out $m=2$ with $c_0>0>c_1$. Question 4 asks for a formula for the period. Here we establish bounded gaps, pure periodicity, the sharp maximum and an orbit formula for this branch. The general sum-one problem and a closed expression solely in $p$ remain beyond this result.

AI-generated proof and code, without peer review or a claim of priority.
