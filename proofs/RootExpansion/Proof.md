# Two identities at roots of unity and a missing hypothesis

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Conjecture 4.1 of Andrews and Jelínek has two parts. Under the hypotheses printed in the first sentence, one side of (17) can fail to converge. We determine exactly when both formal series converge and prove equality whenever they do. Equation (18) holds with $p$ free. Two finite sums obey the same recurrence.

## Two square roots of unity

Write $(a;b)_n=\prod_{i=0}^{n-1}(1-ab^i)$ with empty product one. Put $b=q^{-1}$ and let subscripts count terms. The paper compares $L$ with $G$ in (17), and $H$ with $G$ in (18).

$$\begin{aligned}L_m(p)&=\sum_{i<m}(p^{-1};b)_i,\\ H_m(p)&=\sum_{i<m}pq^i(p;q)_i(q;q)_i,\\ G_n(p)&=\sum_{i<n}(pb)^{i+1}(b;b)_i.\end{aligned}$$

Expand at $p_0=-1,\ q_0=1$. Both are square roots of unity. The constant term of summand $i$ of $L$ is $2^i$, giving $2^m-1$ for the partial sum. The constant term of $G_n$ stays at $-1$ from $n=1$ onward. The first sentence of Conjecture 4.1 allows this point. The paragraph preceding it asks about equality when both sides converge formally. Our example lies outside that hypothesis. The proof below establishes equality under it.

Suppose $q_0^r=1$ with $r>0$, and take $p_0\ne0$ for (17). Here is the full statement for coefficientwise convergence.

$$\begin{aligned}(17)\quad L=G&\iff p_0q_0^j=1\ \text{ for some }j\ge0,\\(18)\quad H=G&\quad\text{for every }p.\end{aligned}$$

## One zero in each block

Necessity comes from the constant coefficient. If it stabilizes for $L$, some product must vanish, forcing $p_0q_0^j=1$. Conversely, reduce such a $j$ modulo $r$. Every block of $r$ factors then contains one with constant term zero. This also holds for $(q;q)_n$ and $(b;b)_n$ with no condition on $p_0$.

Let $I$ be the ideal of series with zero constant coefficient. To retain all terms through total degree $d$, work modulo $I^{d+1}$. Take independent cutoffs $m,n\ge r(d+1)$. Write $P_i=(b;b)_i$ and $T_i=(p;q)_i(q;q)_i$. Then $P_n=T_m=0$, and compatibility also gives $(p^{-1};b)_m=0$.

## Keep the boundary terms

First take differences in the original ring. The first line follows from $P_{i+1}=P_i(1-b^{i+1})$, the second from $(1-p)(pq;q)_i=(p;q)_{i+1}$. Both hold even at cutoff zero.

$$\begin{aligned}pG_n(p)+p^{n+1}P_n&=p+(p-1)G_n(pq),\\pH_m(p)+pT_m&=p+(p-1)H_m(pq).\end{aligned}$$

In the quotient the boundary terms vanish. In (17), $p$ is a unit. Dividing the first line by $p$ gives exactly the recurrence obtained by peeling off the first factor in $L$. Iterating $m$ times gives

$$G_n(p)=L_m(p)+(p^{-1};b)_mG_n(pq^m)=L_m(p).$$

## No first nonzero coefficient

For (18), first treat $p$ as an indeterminate. Set $D(p)=H_m(p)-G_n(p)$. Subtraction and rearrangement give

$$D(pq)=p\bigl(D(pq)-D(p)\bigr).$$

If $c_kp^k$ is the lowest nonzero term of $D$, the coefficient on the left is $q^kc_k\ne0$ while that on the right vanishes. The unit $q$ makes this work even with zero divisors. Thus $D=0$ and we can substitute any $p$. As $d$ was arbitrary, the formal expansions agree.

## Verification

Extract the project and run lake update. Then run lake build. RootExpansion.criterion17 gives the equivalence, counterexample formalizes the obstruction, and commonLimit constructs the shared series with an explicit cutoff. The ideal in congruence18 can be any ideal of any commutative ring.

## Source and scope

G. E. Andrews & V. Jelínek, [On q-Series Identities Related to Interval Orders](https://arxiv.org/pdf/1309.6669v1#page=12), §4, Conjecture 4.1 · [European Journal of Combinatorics](https://doi.org/10.1016/j.ejc.2014.01.003). The counterexample concerns the wording in the cited version. If $q_0$ is required to be a primitive $k$-th root, every $k$-th root $p_0$ satisfies the corrected condition. These are formal power series. Analytic convergence and the combinatorial Problem 4.2 are outside the claim. This note has not been peer reviewed and makes no claim of priority.
