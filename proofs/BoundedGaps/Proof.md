# Bounded gaps for signed greedy sequences

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A large jump can move a linear expression far from its usual location. It also consumes a long interval of integers. Counting those intervals bounds every gap in a surviving greedy sequence.

## Conjecture and theorem

Take integer coefficients $c_0,\ldots,c_{m-1}$ with $t=c_{m-1}\ne0$ and $S=\sum_i c_i\ge2$. Introduce a sentinel $a_0=0$ and set $a_i=i$ for $1\le i<m$. Evaluate the expression on each block of $m$ consecutive terms. Write

$$f_j=\sum_{i=0}^{m-1} c_i a_{j-m+1+i}\qquad(j\ge m)$$

for the expression ending at $a_j$. After $n\ge m-1$ terms, try a candidate $x>a_n$. Let $v_n(x)$ be the new expression ending at $x$. Take the least integer $x$ avoiding all three rejections below.

| Rule | Reason to reject |
| --- | --- |
| R1 | $x=f_j$ for an old value with $m\le j\le n$ |
| R2 | $v_n(x)=x$ |
| R3 | $v_n(x)=a_i$ for some $1\le i\le n$ |

**Theorem.** Whenever this process continues indefinitely, all the gaps $g_n=a_{n+1}-a_n$ have a common upper bound depending only on the coefficients. We give an explicit bound. The argument allows arbitrary signs and requires neither a prior bound on gaps nor a computed initial segment.

## Two elementary estimates

First, $g_n\le2n+2$. Among integers strictly between $a_n$ and $a_{n+1}$, R1 can reject at most $n$. Since $v_n(x)=tx+b$ with $t\ne0$, R3 can reject at most another $n$. R2 rejects at most one, unless $v_n(x)$ is identically $x$, in which case the process stops. The initial gaps are one.

Let $L=1+\sum_{i<m-1}|c_i|$. Subtracting the last term inside each summand gives

$$|f_j-Sa_j|\le Ld_j,\qquad d_j=a_j-a_{j-m}.$$

The span includes one extra step on the left to simplify endpoints. Likewise, for $X=a_n$ and $x>X$,

$$|v_n(x)-Sx|\le L(x-a_{n-m+1}).$$

## Can old values cover a whole interval?

Put $K=8mL$, $D=4mK$ and $H=4LD+4$. Consider the $R$ integers from $X+1$ to $X+R$, where $R\ge H$.

**Covering lemma.** If $X\le KR$, or if every earlier gap is at most $R$, at least one of these integers is free of old values.

Consider only old windows with $f_j$ in the proposed interval. All their half-open spans $(a_{j-m},a_j]$ fit in a common interval of length $KR$. In the first case they lie in $(0,X]$. In the second, $d_j\le mR$. The preceding estimate bounds the distance between any two right endpoints by $(R+2LmR)/2$. Extending to the left by $mR$ still gives length at most $KR$.

Split the windows according as $d_j\le D$ or $d_j>D$. Write $p,q$ for the two counts.

**Short windows.** Their $Sa_j$ lie in an interval of length at most $R-1+2LD$, with spacing at least two. Hence $2p\le R+2LD+1$.

**Long windows.** Group them by the residue of $j$ modulo $m$. In each group the spans $(a_{j-m},a_j]$ are disjoint. Each long window contains at least $D$ integer positions, so $qD\le mKR$, or $4q\le R$.

Full coverage would require at least $R$ windows even if some values repeat. Thus

$$R\le p+q\le\frac{R+2LD+1}{2}+\frac R4.$$

This gives $R\le4LD+2$, contradicting $R\ge H$.

## Making the last two rules inactive

Call a gap small if $Kg_i\le2a_i$. Call a position $n$ ready if the preceding $m-1$ gaps are small. Suppose $n\ge m-1$, $X=a_n\ge K(H+1)$ and $n$ is ready.

Consider $X<x\le X+\lfloor2X/K\rfloor$. Adding the preceding $m-1$ gaps and this trial step gives $K(x-a_{n-m+1})\le2mX$. Hence

$$v_n(x)\ge2x-L(x-a_{n-m+1})\ge2x-X/4>x.$$

Rules R2 and R3 are inactive. For $R=\lfloor2X/K\rfloor$ we have $R\ge H$ and $X\le KR$. The covering lemma supplies a candidate that also passes R1, so $g_n\le R$.

The next gap is small as well. Readiness therefore persists forever. From this point on each skipped integer is rejected by R1.

## Finding a ready position

Set $Q=K^2$ and

$$N=\max\{K(H+1),(Q+1)m\}.$$

Suppose no position from $N$ to $2N$ is ready. Starting at $N$, take $Q+1$ consecutive blocks of $m$ gaps. Each contains a gap that is not small, since otherwise its right endpoint is ready. If a block starts at $u$ and contains such a gap at $i$, then

$$K(a_{u+m}-a_u)\ge Kg_i>2a_i\ge2N.$$

Adding the first $Q$ inequalities and setting $u=N+Qm$ gives $a_u\ge2KN$. In the last block we still need a gap with $Kg_i>2a_i\ge4KN$. But $i<2N$, so the crude bound gives $g_i\le2i+2\le4N$, a contradiction.

## Excluding a new record

Take $G=\max\{H,4N\}$. For $n<2N$ the crude estimate gives $g_n\le G$. If there were a first gap larger than $G$, its position would already be ready. Its first $G$ skipped integers would all be old values, while every earlier gap is at most $G$. The second case of the covering lemma with $R=G$ rules this out.

$$\boxed{a_{n+1}-a_n\le G\quad(n\ge0).}$$

This uniform bound is intended for a short proof and can be much larger than the actual maximum gap.

## Verification

The file takes $r=m-1$ as the history length and $t$ as the last coefficient. Earlier coefficients appear in reverse order as $w_i=c_{m-2-i}$. The sentinel $a_0$ is excluded from R3. A supplementary result proves that a step can fail exactly when $t=1$ and its constant term vanishes. In particular, $t\ne1$ guarantees the existence of an infinite greedy sequence.

| Theorem | Role |
| --- | --- |
| Gaps.Form.Greedy.no_block | Old values cannot cover the proposed interval |
| Gaps.Form.Greedy.eventual_old | Every sufficiently late hole is an old value |
| Gaps.Form.Greedy.bounded | Explicit uniform bound |
| Gaps.Form.bounded_gaps | Bounded gaps conjecture |
| Gaps.Form.can_extend | Exact criterion for extending a prefix |
| Gaps.Form.infinite_of_last_ne_one | Existence when the last coefficient differs from one |

The bundle pins Lean and mathlib. Run lake update once in the extracted directory, then use the command below. The check log gives the export and replay steps.

## Sources and scope

The question and rules R1 through R3 are from Chapter 1 and the appendix of Hoang Xuan Thanh’s [Greedy sequences avoiding linear expressions, version 2.1](https://doi.org/10.5281/zenodo.25410610). The author treated nonnegative coefficients and certain two-term cases. The appendix lists the general signed problem as open. Chapter 2 of [Volume 2](https://doi.org/10.5281/zenodo.25557017) considers simultaneous avoidance of several nonnegative forms.

This proof treats a single form of sum at least two. The formal file was machine checked. The text and code were generated by AI and have not been peer reviewed. No priority claim is made.
