# Bounded gaps for several signed forms

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Forbid sums of terms at distances $d_1$ and $d_2$ in the greedy sequence. If the two distances have the same parity, the gaps stay bounded. The key is to count what happens to the parity that consecutive input integers cannot produce.

## Several windows on one sequence

Take $s$ integer coefficient vectors of lengths $m_i$, each with nonzero final coefficient and sum $S_i\ge2$. Start at $a_1=1$. To append $x>a_n$, test all forms that now have enough terms. The candidate cannot equal an old window output. No newly formed output may equal the candidate or a previous term. Take the least candidate passing all tests. We use $a_0=0$ as a sentinel and discuss vectors of length at least two.

On consecutive inputs $z-m_i+1,\ldots,z$ the output of form $i$ is $S_i z-b_i$. Put

$$\sigma=\sum_i\frac{1}{S_i},\qquad U=\bigcup_i(S_i\mathbb Z-b_i).$$

**Theorem.** Suppose the sequence continues indefinitely. If $\sigma<1$, or if $\sigma=1$ and $U\ne\mathbb Z$, all gaps $a_{n+1}-a_n$ are bounded by a constant depending only on the coefficients. Either sign is allowed. Beyond a uniform index every skipped number is an old output.

## The example of fixed lags

Take $k\ge2$ positive lags $d_i$. At a trial value $x$ form $i$ produces

$$a_{n+1-d_i}+(k-1)x.$$

Each new output exceeds $x$, and there are only finitely many old outputs. The sequence therefore continues indefinitely. Here $S_i=k$ for every $i$, so $\sigma=1$. On consecutive integers the outputs are $kz-d_i$. The theorem applies whenever the lags miss a residue modulo $k$. For $k=2$ this happens when the lags have the same parity.

In Lean the lag parameter starts at zero, so the actual distance is $d(i)+1$. For arbitrary signed forms we also show that a step fails exactly when an active form maps every trial value to itself.

## How often can one omission count?

Fix one form and consider the interval $(a_n,a_n+R]$. Call an old window a hit if its output is in this interval. For a window ending at index $j$, write

$$s_j=a_j-a_{j-m},\qquad e_j=a_j-j.$$

We include one extra term immediately to the left when measuring the span. The excess $e_j$ counts the positive integers omitted up to $a_j$ and is nondecreasing. Call the window defective if $s_j>m$. Then $e_j>e_{j-m}$.

**The injection.** Label each defective window by $(e_j,j\bmod m)$. If $u<v$ share the second label, then $u\le v-m$, whence $e_u\le e_{v-m}<e_v$. The labels are distinct.

Let $p$ count the short hits with $s_j\le D$, and let $b$ count the defective ones among them. If their first and last indices are $u,v$, the injection gives $b\le m(e_v-e_u+1)$. Since $p\le v-u+1$, taking $M=1+\sum_i m_i$ gives

$$Mp+b\le M(a_v-a_u+2).$$

## Short and long windows

Let $L_i$ be one plus the sum of the absolute values of all coefficients except the last. The output $f_j$ differs from $Sa_j$ by at most $Ls_j$. Hence $S(a_v-a_u)<R+2LD$ for the extreme short hits. It follows that

$$S(Mp+b)\le M(R+2LD+2S).$$

This also holds when there are no short hits. For long hits use the [interval packing argument](https://power-series-lean-notes.sparseridge256.chatgpt.site/BoundedGaps-en.html#cover). Set $K=1+\sum_i8m_iL_i$. Consider two situations. Either $a_n\le KR$ or every earlier gap is at most $R$. In the first case all old windows fit in length $KR$. In the second, $s_j\le mR$ and the same output estimate places all hits of the given form, including their extra left endpoints, inside some interval of length $KR$.

Within a fixed index residue modulo $m$ the intervals $(a_{j-m},a_j]$ are disjoint. Each long hit consumes at least $D$ integer positions, so their number $q$ satisfies $Dq\le KRm$.

## The extra term at equality

Put $P=\prod_i S_i$, $w_i=P/S_i$, $W=\sum_i w_i$ and $T=2(s+1)$. Choose

$$D=TP(M+1)KM,\qquad J=\sum_i w_i M(2L_iD+2S_i).$$

Let $h$ count all hits, with multiplicity, and let $b_*$ count the defective hits. Each long hit costs at most $M+1$. Multiply each short-window estimate by $Tw_i$ and sum. The long hits cost at most $R$ per form after scaling. Thus

$$TP(Mh+b_*)\le T(WMR+J)+sR.$$

If old outputs cover the entire interval, then $h\ge R$. For $W<P$ the integer difference is at least one. For $W=P$ and $r\notin U$, the entire class $r+P\mathbb Z$ is missing from $U$. At least $\lfloor R/P\rfloor$ points of this class occur in the interval. Each requires a defective hit, since a window of span $m$ can only produce a member of $U$. In either case

$$WMR+R\le P(Mh+b_*)+P.$$

Eliminating the counts yields $TR\le T(J+P)+sR$, impossible for $R\ge H=2(J+P)+1$. This extra count is what keeps the proof working at equality.

## From one interval to every gap

Write $g_j=a_{j+1}-a_j$. At a step that can succeed, a form can reject at most $n$ candidates through old outputs, one by a fixed point, and another $n$ by a collision of its new output with an old term. Thus $g_n\le C(n+1)$ where $C=2s+1$.

Call a gap small if $Kg_j\le2a_j$. Suppose the last $M$ gaps are small and $a_n\ge K(H+1)$. Test up to $R=\lfloor2a_n/K\rfloor$. Each new output differs from $S_i x$ by at most $2a_n m_i L_i/K<x$, so it exceeds $x$. If $g_n>R$, old outputs alone cover the whole interval. This is impossible, so the next gap is small too.

Take $Q=K^2 C$ and $N=\max\{K(H+1),(Q+1)M\}$. Fit $Q+1$ blocks of $M$ gaps between indices $N$ and $2N$. If each contains a gap that is not small, each block raises $Ka_j$ by more than $2N$. After the first $Q$ blocks we have $a_j\ge2NKC$, so the last block violates the crude bound $2NC$. Thus one block is entirely small and smallness propagates forever.

Beyond $2N$ every omitted integer is an old output. At the first gap exceeding $G=\max\{H,2NC\}$ take $R=G$. All preceding gaps are at most $R$, so the covering contradiction applies again. This proves the uniform bound.

## Verification

The bundle contains BoundedGaps.lean and MultiGaps.lean. Run lake update once in the extracted directory. The constants match those in the proof. Coefficients are indexed backwards from the newest term.

| Theorem | Role |
| --- | --- |
| Gaps.Family.Run.defects_le | Injection for defective windows |
| Gaps.Family.Run.no_block | Two obstructions to full coverage |
| Gaps.Family.subcritical | Reciprocal sum below one |
| Gaps.Family.critical | Equality with a missing residue |
| Gaps.Family.extend_iff | Exact condition for the next step |
| Gaps.Family.critical_lags | Unconditional fixed-lag result |

## References and scope

Hoang Xuan Thanh's [Volume II](https://doi.org/10.5281/zenodo.25557017) defines simultaneous avoidance in Chapter 1. Chapter 2 gives a sharper subcritical bound for nonnegative coefficients. Question 2 of Chapter 12 asks about critical and supercritical cases. See also the single-form problem in Chapter 1 of [Volume I](https://doi.org/10.5281/zenodo.25410610).

This note treats signed coefficients and gives a sufficient condition in the critical case. If $U$ covers the integers, the extra count may vanish. The remaining critical cases and the supercritical regime are not classified here. AI-generated text and code, without peer review or a claim of priority.
