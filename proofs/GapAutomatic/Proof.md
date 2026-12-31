# How a finite machine reads the greedy set

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

After reading a prefix $p$, we only need to remember which nearby integers belong to the sequence and whether $p$ is still small. This suffices to process the next digit in base $S$, the sum of the coefficients.

## The automaticity conjecture

Use the notation of the [bounded gaps theorem](https://power-series-lean-notes.sparseridge256.chatgpt.site/BoundedGaps-en.html). Take $m$ integer coefficients with nonzero last coefficient and sum $S\ge2$. Begin with $1,\ldots,m-1$, and at every step choose the least larger integer satisfying the three avoidance rules. Assume the process continues indefinitely.

For any integer $z$, let $\chi(z)$ be one if $z$ belongs to the sequence and zero otherwise. This excludes the sentinel $a_0=0$.

**Theorem.** A deterministic finite automaton reading base-$S$ digits from most to least significant can output the exact value of $\chi$ at the number read. This works with leading zeros and with empty input. The property is called $S$-automaticity.

## What determines a hole?

Write $f_j$ for the linear expression on the $m$ consecutive terms ending at $a_j$. No selected term can ever equal any $f_j$. If the expression comes first, R1 prevents the selection. If the term comes first or at the same step, R3 or R2 excludes the expression.

The previous proof gave constants $G,N$ depending only on the coefficients. Every gap is at most $G$ and from index $2N$ onward every skipped value equals an earlier expression. Thus

$$z>a_{2N}\quad\Longrightarrow\quad \chi(z)=0\iff\exists j\ge m,\ f_j=z.$$

## A window that stays wide enough

Put $M=mG$ and $L=1+\sum_{i<m-1}|c_i|$. Choose the radius

$$W=LM+S+SM.$$

Appending a digit $0\le t<S$ to a prefix $p$ produces $Sp+t$. If $f_j$ lies within $W$ of the new prefix, each term $u$ producing it lies within $W$ of the old prefix. Indeed $|a_j-u|\le M$ and $|f_j-Sa_j|\le LM$, so

$$S|u-p|\le SM+LM+W+t\le2W\le SW.$$

Suppose the old windows at $p,q$ have identical bits and let $d=q-p$. If $f_j=z$ witnesses a hole in the new window, shift its $m$ consecutive terms together by $d$. They remain consecutive selected terms. Any extra selected term between two of them would shift back to an extra selected term in the original window.

The expression increases by exactly $Sd$. Hence $z+Sd$ is a hole in the other new window. Interchanging $p$ and $q$ proves the converse. To use the hole criterion we need both new windows to lie beyond $a_{2N}$.

## Constructing the automaton

Take $T=W+a_{2N}+1$ and define the state after a prefix $p$ by

$$\sigma(p)=\left(\min(p,T),\,(\chi(p+i))_{-W\le i\le W}\right).$$

There are at most $(T+1)2^{2W+1}$ possible values. For two equal states, either the prefixes are below $T$ and equal, or both have reached $T$. In the latter case both new windows are past the threshold. For every digit $t$ this proves

$$\sigma(p)=\sigma(q)\quad\Longrightarrow\quad\sigma(Sp+t)=\sigma(Sq+t).$$

We can now define a transition. Pick a representative prefix $p$ for each reachable state. On digit $t$ move to $\sigma(Sp+t)$. The implication ensures the result is independent of that choice. Assign arbitrary transitions to unreachable states. Start at $\sigma(0)$ and output the central bit of the window. Induction on the input length shows that a word of value $x$ leaves the machine in state $\sigma(x)$.

## A three-state example

Take coefficients $(1,1)$, forbidding sums of consecutive terms. The sequence consists exactly of the positive integers indivisible by three. Group this proposed sequence into pairs $3k+1,3k+2$. Adjacent sums alternate between $6k+3$ and $6k+6$. They cover all positive multiples of three and exceed both summands, so each greedy choice agrees with the proposed sequence.

Remember only the remainder $r$ of the prefix modulo three. Reading a binary digit $t$ moves the machine to $(2r+t)\bmod3$. Accept final remainders one and two. This separate example illustrates how to read a machine. The general theorem is the formal result checked below.

## Verification

The bundle contains both BoundedGaps.lean and GapAutomatic.lean, checked with the same pinned mathlib version. Run lake update once in the extracted directory.

| Theorem | Role |
| --- | --- |
| Gaps.Form.Greedy.hole | Every sufficiently large hole has a witness |
| Gaps.Form.Greedy.next_near | Agreement persists after appending a digit |
| Gaps.Form.Greedy.compatible | The transition is well defined |
| Gaps.Form.Greedy.word | State correctness on every input word |
| Gaps.Form.Greedy.automatic | Existence of the finite automaton |

## Sources and scope

In Chapter 1 of [Volume 1, version 2.1](https://doi.org/10.5281/zenodo.25410610), Hoang Xuan Thanh gave the locality argument from bounded gaps and the hole condition to automaticity and posed the general signed conjecture. We follow that argument, supply its hypotheses from the previous proof and formalize the conclusion through the output on arbitrary digit strings.

The existence proof uses classical choice of representatives. It does not enumerate states, minimize the automaton or provide an efficient implementation. The text and code were generated by AI and have not been peer reviewed. No priority claim is made.
