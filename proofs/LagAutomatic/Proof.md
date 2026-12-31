# A finite machine for the error term

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

For any fixed lag $d$, a finite machine can read the binary index $n$ from left to right and output the difference between term $n$ and the baseline formula. It suffices to remember ranks modulo a small integer.

## The full fixed-lag statement

Start at $1$ and take the least permitted integer larger than the previous term. Every pair at index distance $d$ forbids its sum. Write $a_n$ for the resulting sequence.

**Theorem.** For every positive integer $d$ there exists a $2$-automatic sequence $\Delta_d$ such that for every $n\ge1$,

$$a_n=\left\lfloor\frac{3n-1}{2}\right\rfloor-\Delta_d(n),\qquad 0\le\Delta_d(n)\le\lfloor d/2\rfloor.$$

The maximum is attained at $n=d+1$. Set $\Delta_d(0)=0$ and allow the empty word and leading zeros. Automaticity means that for each fixed $d$, a finite machine with integer output gives the correct value on binary words of arbitrary length.

The [reflection identity](https://power-series-lean-notes.sparseridge256.chatgpt.site/LagBalance-en.html) establishes the error bound. The [finite recognition theorem](https://power-series-lean-notes.sparseridge256.chatgpt.site/GapAutomatic-en.html) supplies a binary membership machine. We now turn membership testing into computation of the error at an index.

## Ranks modulo a small integer

Write $s(x)$ for the state of the membership machine after reading $x$, with digit transitions $T_b$ satisfying $s(2x+b)=T_b(s(x))$. Put $M=d+2$.

For each weight function $w$ from the state set to residues modulo $M$, keep the count

$$C_w(x)=\sum_{0\le j<x}w(s(j))\pmod M.$$

There are finitely many such functions. Splitting the sum into even and odd indices gives

$$C_w(2x)=C_{w\circ T_0}(x)+C_{w\circ T_1}(x)\pmod M.$$

For $C_w(2x+1)$ add $w(T_0(s(x)))$. Thus $s(x)$ and all the counts $C_w(x)$ can be stored and updated in finite state. Call the resulting data $L(x)$.

Take $w$ to be the membership indicator. If $x=a_j$, then $C_w(x)+1$ gives $j$ modulo $M$, because zero is excluded. The data $L(x)$ therefore determine membership and the rank residue of each selected integer.

## A finite band of positions

Take $R=d+3$. After reading a prefix $p$, record whether it is zero, its parity, its residue modulo $M$, and $L$ at each of the following positions. Negative positions receive a single blank symbol.

$$x_t(p)=\left\lfloor\frac{3p+t}{2}\right\rfloor,\qquad -R\le t\le R.$$

On appending a bit $b$, put $u=\lfloor(3b+t)/2\rfloor$. Then

$$x_t(2p+b)=3p+u=2x_u(p)+((3p+u)\bmod2).$$

Since $R\ge3$, the new offset satisfies $|u|\le R$. The parity bit supplies the last digit. A negative integer stays negative after doubling and appending either bit. Thus the old state determines all the new data.

## Uniqueness of the output

Suppose positive indices $p,q$ give the same state and let $e=\Delta_d(p)$. At offset $t=-1-2e$ we have $x_t(p)=a_p$. The offset is in range, so $x_t(q)$ is also selected, say $a_j$. The equality of the rank residues and of the prefix residues gives

$$j\equiv p\equiv q\pmod M.$$

Both $a_j$ and $a_q$ lie in the interval ending at $\lfloor(3q-1)/2\rfloor$ of length $\lfloor d/2\rfloor$. Strict increase gives

$$|j-q|\le |a_j-a_q|\le\lfloor d/2\rfloor<M.$$

Hence $j=q$ and $\Delta_d(q)=e$. The zero prefix is marked separately. This makes the output well defined on every reachable state. Induction on the input word proves correctness.

## Verification

The archive includes four Lean files. Run lake update once in the extracted directory. The theorem gives existence of the finite state set, initial state, transition and output functions and proves the result for every input word.

| Theorem | Role |
| --- | --- |
| Gaps.Lag.Run.rank | Prefix count at a selected integer |
| Gaps.Lag.Run.lift_next | Updating the modular counts |
| Gaps.Lag.Run.code_next | Updating the finite band |
| Gaps.Lag.Run.code_output | Equal states give equal errors |
| Gaps.Lag.Run.read_all | Arbitrary input words |
| Gaps.Lag.family | The full fixed-lag statement |

## References and scope

Chapter 1 of Hoang Xuan Thanh's [Volume I, version 2.1](https://doi.org/10.5281/zenodo.25410610) states the fixed-lag conjecture and distinguishes automatic membership from automaticity of the error at an index. Here the two earlier results combine to settle the indexed statement for every positive lag.

The formal proof uses classical choice of representatives for reachable states, with no enumeration or minimization of the machine. The machine may depend on $d$. AI-generated text and code, without peer review or a claim of priority.
