# The longest gap reveals the least period

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Let $t=2^e-2$ with $e\ge2$. The gaps of the greedy rule $(-t,t+1)$ repeat from the start. We give the entire word of gaps and use its largest letters to prove that its period is the least possible.

## Where the holes come from

Start at $a_0=1$. Every pair of consecutive terms $x,x+g$ marks a forbidden integer

$$-tx+(t+1)(x+g)=x+(t+1)g.$$

Take the least unmarked integer strictly larger than the last term. Each new mark lies beyond the new term, so it can never hit anything already selected.

Write $N=2^e$, $T=N-1$ and $t=N-2$. Shift all positions one unit to the left so that the first one is at $0$. The marking rule is still $x\mapsto x+Tg$. We first lay out the proposed holes, then show that the marks hit precisely those holes.

## Writing the word

For $d=N,N/2,\ldots,4$, put $q=N/d$. Superscripts denote repetition. Repeat the following row $d/2$ times before moving on to the next value of $d$.

$$U(d,q)=(1^{d-2}\,2)^{q-1}\,1^{d-2}\,(d-1)\,\bigl(1\,(d-1)\bigr)^{q-1}.$$

Finish with $N/2-1$ copies of $2$. This is $G_e$. For instance, $G_2=(1,1,3,1,1,3,2)$ takes seven steps from $1$ to $13$. The number of steps $P$ and their total span $S$ are

$$P=tT+(e-2)2^{e-1}+1,\qquad S=2tT.$$

Each row has $N+q-2$ steps, all rows have span $H=2N-3$, and summing over the groups and the tail gives the two formulas.

## The two sides of a row

Number the rows from $b=0$. The group with parameter $d$ occupies $N-d\le b<N-d/2$. The short tail has $b=N-2$ and $d=2$. Each row starts at $bH$. Our coordinates below are relative to that start.

On the left, $0\le x\le t$, the holes are exactly the positions with $d\mid x+1$. On the right, at $T+u$ with $0\le u<t$, the holes are those with $u\bmod d<d-2$. The tail has only the left part $0\le x<t$, with holes at odd positions.

Read these descriptions straight from $U(d,q)$. In particular, the long steps of length $d-1$ start at $t+id$ for $0\le i<q$. A single calculation will account for all their marks.

## Every mark lands in a hole

Each unit step on the left marks the corresponding hole on the right of the same row, covering every right hole. A step of length two from $id-2$ and a unit step from $T+id-2$ both mark position $id-1$ in the next row. Its parameter divides $d$, so this position is a hole. The tail marks right holes of the first row in the following cycle.

For long steps use the identity

$$bH+t+id+T(d-1)=(b+d/2)H+id+d/2-1.$$

The destination row has parameter dividing $d/2$, so we have a left hole. The only exceptional row number is $N-1$. Its origin $(N-1)H=S+T$ is exactly the start of the right side of the next cycle's first row, where every position is a hole.

## Finding the source of any hole

Only the left holes remain to be accounted for. Let $z$ be the coordinate of such a hole in row $b'$. Write $z+1$ uniquely as $2^k(2i+1)$. Set $d=2^{k+1}$ and go back $d/2$ rows.

$$b=b'-d/2,\qquad z=id+d/2-1.$$

The destination row's parameter divides $z+1$ and hence divides $d/2$. Also $z+1<N$, so $d\le N$. It follows that $N-d\le b<N-d/2$ and $i<N/d$. These are exactly the conditions for the long step in the previous identity. This works even in the very first cycle.

Time order matters. A step only creates its mark upon completion, and the mark lies strictly beyond that step. If it falls inside another gap, the source step has already ended by the time we reach that gap. Thus all interior positions are already marked when needed, and the next endpoint is available. Induction now gives the whole repeated word and the shift $a_{n+P}=a_n+S$.

## Why the period is least

Number gaps from $1$ in this paragraph. The longest gap $T$ occurs only in the initial $(1^{N-2}\,T)^{N/2}$. All its indices are multiples of $T$, starting with $T$ itself.

Suppose $0<p<P$ is also a period. Shift the first occurrence of $T$ by $p$. If it wraps around, it lands earlier than the very first occurrence. Hence there is no wrap and $T\mid p$. Since $P-p$ is a period as well, we get $T\mid P$. Yet

$$2P=\bigl(2t+e-2\bigr)T+e,\qquad 0<e<T.$$

This contradiction proves minimality. There are $P$ selected positions per span $S$, so the density is $P/S$. For $e\ge4$, using $e^2\le 2^e$ also gives $0<P/S-1/2\le1/(2e)$.

## Checking the proof

The archive includes two Lean files. Run lake update in the extracted project before building as described below. Lean uses zero-based indices and states the density estimate after clearing denominators.

| Theorem | Content |
| --- | --- |
| Dyadic.pair_mark | Marking rule for the pair |
| Dyadic.Setup.sound | All marks miss the selected terms |
| Dyadic.Setup.full | Every hole has a source |
| Dyadic.Certificate.step | Agreement of the greedy step with the proposed gap |
| Dyadic.Setup.primitive | Least positive period |
| Dyadic.density_bound | Explicit error in the density |
| Dyadic.dyadic_conjecture | Existence, full word, span and least period |

## References and scope

See Hoang Xuan Thanh, [Volume I, version 2.1](https://doi.org/10.5281/zenodo.25410610), Chapter 6, the conjecture on $G_e$ and the first part of Question 4. The conjectured word and formulas are from that source. We prove the statement for every $e\ge2$ and establish minimality. The opposite order of signs is treated separately in “A reversible rule for greedy gaps”.

AI-generated proof and code, without peer review or a claim of priority.
