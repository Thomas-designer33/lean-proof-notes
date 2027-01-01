# The missing first step

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

John Tyler Rascoe asks in A372646 whether all compositions of $k-1$ correspond bijectively to a special family with $k$ parts. For $k\ge2$ the latter family is exactly twice as large. Keeping the direction of the first step gives a corrected bijection.

## Reading a composition from a path

Let $\mathcal W_k$ be the positive integer sequences of length $k$ containing a $1$, with each adjacent difference equal to $1$ or $-1$. The number of parts is fixed and the total can vary. Those of total $n$ are counted by $T(n,k)$.

Record only whether each step rises or falls. Conversely, take any $k-1$ directions and accumulate their increments from zero to obtain heights $s_0,\ldots,s_{k-1}$. Move the lowest point to $1$ by setting

$$x_i=1+s_i-\min_j s_j.$$

Two paths with the same increments differ by a constant. Equal minima force that constant to vanish. Thus every direction word gives exactly one sequence. In the diagram, down, down, up, up gives $(3,2,1,2,3)$.

## One direction makes the difference

Place $k$ units in a row. Cut at each gap whose step rises. Run lengths give a composition of $k$, and its cuts recover the direction word. Alternatively, save the first step and use the remaining directions to cut $k-1$ units. Writing $\mathcal C_r$ for all compositions of $r$, we obtain

$$\mathcal W_k\simeq\mathcal C_k,\qquad \mathcal W_k\simeq\{+,-\}\times\mathcal C_{k-1}\quad(k\ge2).$$

Thus the proposed bijection holds only for $k=1$, where $(1)$ corresponds to the empty composition of zero. For every $k\ge1$ the column sum is

$$\sum_{n=\lfloor3k/2\rfloor}^{k(k+1)/2}T(n,k)=2^{k-1}.$$

## Fixing a valley

We can also determine exactly which entries are nonzero. Index from zero and prescribe $x_j=1$. A unit step fixes parity at each position and the height can rise at most $|i-j|$ above one. Thus

$$1+((i-j)\bmod2)\le x_i\le1+|i-j|.$$

Both envelopes are valid paths. The lower alternates between $1$ and $2$, while the upper rises in both directions from position $j$. Their totals are

$$L_j=k+\left\lfloor\frac{k+(j\bmod2)}2\right\rfloor,\qquad U_j=\frac{k(k+1)}2-j(k-1-j).$$

Start at the upper envelope. While the total exceeds $L_j$, some part exceeds its lower bound by at least two, so a maximum has height at least three. Lower any maximum by two. Its neighbors, formerly one below, are now one above. This works at an endpoint with a single neighbor too. The prescribed $1$ never moves.

Each move reduces the total by two until the lower bound is reached. For fixed $j$ the possible totals are exactly $L_j,L_j+2,\ldots,U_j$.

## At most two progressions

Put $L=\lfloor3k/2\rfloor$ and $U=k(k+1)/2$. If $j$ is even or $k$ is even, $L_j=L$ and $U_j\le U$. All these totals already occur at $j=0$.

If both $j$ and $k$ are odd, then $1\le j\le k-2$. Hence $j(k-1-j)\ge k-2$ with equality at $j=1$, and $L_j=L+1$. Thus $T(n,k)>0$ exactly on the first line below and, for odd $k\ge3$, also on the second.

$$L,\ L+2,\ \ldots,\ U,$$

$$L+1,\ L+3,\ \ldots,\ U-(k-2).$$

For $k=5$ the first line gives $7,9,11,13,15$ and the second gives $8,10,12$. The total $14$ lies between the extremes but cannot occur.

## Verification

Extract the project and run lake update. Then run lake build. In OneStepCompositions, Column m means sequences with $m+1$ parts. The maps corrected and splitFirst give the bijections. The theorem rascoe answers the question, column_sum counts the column, and fixed_support and entry_pos establish the support.

## Source and scope

John Tyler Rascoe · 2024-05-08 · [OEIS A372646](https://oeis.org/A372646) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A372/A372646.seq). We interpret the question as referring to the full column across all totals and use the convention that zero has one empty composition. The description of the nonzero entries is an additional result. This note has not been peer reviewed and makes no claim of priority.
