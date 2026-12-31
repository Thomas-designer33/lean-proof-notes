# Why term 99 is the first to cross the square root

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Start with $a(1)=1$. If the present value has appeared $m$ times including this visit, the next term is $\lfloor m/2\rfloor$. Seelmann conjectured a bound of $\lceil\sqrt n\rceil$. Sloane also observed that the indices exceeding $\lfloor\sqrt n\rfloor$ seem to begin $99,120,142,167,\ldots$. Both observations follow from one exact block structure.

## Counts before a new record

For $k\ge2$, the first occurrence of $k$ is at

$$P_k=k^2+4-\lfloor k/2\rfloor.$$

Just before this position, zero has appeared $k$ times and one has appeared $2k$ times. For $k\ge3$, the value $k-1$ has appeared twice. The remaining counts for $2\le j\le k-2$ are

$$c_k(j)=2(k-j)-\mathbf 1_{2j\ge k}.$$

No value at least $k$ has appeared. The recurrence initializes this description at $P_2=7$ and $P_3=12$. We now induct on positions and counts together.

## Moving out from the middle

After a record $k\ge3$ comes zero and then $\lfloor(k+1)/2\rfloor$. If $k=2m$, the middle value $m$ has occurred $2m-1$ times, so it appears three consecutive times before passing to $m+1$.

Now decrease $s$ from $\lfloor(k-1)/2\rfloor$ to two. Each pair $k-s,s$ still has its original counts $2s-1,2(k-s)$. The next four visits are therefore forced to be

$$k-s,\quad s,\quad k-s,\quad s.$$

The fourth visit sends the next term to $k-s+1$. This pair has exactly its required counts for the next block and the other pending pairs are unchanged. The special endpoint counts force the tail $k-1,1,k,1$, followed by the first $k+1$.

## Lengths and all exceptions

The block length is $2+3\mathbf 1_{2\mid k}+4\lfloor(k-1)/2\rfloor=P_{k+1}-P_k$. This finishes both inductions. The zeros occur precisely at positions 2 and 3 and all $P_k+1$ for $k\ge2$.

The first occurrence of every $k\ge2$ comes after $(k-1)^2$, proving the ceiling bound. For $k\ge3$ the next visit cannot come before $P_{k+1}-2\ge k^2$. Hence only a first visit can exceed the floor bound, and $P_k<k^2$ is equivalent to $k\ge10$.

$$a(n)>\lfloor\sqrt n\rfloor\quad\Longleftrightarrow\quad \exists k\ge10,\ n=P_k.$$

## Verification

Extract the project and run lake update. Then run lake build. HalfVisits.recurrence checks the occurrence rule, block gives the transition, and firstRecord, zeros, exceptions, ceiling and exceptionalValue verify the conclusions. Internal time starts at zero, so pos k is one less than Pₖ.

## Source and scope

David Seelmann · 2016-02-11 · [OEIS A268696](https://oeis.org/A268696) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A268/A268696.seq). See the observations of Seelmann and Sloane in [A268696](https://oeis.org/A268696#COMMENTS). Here $P_{10}=99$ and $P_{11+j}=120+21j+j^2+\lfloor j/2\rfloor$, with the final two terms given by [A035608](https://oeis.org/A035608#FORMULA). This note has not been peer reviewed and makes no claim of priority.
