# All positions of deficit two

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

[A268672](https://oeis.org/A268672) lists positions with deficit two up to $2^{21}$. With the notation of the [previous note](https://power-series-lean-notes.sparseridge256.chatgpt.site/BitDeficit-en.html), we can extend the observation to a full classification.

## Only the last block matters

Apart from $n=2$, the positions are precisely

$$n=2^a+2^b,\qquad 0\le b<a,\qquad a\in\{1,2,4,8,\ldots\},\quad b\in\{0,1,2,4,8,\ldots\}.$$

Put $D=X+1$. Given the high bits, set the bottom $k$ bits to zero and subtract the remainder of the resulting polynomial on division by $D^k$. Only the bottom $k$ bits change. Every complete block therefore contains exactly one multiple of $D^k$, with zero serving in block zero.

Equality between deficit and binary weight holds exactly when, at every level $k>0$, the unique multiple in the block containing $n$ has code at most $n$. The sum attains its bound precisely when each layer attains its own bound.

## Separation of the two one-bits

Deficit two allows at most two one-bits. For a single bit $2^a$, its predecessor has $a$ one-bits and $X^a$ does not vanish at one. The deficit is therefore at least $a+1$, leaving only $n=2$. Now let $n=2^a+2^b$ with $b<a$.

At level $b$, the number $n$ begins its block, so $D^b$ divides $X^a+X^b$. For $b=0$ this divisibility is automatic. Cancel $X^b$, coprime to $D$, and compare degrees to obtain $b\le a-b$.

## The top bit forces a power of two

At level $a$ the required monic polynomial has degree $a$, so

$$D^a=X^a+P_r,\qquad r\le 2^b.$$

Write $a=u+d$, where $u$ is the largest power of two at most $a$. If $0<d<u$ then $b\le a/2<u$. But the coefficient of $X^u$ in $D^a=(X^u+1)D^d$ is one, while it vanishes in $X^a+P_r$. Thus $a=u$.

If $b>0$, subtract $X^a+X^b$ from $D^a=X^a+1$ to see that $D^b$ divides $X^b+1$. The same top-bit argument now applies to $b$.

## Three witnesses suffice for the converse

For exponents of the stated form, use $n$ for $k\le b$, use $2^a+1$ for $b<k\le a$, and use zero for $k>a$. Each witness lies in the right block and has polynomial divisible by $D^k$. Every layer attains equality, giving deficit two.

## Verification

Extract the project and run lake update. Then run lake build. FullBlocks.sharp gives the equality criterion, pair treats two bits, and exactlyTwo is the classification. The archive includes the prerequisite modules BitDeficit and BitCycles.

## Source and scope

Antti Karttunen · 2016-02-10 · [OEIS A268672](https://oeis.org/A268672) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A268/A268672.seq). The starting point is the [list of positions in A268672](https://oeis.org/A268672#COMMENTS). This note proposes and proves a full classification from that observation, sharing its source with the previous note. This note has not been peer reviewed and makes no claim of priority.
