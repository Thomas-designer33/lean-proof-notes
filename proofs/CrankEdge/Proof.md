# When does the partition triangle stabilize, and what is missing one row earlier?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Move $k$ places left from the right edge of a row, starting at zero. For $k\ge2$ the entries equal the partition number $p(k)$ from row $2k$ onward. The preceding entry is one short. Cancellation by shape identifies the missing term.

## Move the smallest part to the middle

In [A220163](https://oeis.org/A220163), column $m$ of row $n$ is $N_S(m,n)$ for $0\le m<n$. In an S-partition, single out the smallest part $r$ of the first partition. Its remaining parts form a set $A$ of values greater than $r$. The middle partition $B$ and the last partition $C$ have all parts at least $r$. The total is $n$, the sign is $(-1)^{\#A}$ and the spt-crank is $m=\ell(B)-\ell(C)$, where $\ell$ counts parts. Sum the signs to obtain $N_S$.

Insert $r$ into $B$ to form a partition $L$ of length $d=m+1+\ell(C)$. Subtract one from each part and discard zeros, leaving a shape $\beta$. Raise each part of $C$ by one and combine these with $A$ into a multiset $H$. Writing $|\,\cdot\,|$ for the sum of parts gives

$$|\beta|+|H|=n-m-1=k,\qquad h\ge 2\quad(h\in H).$$

## Cancel separately at each shape

Assume $k\le m+2$. If $H$ is nonempty, then $\ell(\beta)\le |\beta|\le k-2\le m$. Fix $\beta$ and $H$. Choose any subset of the distinct values of $H$ and put one copy of each chosen value into $A$. Lower all remaining parts by one to recover $C$.

Pad $\beta$ with zeros to the new length $d$ and add one to each part. Since $d>m$, the resulting $L$ contains a one. Its minimum is $r=1$. Remove a single one to recover $B$. This inverse shows that each choice is valid and occurs exactly once. With $s$ distinct values in $H$ the signs sum to

$$\sum_{A\subseteq\operatorname{supp}H}(-1)^{\#A}=(1-1)^s=0.$$

In the diagram the two copies of $2$ in $H$ are indistinguishable. Gold marks the parts assigned to $A$. Toggling a single $2$ pairs opposite signs in each row.

## Exactly the partitions of bounded length survive

If $H$ is empty, so are $A$ and $C$. Pad $\beta$ to $m+1$ parts, add one to each, and take one minimum as $r$. Now $r$ may exceed one. Each partition of length at most $m+1$ contributes exactly one positive sign. Thus for any integer-valued function $F$, the identity retains both the shape and the multiset.

$$\sum_{\pi}(-1)^{\#A}F(\beta,H)=\sum_{\substack{\beta\vdash k\\\ell(\beta)\le m+1}} F(\beta,\varnothing).$$

The left sum ranges over the S-partitions above of weight $m+1+k$ and crank $m$. Set $F=1$. If $k\le m+1$ every partition fits. If $k=m+2$, only $1^k$ is excluded. In row notation this yields

$$N_S(n-1-k,n)=\begin{cases}p(k)& n\ge 2k,\ n>k,\\ p(k)-1& n=2k-1,\ k\ge2.\end{cases}$$

## Verification

Extract the project and run lake update. Then run lake build. CrankEdge.S records the original three partitions and constraints. Theorems paint_injective and paint_onto verify the encoding, projection retains arbitrary shape weights, and stable_rows, sharp and first_constant give the exact stabilization threshold.

## Source and scope

Omar E. Pol · 2013-01-15 · [OEIS A220163](https://oeis.org/A220163) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A220/A220163.seq). The observation is in the [comments on A220163](https://oeis.org/A220163#COMMENTS). See [Chen, Ji and Zang, pages 3–5](https://arxiv.org/pdf/1308.3012#page=3) for S-partitions and Dyson’s formula. The unweighted edge values also follow directly from the formula on page 5. Its first summation index gives $p(k)$, and the first term at index two enters at $n=2m+3$. Here a cancellation at each shape proves the weighted identity. This note has not been peer reviewed and makes no claim of priority.
