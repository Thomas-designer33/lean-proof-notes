# One extra vertex suffices for any triangle count

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

How many vertices does a simple undirected graph need to have exactly $k$ triangles? Counting triples gives an immediate lower bound. It is always within one vertex of the minimum, and infinitely often the extra vertex is necessary.

## Two neighboring counts

Seven vertices support at most $35$ triangles. A missing edge costs at least five. Both $33$ and $32$ require another vertex. The drawing shows the edges to delete from the complete graph on eight vertices. The four edges above have one incident pair. The five below have six. The resulting counts are

$$56-4\cdot6+1=33,\qquad 56-5\cdot6+6=32.$$

Write $a(k)$ for the minimum order and let $m$ be the least integer with $\binom m3\ge k$. We will show

$$m\le a(k)\le m+1.$$

## A quotient and a remainder

The lower bound counts triples. Equality at $k=\binom m3$ is immediate from the complete graph. Assume $\binom{m-1}3<k<\binom m3$. Delete a forest $F$ of $e$ edges from $K_{m+1}$. Let $w$ count unordered pairs of incident edges of $F$. Each edge belongs to $m-1$ triangles. Each incident pair causes one double count, and no triangle lies entirely in the forest. Thus the required loss is

$$D=\binom{m+1}3-k=e(m-1)-w.$$

Divide $D-1$ by $m-2$. Taking differences of the triple counts gives

$$\binom m2\le D-1=(m-2)p+b<m(m-2),\qquad 0\le b<m-2.$$

Hence $p<m$ and $2p\ge m$. Otherwise $2p\le m-1$ and $b\le m-3$ would give $2(D-1)\le m(m-1)-4$, a contradiction.

## Paths and a tree

If $p+b<m$, start with $b+1$ disjoint edges and extend one of them by $p-b-1$ steps. This works because $b+1\le m-p\le p$. The paths use $p+b+1$ vertices and have $e=p$ and $w=p-b-1$, giving exactly $D$.

If $p+b\ge m$, put $s=m-2-b$, so $1\le s\le p-2$. Start with an edge and mark an endpoint. Attach $j$ leaves at the mark, then mark one of the new leaves. Each batch adds $j$ edges and $\binom{j+1}2$ incident pairs. For $j=3,2,1$ the increments of $w-e$ are $3,1,0$.

Write $s=3q+u$ with $0\le u\le2$. Take $q$ batches of three, $u$ of two and $p-s-u$ of one. The last number is nonnegative. The tree uses $p+2\le m+1$ vertices and has maximum degree at most four. Unused vertices are isolated in the deletion forest. We obtain

$$e=p+1,\quad w=p+s,\quad e(m-1)-w=p(m-2)+b+1=D.$$

## Why the extra vertex is necessary

If $k<n$, then $\binom{a(n)}3\ge n>k$, whence $m\le a(n)$. This proves the proposed inequality $a(k)\le a(n)+1$. For every $m\ge4$, falling one triangle short of the maximum is impossible on $m$ vertices. Any missing edge excludes at least $m-2$ triples. Thus

$$a\left(\binom m3-1\right)=m+1,\qquad a\left(\binom m3\right)=m.$$

## Verification

Extract the project and run lake update. Then run lake build. TriangleWindow.Realizes uses Mathlib’s count of three-cliques on Fin n. Theorem finite_count verifies the restriction to the finite vertex set. Theorem attach_leaf updates the edge and triangle counts. Theorems window, A400369 and sharp give the bounds, the proposed inequality and the sharp family. Lean verifies the counts directly. The degree description explains the construction.

## Source and scope

Jonas Karlsson · 2026-09-24 · [OEIS A400369](https://oeis.org/A400369) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A400/A400369.seq). [Pontus von Brömssen’s observation of October 5, 2026](https://oeis.org/A400369#FORMULA) compares all $k<n$. In the discussion of [Ben Golub’s triangle spectrum question](https://mathoverflow.net/questions/107944/is-it-possible-to-have-t-triangles-in-some-graph-on-n-vertices), Aaron Meyerowitz discussed inclusion-exclusion on deleted edges and Brendan McKay considered the inverse problem. Our construction works for every $k$ and leaves the full spectrum at fixed order open here. This note has not been peer reviewed and makes no claim of priority.
