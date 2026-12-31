# Which triangle counts are possible on n vertices?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

On $12$ vertices one can realize $168$ triangles but not $178$. Both counts call for a correction of $8$. The difference lies in the edge budget, six for the first count and five for the second. The test works for all nonnegative integers $n,k$.

## One integer square root

Let $C=\binom n3$ and $T_i=\binom i2$. A simple undirected graph on $n$ vertices cannot have $k>C$ triangles. For $k=C$ take the complete graph. If $k\le\binom{n-1}3$, the [one-extra-vertex bound](https://power-series-lean-notes.sparseridge256.chatgpt.site/TriangleWindow-en.html) gives a graph on at most $n$ vertices. Add isolated vertices as needed. Only the remaining case requires division.

Suppose $\binom{n-1}3<k<C$. Each edge of the complete graph lies in $M=n-2$ triangles. We must lose $D=C-k$ of them. Compute

$$e=\left\lceil\frac{D}{M}\right\rceil,\qquad w=eM-D,\qquad u=\left\lfloor\frac{1+\sqrt{8w+1}}2\right\rfloor.$$

Then $0\le w<M$ and $T_u\le w<T_{u+1}$. The count is possible exactly when both conditions hold.

$$\boxed{\quad u\le e,\qquad w\le T_u+T_{e-u+1}.\quad}$$

In the opening example $M=10$ and the deficits are $52,42$. Both have $u=4$. The correction limits are $9,7$ respectively. The drawing shows the edges deleted in the first case, two stars sharing a leaf. The calculator implements the criterion with integer arithmetic in the browser.

## Two stars suffice

Let $F$ be the graph of the deleted edges. Write $f$ for its size, $P$ for its number of unordered incident edge pairs, and $L$ for its number of triangles. Inclusion-exclusion gives

$$D=fM-W,\qquad W=P-L,\qquad 0\le W\le T_f.$$

Assume the two conditions. Put $r=w-T_u$. Take the least nonnegative $j$ with $r\le T_{j+1}$ and put $b=r-T_j$. Minimality and $r<u$ give

$$0\le b\le j\le u,\qquad u+j\le e.$$

Delete two stars with $u,j$ leaves, sharing exactly $b$ leaves. Keep the edge between their centers. If $j=0$ use just the first star. Delete a disjoint matching of size $e-u-j$ away from the stars. The deletion graph is bipartite. Its centers and shared leaves contribute $T_u+T_j+b=w$. Since $D\le T_{n-1}$, we have $e\le\lceil(n-1)/2\rceil$. Thus the $2e$ vertices that suffice for all deleted edges fit within $n$.

## Gaps at a fixed edge budget

Conversely, $D\le fM$ implies $f\ge e$. First suppose $f=e$, so $W=w$. Since $T_u\le w\le T_e$ and $e\ge1$, we have $u\le e$. Write $v=e-u$ and suppose $w>T_u+T_{v+1}$. As $w<T_u+u$, this forces $u\ge T_{v+1}+2\ge2v+1$.

Take a vertex of maximum degree $d$ in $F$. Its star alone gives correction $T_d$. Deleting further edges cannot decrease the correction, so $d\le u$. Separate these spokes from the remaining edges. Each remaining edge meets at most two spokes. If it meets two, the resulting triangle cancels one incidence. Hence

$$W\le T_d+T_{e-d}+(e-d)=T_d+T_{e-d+1}.$$

For $d\ge v+1$, the right side is convex in $d$ and equals $T_u+T_{v+1}$ at both ends of $[v+1,u]$. If $d\le v$, each deleted edge meets at most $2(v-1)$ others. Thus

$$W\le P\le(u+v)(v-1)\le T_u+T_{v+1}.$$

The last step uses $T_u\ge uv$ and $u\ge T_{v+1}$. Both cases contradict the assumption.

## Why extra deletions cannot help

Could a graph with $f>e$ evade the test? Just $e+1$ of its deleted edges destroy at least $(e+1)M-T_{e+1}$ triangles. This would force

$$T_{e+1}\ge(e+1)M-D=M+w>2w.$$

Yet failure of the test forces $T_{e+1}\le2w$. Indeed, if $e<u$ then $T_{e+1}\le T_u\le w$. Otherwise set $v=e-u$ as before. We have $w\ge T_u+T_{v+1}+1$ and $u\ge2v+1$. Put $t=u-v-1\ge v$. Expanding gives

$$2(2w-T_{e+1})\ge t^2-t-2v+2\ge(t-1)(t-2)\ge0.$$

The last inequality uses integrality. This proves the test. For the inverse problem let $m$ be the least integer with $\binom m3\ge k$. Test $m$ once. The minimum order is $m$ on success and $m+1$ otherwise.

## Verification

Extract the project and run lake update. Then run lake build. TriangleSpectrum.spectrum proves that the integer function feasible is equivalent to the existence of a finite Mathlib graph with exactly k three-cliques. Theorem inverse gives the minimum order. The formal proof updates the correction by deleting a vertex. For small degrees it uses a looser bound in W_small_degree followed by small_estimate. The web calculator implements the formula separately.

## Source and scope

Christian Stump · 2015-10-15 · [OEIS A263340](https://oeis.org/A263340) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A263/A263340.seq). The problem is [Ben Golub’s 2012 question](https://mathoverflow.net/questions/107944/is-it-possible-to-have-t-triangles-in-some-graph-on-n-vertices). Aaron Meyerowitz discussed inclusion-exclusion and Brendan McKay also considered the inverse problem. Compare [Caro, Lauri and Zarb on line graph feasibility](https://arxiv.org/abs/2107.13806). The line graph has $P$ edges, while this problem uses $P-L$. We determine which entries of [A263340](https://oeis.org/A263340) are nonzero and give the exact choice in [A400369](https://oeis.org/A400369). This note has not been peer reviewed and makes no claim of priority.
