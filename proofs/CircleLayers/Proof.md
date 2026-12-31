# One lattice shell, four copies of a triangular sum

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A half-integral center puts no lattice point on either coordinate axis of symmetry. Each ordered decomposition into triangular numbers then supplies exactly four lattice points. This explains the first difference of the interior count.

## Two signs, one distance

The eight points in A383915 are paired by reflection in $x=1/2$ and $y=1/2$. The corresponding open disk is

$$(2x-1)^2+(2y-1)^2<(2n+1)^2+1.$$

Every integer $x$ is uniquely either $-i$ or $i+1$ for $i\ge0$. These two choices give the same square. With $T_i=i(i+1)/2$,

$$(2x-1)^2=(2i+1)^2=8T_i+1.$$

The vertical coordinate independently gives another index $j$. The disk condition becomes $T_i+T_j<T_n$. Each ordered pair has exactly four choices of signs, even for $i=j$.

## Subtract two disks

Let $S(z)=\sum_{i\ge0}z^{T_i}$. Then $[z^m]S(z)^2$ counts ordered pairs of sum $m$. Replacing the cutoff $T_n$ by any integer $b\ge0$ gives a lattice count of

$$N(b)=4\sum_{0\le m<b}[z^m]S(z)^2.$$

Successive triangular numbers differ by $n+1$. Removing the smaller disk from the larger leaves exactly the coefficient block defining [A162431](https://oeis.org/A162431).

$$a(n+1)-a(n)=4\sum_{m=T_n}^{T_n+n}[z^m]S(z)^2=4\,\mathrm{A162431}(n).$$

The lower endpoint is included. The upper threshold $T_{n+1}$ is excluded because only strictly interior points count.

## Verification

Extract the project and run lake update. Then run lake build. CircleLayers.circle checks the disk inequality, countPairs checks the coefficients, layers allows arbitrary nested integer cutoffs, and conjecture specializes to neighboring indices.

## Source and scope

Michel Marcus · 2025-05-15 · [OEIS A383915](https://oeis.org/A383915) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A383/A383915.seq). We use Paul D. Hanna's coefficient definition of [A162431](https://oeis.org/A162431). The main sequence starts at $n=1$, and the proof also gives the empty-disk extension at $n=0$. This note has not been peer reviewed and makes no claim of priority.
