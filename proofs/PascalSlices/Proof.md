# Slices of Pascal’s difference pyramid

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Klee cut triangles from a family of polynomial coefficients and observed that successive slices appear to differ by a single forward difference. A single extra factor explains why.

## Shift the coefficient index

Let $T(n,k,m)$ be the coefficient of $z^m$ in $(1-z)^k(1+z)^{n-k}$. This agrees with the entry’s definition by the $m$-th derivative at zero divided by $m!$. Row $i$ of slice $x$ is

$$T_x(i,j)=T(2x+i,x,x+j)=[z^{x+j}](1-z)^x(1+z)^{x+i}.$$

Increasing $x$ by one multiplies the polynomial of row $i+1$ in the old slice by $1-z$ and advances the coefficient index by one. Hence

$$T_{x+1}(i,j)=T_x(i+1,j+1)-T_x(i+1,j).$$

## Jump across any number of slices

Write $\Delta f(j)=f(j+1)-f(j)$. Repeating the identity $h$ times gives $T_{x+h}(i,\cdot)=\Delta^h T_x(i+h,\cdot)$. Since slice zero is Pascal’s triangle,

$$T_x(i,j)=\sum_{r=0}^x(-1)^{x-r}\binom{x}{r}\binom{i+x}{j+r}.$$

## The reflection sign

Slice zero is symmetric about each row midpoint. Every difference swaps the two adjacent terms under reflection and reverses the sign. Induction gives

$$T_x(i,i-j)=(-1)^xT_x(i,j)\quad(0\le j\le i).$$

Consequently every even-indexed row of every odd slice has zero at its center.

## Verification

Extract the project and run lake update. Then run lake build. PascalSlices.derivativeAtZero checks the definition, step and jump relate slices, and formula, mirror and center give the consequences.

## Source and scope

Bradley Klee · 2016-02-22 · [OEIS A268533](https://oeis.org/A268533) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A268/A268533.seq). See the [triangular slice observation in A268533](https://oeis.org/A268533#COMMENTS). This note concerns the integer coefficient triangles. This note has not been peer reviewed and makes no claim of priority.
