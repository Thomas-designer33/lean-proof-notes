# A binary ruler in an infinite product

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Reduce the coefficients of A170849 modulo two. Jeremy Gardiner suggested that the resulting word gives the prefixes in A253585. Numbering both positions and occurrences from zero, the $j$-th one is exactly at $4j-s_2(j)$, where $s_2$ is binary digit sum.

## One exponent for each binary digit

Each factor of the original product reduces to two terms modulo two

$$\prod_{k\ge2}(1+3x^{2^k-1}+2x^{2^k})\equiv\prod_{i\ge0}(1+x^{4\cdot2^i-1})\pmod2.$$

Use the set bits of $j$ to record the nonconstant choices. Their exponents add to $p_j=4j-s_2(j)$. More precisely, the first $m$ factors reduce to $\sum_{j<2^m}x^{p_j}$ since adding a new high bit increases the digit sum by one. Each fixed coefficient eventually stabilizes.

## Carries give the zero runs

Incrementing $j$ removes $\nu_2(j+1)$ trailing ones and creates a new one. Therefore

$$p_{j+1}-p_j=3+\nu_2(j+1).$$

Positions increase strictly, so two choices never cancel at a degree. Each one stands alone, followed by $2+\nu_2(j+1)$ zeros. These are precisely the run lengths $R(2j+1)$ and $R(2j+2)$ for the ruler function $R(t)=1+\nu_2(t)$, starting at $p_0=0$.

## Verification

Extract the project and run lake update. Then run lake build. RulerProduct.stable proves coefficient stabilization, reduction handles the product, and parity and runs give the odd positions and all run lengths.

## Source and scope

Jeremy Gardiner · 2015-01-04 · [OEIS A253585](https://oeis.org/A253585) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A253/A253585.seq). See the observation in [A253585](https://oeis.org/A253585#COMMENTS), the product in [A170849](https://oeis.org/A170849), the word [A252488](https://oeis.org/A252488) and the ruler sequence [A001511](https://oeis.org/A001511). This note has not been peer reviewed and makes no claim of priority.
