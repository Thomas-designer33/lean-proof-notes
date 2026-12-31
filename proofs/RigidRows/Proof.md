# Marking every maximal element

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A194530 fixes the number of maximal elements at two. Keeping it variable explains the factors $j$ and $j(j+1)/2$ in the two conjectures. They are neighboring binomial coefficients.

## Two columns of one triangle

Start from the functional equation in the entry. The variable $y$ marks nonmaximal elements and $z$ marks maximal ones. Put $\phi=y+z+yz$ and suppress the first argument $y$.

$$W(z)=z+z\bigl(W(\phi)-W(z)\bigr).$$

$$b=(1+y)^{-1},\qquad P_j=\prod_{i=1}^j(1-b^i).$$

We prove the following pair for every $k\ge0$. Setting $k=1$ gives the weights $j$ and $j(j+1)b^{j+1}/2$, precisely the two conjectures.

$$\begin{aligned}[z^{k+1}]W(z)&=\sum_{j\ge0}\binom jk P_j\\&=\sum_{j\ge0}\binom{j+1}{k+1} b^{j+1}P_j.\end{aligned}$$

## Substitute and keep the last term

Since $1+\phi=(1+z)(1+y)$, the substitution acts by multiplication on the base $1+z$. Define

$$U_N(r)=\sum_{j<N}r^jP_j,\qquad V_N(z)=zU_N(1+z).$$

The difference $P_j-P_{j+1}=b^{j+1}P_j$ makes consecutive terms cancel. Taking $r=1+\phi$ and multiplying the first identity by $z$ gives the second.

$$1+(r-1)U_N(r)-rbU_N(rb)=r^NP_N.$$

$$z+z\bigl(V_N(\phi)-V_N(z)\bigr)-V_N(z)=z(1+\phi)^NP_N.$$

Every factor in $P_N$ is divisible by $y$, so $y^N\mid P_N$. The residual eventually vanishes in every fixed total degree. Starting at zero, each pass through the equation raises the minimum total degree of an error by at least one because of the outer factor $z$. This also gives uniqueness.

In Lean we put $z=yu$. Substitution sends $u$ to $1+(1+y)u$, so total degree becomes degree in $y$. For any $N\ge d>n+k+1$, iterate $d$ agrees with $V_N$ at $[y^nz^{k+1}]$. Extracting $z^{k+1}$ from $z(1+z)^j$ gives the first formula.

## One more summation by parts

Replace $b^{j+1}P_j$ in the second formula by $P_j-P_{j+1}$. Pascal's identity gives the exact difference of the two sums truncated at $j<N$.

$$\sum_{j<N}\left(\binom jk-\binom{j+1}{k+1}b^{j+1}\right)P_j=\binom N{k+1}P_N.$$

This last term is again divisible by $y^N$, proving coefficientwise equality.

## Verification

Extract the project and run lake update. Then run lake build. RigidRows.residual retains the boundary term, accuracy controls iteration, both treats every $k$, and A194530 spells out the two specific weights.

## Source and scope

Peter Bala · 2023-08-21 · [OEIS A194530](https://oeis.org/A194530) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A194/A194530.seq). The formalization starts at the listed functional equation and does not reprove its poset interpretation. Compare the earlier interval-order formula recorded in [Andrews and Jelínek, (1)](https://arxiv.org/pdf/1309.6669#page=3). Substituting $x\mapsto y/(1+y)$ and $y\mapsto z/(1+z)$ and removing the empty object gives the same two expressions. This note has not been peer reviewed and makes no claim of priority.
