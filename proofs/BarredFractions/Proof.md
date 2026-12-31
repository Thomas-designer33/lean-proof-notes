# The first coefficient missed by a continued fraction

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Bala’s Stieltjes fraction for barred preferential arrangements works for every number of bars. The leading error at each finite depth also has a one-line formula.

## Two alternating weights

Partition $k$ labels into $i$ ordered nonempty blocks. Distribute $n$ identical bars among the $i+1$ gaps, including the ends. With $S(k,i)$ denoting Stirling numbers of the second kind, the count is

$$T(n,k)=\sum_{i=0}^k S(k,i)\,i!\binom{n+i}i.$$

Fix $n$ and put $a_j=n+j+1$, $b_j=2(j+1)$. We prove

$$\sum_{k\ge0}T(n,k)x^k=\cfrac1{1-\cfrac{a_0x}{1-\cfrac{b_0x}{1-\cfrac{a_1x}{1-\cfrac{b_1x}{\ddots}}}}}.$$

## A change of basis

For a sequence $u$, set $M_k(u)=\sum_i S(k,i)u(i)$ and $(Lu)(i)=iu(i)+u(i+1)$. The Stirling recurrence gives $M_{k+1}(u)=M_k(Lu)$. Choose

$$U_j(i)=\binom ij\frac{(n+i)!}{(n+j)!},\qquad V_j=U_j+b_j U_{j+1}.$$

Then $M_k(U_0)=T(n,k)$. Pascal’s identity and $i\binom ij=j\binom ij+(j+1)\binom i{j+1}$ give

$$LU_0=a_0V_0,\qquad LU_{j+1}=V_j+a_{j+1}V_{j+1}.$$

Let the coefficients of $x^k$ in $G_j,H_j$ be $M_{k+j}(U_j)$ and $M_{k+j}(V_j)$ respectively. Their constant terms are one. The relations above yield

$$G_0=1+a_0xH_0,\quad H_j=G_j+b_jxG_{j+1},\quad G_{j+1}=H_j+a_{j+1}xH_{j+1}.$$

Taking successive ratios produces exactly the two alternating weights.

## Exact error at any depth

Write $w_1,w_2,\ldots=a_0,b_0,a_1,b_1,\ldots$ and put $R_{-1}=1$, followed by $R_0=G_0,R_1=H_0,R_2=G_1,\ldots$. The equations say $R_j=R_{j-1}+w_{j+1}xR_{j+1}$.

Keep the first $L$ weights and set the tail to one to obtain $P_L/Q_L$, with $Q_L(0)=1$. Adding a level replaces $(P,Q)$ by $(Q,Q-wxP)$. The cross-multiplied error picks up exactly the factor $wx$.

$$Q_LG_0-P_L=x^{L+1}\left(\prod_{i=1}^{L+1}w_i\right)R_{L+1}.$$

All weights are positive and $R_{L+1}(0)=1$. Hence the coefficients agree through degree $L$ and the first difference, in degree $L+1$, is exactly the product above. This proves coefficientwise convergence.

## Verification

Extract the project and run lake update. Then run lake build. BarredFractions.start begins with the Stirling formula. even_level and odd_level give the alternating relations, error_step adds two levels, and A226513, first_missed and leading_pos handle every depth.

## Source and scope

N. J. A. Sloane · Peter Bala · 2023-08-27 · [OEIS A226513](https://oeis.org/A226513) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A226/A226513.seq). The Stirling formula is from [Ahlbach, Usatine and Pippenger](https://doi.org/10.37236/2482). See [A226515](https://oeis.org/A226515), [A226738](https://oeis.org/A226738), [A226739](https://oeis.org/A226739) and [A226740](https://oeis.org/A226740) for particular rows including earlier continued fractions by Gladkovskii. This derivation treats all rows together. This note has not been peer reviewed and makes no claim of priority.
