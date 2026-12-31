# Two generating functions for round-robin folding

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Colin Barker proposed generating functions for round-robin folding in three and four dimensions. Think of the exponents as a moving window. A full turn simply doubles an auxiliary variable. This proves the formulas in both [A274626](https://oeis.org/A274626) and [A274627](https://oeis.org/A274627).

## One shift and a full turn

Fix $d>0$ and let $u_j=2^{\lfloor j/d\rfloor}$. Introduce a parameter $a$. We seek $F_1$.

$$P_n(a)=\prod_{i=0}^{d-1}(a u_{n+i}-1),\qquad F_a=\sum_{n\ge0}P_n(a)x^n.$$

Since $u_{n+d}=2u_n$, we have $P_{n+d}(a)=P_n(2a)$. Thus $J_a=F_a-x^dF_{2a}$ retains only the first turn. In particular $J_1=0$. During this turn the outgoing factor is $a-1$ and the incoming one is $2a-1$. Multiplying by the associated linear polynomial telescopes the terms

$$\big(a-1-(2a-1)x\big)J_a=(a-1)^{d+1}-(a-1)(2a-1)^dx^d.$$

## Cancel the intermediate degrees

The constant in $P_n(a)$ is $(-1)^d$, and its leading coefficient is $2^n$ since the product of the $u$ factors doubles at each shift. Replacing $a$ by $2a$ multiplies degree $j$ by $2^j$. Subtracting the corresponding multiples successively removes every intermediate degree. For dimensions three and four respectively this gives

$$F_4-6F_2+8F_1=\frac{24}{1-2x}-\frac3{1-x},$$

$$F_8-14F_4+56F_2-64F_1=\frac{1344}{1-2x}-\frac{21}{1-x}.$$

## The two original formulas

Substitute the first-turn identities to eliminate $F_2,F_4,F_8$. Writing $A_d$ for $F_1$ at dimension $d$ gives

$$A_3=\frac{x^3(1+2x^2)}{(1-x)(1-2x)(1-2x^3)(1-4x^3)},$$

$$A_4=\frac{x^4(1+2x^2+6x^3+4x^4+8x^6)}{(1-x)(1-2x)(1-4x^4)(1-2x^4)(1-8x^4)}.$$

## Verification

Extract the project and run lake update. Then run lake build. RoundRobin.strip holds in every positive dimension. Theorems cubic and quartic verify elimination, while three and four prove the generating functions from the floor products.

## Source and scope

N. J. A. Sloane · 2016-07-05 · [OEIS A274626](https://oeis.org/A274626) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A274/A274626.seq). Both empirical formulas were recorded by Colin Barker on July 6, 2016. The four-dimensional entry [A274627](https://oeis.org/A274627#FORMULA) writes $1-4x^4$ as $(1-2x^2)(1+2x^2)$. Lean uses that factorization. This note has not been peer reviewed and makes no claim of priority.
