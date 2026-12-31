# When Bernoulli partial sums begin to alternate

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Put $S_n=\sum_{j=0}^n B_{2j}$ and $a_n=(2n+1)!S_n$. Peter Luschny observed that $(-1)^n a_n<0$ from $n=7$ onward. We prove that this starting point is sharp and bound the size of the sums.

## Use a simple interval in place of exact values

Write $M_j=(-1)^{j+1}B_{2j}$. For $j\ge1$ Euler’s formula gives $2(2j)!\zeta(2j)/(2\pi)^{2j}$. Keep the first summand for a lower bound and compare termwise with $\zeta(2)=\pi^2/6<2$ for an upper bound.

$$\frac{2(2j)!}{(2\pi)^{2j}}\le M_j\le\frac{4(2j)!}{(2\pi)^{2j}}.$$

From $j=4$ onward, $(2j+2)(2j+1)>2(2\pi)^2$. The lower bound for the next term exceeds the upper bound for the present one, so $M_j$ increases strictly.

## The last step before alternation

The first four terms sum to $81/70$, so $S_6=81/70-M_4+M_5-M_6$. Strict increase and $M_6<9/10$ give $0<S_6<81/70$. In particular the desired sign fails at $n=6$.

The same bounds with $6<2\pi<6.3$ give $M_7<5$ and $M_8>13/2$. Thus $0<S_7=M_7+S_6<M_8$.

## An invariant interval

Set $T_n=(-1)^{n+1}S_n$. Once $0<T_n<M_{n+1}$, the next step satisfies

$$0<T_{n+1}=M_{n+1}-T_n<M_{n+1}<M_{n+2}.$$

Induction starts at seven. The factorial multiplier is positive, which proves the claim. From eight onward the partial sum also has strictly smaller magnitude than its last term.

## Verification

Extract the project and run lake update. Then run lake build. BernoulliTurn.envelope uses Mathlib’s hasSum_zeta_nat. Theorem sandwich proves the invariant, while sign, sharp and between cover the sign, threshold and size bound.

## Source and scope

Peter Luschny · 2015-09-21 · [OEIS A260535](https://oeis.org/A260535) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A260/A260535.seq). For the question see [A260535](https://oeis.org/A260535#COMMENTS) and the related observation at [A061053](https://oeis.org/A061053). Euler’s formula is supplied by [Mathlib’s ZetaValues](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/ZetaValues.lean). This note has not been peer reviewed and makes no claim of priority.
