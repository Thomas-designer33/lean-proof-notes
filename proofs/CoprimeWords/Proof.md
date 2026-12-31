# From partitions to ordered parts by first differences

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Fix $m=n-k$. Write $U_m(k)$ for the number of unordered partitions of $m+k$ into $k$ pairwise coprime positive parts, and $V_m(k)$ for the corresponding ordered count. One transform takes each diagonal of the first triangle to the same diagonal of the second.

## A unique place for each part above one

Use the family $\mathcal C_m$ of [Note 106](https://power-series-lean-notes.sparseridge256.chatgpt.site/ExcessParts-en.html#question). Its members are finite sets of pairwise coprime integers above 1 with $\sum_{a\in S}(a-1)=m$. For a fixed $S$, assign each element to a different position among $k$ slots and fill the remaining slots with ones.

Conversely, a value appearing at two positions must be 1. Reading the larger values and their positions recovers the assignment. Write $(k)_{\underline r}=k(k-1)\cdots(k-r+1)$, with empty product 1 and value zero for $r>k$. The bijection gives

$$V_m(k)=\sum_{S\in\mathcal C_m}(k)_{\underline{|S|}}.$$

## Eliminating the sets with a first difference

$U_m(r)$ counts the sets of size at most $r$. Thus $U_m(r)-U_m(r-1)$ counts those of size exactly $r$. Set $U_m(-1)=0$ and include the empty partition by taking $U_0(0)=1$ and all other $U_m(0)=0$. Grouping the first sum by size gives

$$V_m(k)=\sum_{r=0}^{k}\bigl(U_m(r)-U_m(r-1)\bigr)(k)_{\underline r}.$$

This also explains the polynomial behavior. For fixed $m$ all the sets lie in $\{2,\ldots,m+1\}$, so the first formula is a single polynomial in $k$. By the bound of Note 106, a positive falling-factorial index $r$ can occur only if $r(r-1)+1\le m$.

## Verification

Extract the project and run lake update. Then run lake build. CoprimeWords.injective, surjective and formula give the position bijection and the first identity. Theorems layer and transform verify the first-difference formula.

## Source and scope

N. J. A. Sloane · 2017-03-05 · [OEIS A282748](https://oeis.org/A282748) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A282/A282748.seq). [A282748](https://oeis.org/A282748) raises the question of a general formula and cites [Shonhiwa's 2006 paper](https://www.fq.math.ca/Papers1/44-4/quarttemba04_2006.pdf). The identity above connects it to [A282749](https://oeis.org/A282749). Pairwise coprimality is essential. A common gcd of one alone would be insufficient. This note has not been peer reviewed and makes no claim of priority.
