# A continued fraction for the tangent squared

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Divide each power of the tangent by its factorial. One derivative moves to neighboring powers, and two derivatives return to the same parity. This yields both sets of weights.

## Two sets of weights

Let $T=\tan z$. Extract the even exponential coefficients of $\tfrac12 T^2$ and form their ordinary generating function $S_1$. The proposed identity is

$$S_1(x)=\sum_{n\ge0}(2n)![z^{2n}]\frac{T^2}{2}\,x^n=\cfrac{x}{1+x-\cfrac{9x}{1-\cfrac{8x}{1+x-\cfrac{25x}{1-\cfrac{24x}{1+x-\cdots}}}}}.$$

Pair $k$ has numerator weights $a_k=(2k+1)^2$ and $b_k=4k(k+1)$ for $k\ge1$. Set $b_0=0$.

## Two derivatives

Write $B_m=T^m/m!$. Since $T'=1+T^2$,

$$B'_{m+1}=B_m+(m+1)(m+2)B_{m+2}.$$

Differentiate once more and collect the two returns to the original power. This gives

$$B''_{2j+2}=B_{2j}+(b_j+a_{j+1}-1)B_{2j+2}+a_{j+1}b_{j+1}B_{2j+4}.$$

Put $S_j=\sum_{n\ge0}(2n)![z^{2n}]B_{2j}\,x^n$ and group neighboring terms as $U_j=S_j+b_j S_{j+1}$. The second derivative shifts the even coefficients by one position, so

$$(1+x)S_{j+1}=xU_j+a_{j+1}xU_{j+1}.$$

## The error from a pair of denominators

Both $S_j$ and $U_j$ start with $x^j$. Cancel this common power before forming $R_j=S_{j+1}/U_j$. The relation becomes

$$R_j=\cfrac{x}{1+x-\cfrac{a_{j+1}x}{1-b_{j+1}R_{j+1}}},\qquad R_0=S_1.$$

Replacing $R_{j+1}$ by $p/q$ gives numerator $p'=x(q-b_{j+1}p)$ and denominator $q'=(1+x)(q-b_{j+1}p)-a_{j+1}xq$. The cross-multiplied error factors exactly.

$$q'S_{j+1}-p'U_j=a_{j+1}b_{j+1}x(qS_{j+2}-pU_{j+1}).$$

Ending with $0$ or $x/(1+x)$ covers both truncation parities. After $r$ pairs the first ending misses $\bigl(\prod_{k=1}^{r}a_k b_k\bigr)x^{2r+1}$ as its leading error. The other ending contributes one further factor $a_{r+1}x$. Coefficientwise convergence follows.

## Verification

Extract the project and run lake update. Then run lake build. TangentSquare.tangent proves the formal differential equation, series_coeff identifies the original coefficients and A024283 finds the first nonzero error at every depth.

## Source and scope

Peter Bala · 2020-11-16 · [OEIS A024283](https://oeis.org/A024283) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A024/A024283.seq). The target is Peter Bala’s 2020 alternating-denominator formula in the entry. The proof takes place in rational formal power series and needs no analytic convergence hypothesis. This note has not been peer reviewed and makes no claim of priority.
