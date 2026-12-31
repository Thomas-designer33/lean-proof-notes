# Four coefficients rule out all-real roots

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Does row $n$ have $n$ distinct positive real roots? For every $n\ge219$ it has fewer than $n$ real roots even with multiplicity. The four coefficients below the leading term already contradict Cauchy–Schwarz.

## A necessary condition for real roots

Suppose that all roots are real. List them with multiplicity and divide each by $2^{n-1}$ to obtain $y_1,\ldots,y_n$. Write $p_j=\sum_i y_i^j$. Cauchy–Schwarz for the vectors $(y_i)$ and $(y_i^2)$ requires

$$p_2p_4-p_3^2\ge0.$$

The condition allows negative and repeated roots. We will compute its left side directly from the matrix.

## Four subdiagonals of the inverse

The original entries are $W(n,k)=\binom nk 2^{k(n-k)}$. Let $b_j$ be the first column of the inverse. Selecting nested subsets in either order gives the same binomial factor, and the powers of two agree. Thus

$$W(n,j)W(j,k)=W(n,k)W(n-k,j-k).$$

The inverse entry is consequently $W(n,k)b_{n-k}$. In the matrix product, removing $W(n,k)$ leaves the product of row $n-k$ with the first column. Writing $R_n$ for the inverse row polynomial gives

$$R_n(x)=x^n-\sum_{j<n}W(n,j)R_j(x),\qquad R_0=1.$$

Taking constant terms gives $b_0=1,\ b_1=-1,\ b_2=3,\ b_3=-25,\ b_4=543$. Let $e_j$ be the elementary symmetric sums of the scaled roots. Viète’s formulas give

$$e_j=\frac{(-1)^jW(n,n-j)b_j}{2^{j(n-1)}}=\frac{(-1)^j\binom nj b_j}{2^{j(j-1)}}.$$

## A negative determinant

Newton’s identities give $p_1=e_1$, $p_2=e_1p_1-2e_2$, $p_3=e_1p_2-e_2p_1+3e_3$ and $p_4=e_1p_3-e_2p_2+e_3p_1-4e_4$. Substitution yields

$$\begin{aligned}4p_2&=n(n+3),\\128p_3&=n(9n^2+69n+50),\\24576p_4&=n(481n^3+7098n^2+13739n+3258).\end{aligned}$$

After clearing denominators, a cubic controls the sign.

$$98304(p_2p_4-p_3^2)=-n^2(n-1)(5n^3-1084n^2-2151n-5226).$$

The diagram compares $5n-1084$ with $2151/n+5226/n^2$. For an exact sign check put $u=n-219\ge0$. The cubic in parentheses becomes

$$5u^3+2201u^2+242472u+51276>0.$$

The determinant is strictly negative, a contradiction. Every row with $n\ge219$ has a nonreal root. The bound suffices to refute the assertion. It does not locate the first such row.

## Verification

Extract the project and run lake update. Then run lake build. BalaRoots.inverse and recurrence verify the original matrix and row recursion. Theorem moments retains the scale factors for the unscaled roots. Theorems not_split and fewer_real_roots exclude splitting over the reals and show that the real roots do not account for the degree.

## Source and scope

Peter Bala · 2013-04-09 · [OEIS A224069](https://oeis.org/A224069) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A224/A224069.seq). This treats the real-rootedness question in the [formulas for A224069](https://oeis.org/A224069#FORMULA), the inverse of [A111636](https://oeis.org/A111636). Ordering all $n$ roots on the real line as proposed fails for large $n$. Convergence for a fixed index among the positive real roots alone is a separate question. This note has not been peer reviewed and makes no claim of priority.
