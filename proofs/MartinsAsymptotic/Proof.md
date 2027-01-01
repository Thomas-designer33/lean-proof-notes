# The leading constant in repeated addition

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The previous proof found the growth exponent of the Martins sequence. A ratio trapped between two positive constants can still oscillate forever. Two interval contractions identify the leading coefficient and prove convergence to it.

## From an exponent to an equivalent

Start with $a(1)=a(2)=1$. Read each term $m$ in turn, adding $m$ to the last term $m$ times and recording each result. Put $\varphi=(1+\sqrt5)/2$ and $\beta=2-\varphi$. We prove

$$\lim_{N\to\infty}\frac{a(N)}{N^\varphi}=\varphi^{2-\varphi}=1.2017833293\ldots$$

Wagner Martins asked about convergence of the log ratio in A364090. The [preceding power bounds](https://power-series-lean-notes.sparseridge256.chatgpt.site/MartinsGrowth-en.html) answer that question. This note goes further for the same recurrence.

## The relative increment

Write $P_n=n+1$ and $A_n=a(P_n)$. Block $i$ adds $A_i$ positions and increases the last term by $A_i^2$. With indices starting at zero, set

$$H_k=2+\sum_{i<k}A_i,\qquad B_k=1+\sum_{i<k}A_i^2.$$

For $n\ge1$, after $k=K(n)$ complete blocks and $r$ further steps, we have

$$P_n=H_k+r,\qquad A_n=B_k+rA_k,\qquad 0\le r<A_k.$$

Thus $k\to\infty$ and $A_{n+1}-A_n=A_k$. Set $K(0)=0$. Consider three ratios

$$E_n=\frac{P_n A_k}{A_n},\qquad V_n=\frac{P_n A_n}{H_{n+1}},\qquad W_n=\frac{H_n A_n}{B_n}.$$

Monotonicity of the increments gives $E_n\ge1$. The previous proof gives $2^{-10}P_n^\varphi\le A_n\le 2^{26}P_n^\varphi$ and $P_k\le 2^7 P_n^\beta$. Substitution and $\varphi\beta=\varphi-1$ yield $E_n\le 2^{50}$. Hence for $n\ge1$ we have $A_{n+1}/A_n=1+E_n/P_n\to1$.

## Two ratios of differences

An interval traps a sequence if every outward enlargement eventually contains the sequence. If $x_n$ increases strictly to infinity, every interval trapping $\Delta y_n/\Delta x_n$ traps $y_n/x_n$ as well. Sum the difference inequalities from a fixed index and divide by $x_n$. The contribution of the starting point vanishes.

For $n\ge1$, taking forward differences of the numerators and denominators of $V,W$ gives

$$\frac{\Delta(P_n A_n)}{\Delta H_{n+1}}=1+E_n\frac{A_n}{A_{n+1}},\qquad\frac{\Delta(H_n A_n)}{\Delta B_n}=1+\frac{E_n}{V_n}.$$

Suppose $[l,u]$ traps $E$, with $1\le l\le u$. The first identity traps $V$ in $[1+l,1+u]$. The second then traps $W$ in

$$I'=\left[1+\frac{l}{1+u},\,1+\frac{u}{1+l}\right].$$

## Inside the last block

We must transfer control of $W_k$ back to $E_n$, even in the middle of a block. Starting from $A_0\le H_0$, use $A_{j+1}\le2A_j$ to get $A_j\le H_j$ by induction. Hence $H_k\le P_n\le H_{k+1}\le2P_n$. Since $V$ is bounded by the preceding step,

$$0\le\frac{r}{P_n}\le\frac{A_k}{P_n}\le\frac{2V_k}{P_k}\longrightarrow0.$$

The fraction contributed by the unfinished block is $\lambda_n=rA_k/A_n=(r/P_n)E_n$, so $\lambda_n\to0$. The block identities give an exact weighted average

$$E_n=(1-\lambda_n)W_k+\lambda_n.$$

Thus $I'$ traps $E$ as well. It preserves containment of $\varphi$ because $\varphi=1+\varphi/(1+\varphi)$. Its width is

$$(u-l)\frac{1+l+u}{(1+l)(1+u)}\le\frac34(u-l).$$

Iterate from $[1,2^{50}+2]$ to obtain $E_n\to\varphi$. The first difference ratio then gives $V_n\to1+\varphi$.

## One constant remains

Since $0\le H_{k+1}-P_n\le A_k$, we get

$$D_n=\frac{P_k A_k}{P_n}=V_k\frac{H_{k+1}}{P_n}\longrightarrow1+\varphi=\varphi^2.$$

Write $R_n=\log A_n-\varphi\log P_n$. Eliminate the common terms in the definitions of $D_n,E_n$ to get

$$R_n=\beta R_k+(\varphi-1)\log D_n-\log E_n.$$

The last two terms sum to a quantity tending to $(2\varphi-3)\log\varphi=(1-\beta)\beta\log\varphi$. Subtract the constant $\beta\log\varphi$ from $R_n$ and call the result $Z_n$. Then

$$Z_n=\beta Z_{K(n)}+o(1).$$

The power bounds make $Z$ bounded. If $[-M,M]$ traps $Z$, so does $[-\beta M,\beta M]$ since $K(n)\to\infty$. This holds for each fixed number of iterations. As $0<\beta<1$, we get $Z_n\to0$. Exponentiating gives the stated constant.

## Verification

Extract the project and run lake update. Then run lake build. The project includes the preceding recurrence and bounds. Theorem relative_increments gives the first limit, centered_limit concludes the second contraction, and martins_asymptotic uses the original indexing.

## Source and scope

Wagner Martins · 2023-07-09 · [OEIS A364090](https://oeis.org/A364090) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A364/A364090.seq). This note and note 208 count as one problem. The leading constant is a strengthening developed here. The entry asks about the growth exponent. This note has not been peer reviewed and makes no claim of priority.
