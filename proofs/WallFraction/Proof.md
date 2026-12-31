# Where the continued fraction starts

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Shift the index by one and both weights emerge from the same Gaussian binomial recurrence. The proof also gives the error at every depth.

## The missing shift

With the index in the entry, $a(0)=1$ and $a(n+1)=\prod_{i=1}^{n}(1+2^i)$. The proposed fraction starts with $1+3x$, while $a(1)=1$. The precise identity is

$$S(x)=\cfrac{1}{1-\cfrac{3x}{1-\cfrac{2x}{1-\cfrac{10x}{1-\cfrac{12x}{1-\cdots}}}}}=\sum_{n\ge0}a(n+1)x^n,\qquad A(x)=1+xS(x).$$

We use two parameters $q,c$. At $q=c=2$ the weights become $3,2,10,12,\ldots$ as in the entry.

## Replace one end of the product

Write $B_j(n)=\genfrac{[}{]}{0pt}{}{n+j}{j}_q$. Define it by the first recurrence with $B_0(n)=B_j(0)=1$. Induction gives the second identity without ever dividing by $q^r-1$.

$$\begin{aligned}B_{j+1}(n+1)&=B_j(n+1)+q^{j+1}B_{j+1}(n),\\(q^{n+1}-1)B_j(n+1)&=(q^{j+1}-1)B_{j+1}(n).\end{aligned}$$

Set $P_j(n)=\prod_{i=0}^{n-1}(1+cq^{j+i})$. Define two neighboring series that differ only in the starting point of this product.

$$[x^n]G_j=B_j(n)P_j(n),\qquad [x^n]H_j=B_j(n)P_{j+1}(n).$$

In degree $n+1$ of $H_j-G_j$, subtracting the old first factor from the new last one gives $cq^j(q^{n+1}-1)$. The second identity trades $n$ for $j$ in parentheses. The first recurrence handles the other difference directly. Put $H_{-1}=1$. Then

$$\begin{aligned}G_j-H_{j-1}&=x\underbrace{q^j(1+cq^j)}_{w_{2j}}H_j,\\ H_j-G_j&=x\underbrace{cq^j(q^{j+1}-1)}_{w_{2j+1}}G_{j+1}.\end{aligned}$$

## From differences to ratios

Arrange $f_0,f_1,\ldots=1,G_0,H_0,G_1,H_1,\ldots$. The two relations become $f_{k+1}=f_k+xw_k f_{k+2}$. Taking consecutive ratios adds exactly one level.

$$\frac{f_{k+1}}{f_k}=\frac{1}{1-xw_k f_{k+2}/f_{k+1}}.$$

Use $h$ weights and replace the final ratio by $1$, giving $U_h/V_h$. Cross multiplication at each level contributes a factor $xw_k$ to the error.

$$V_h G_0-U_h=x^{h+1}\left(\prod_{k=0}^h w_k\right) f_{h+2}.$$

Both $V_h$ and $f_{h+2}$ have constant term $1$. This proves coefficientwise convergence. The coefficient of $x^{h+1}$ in the error is $\prod_{k=0}^h w_k$, which can vanish in a general commutative ring.

## Verification

Extract the project and run lake update. Then run lake build. WallFraction.identity proves the residual over any commutative ring. A028362 and offset give the integer specialization and the index correction.

## Source and scope

Peter Bala · 2023-09-27 · [OEIS A028362](https://oeis.org/A028362) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A028/A028362.seq). The starting point is the entry’s product. Classical background includes [little q-Laguerre moments, §3.2.4](https://d-nb.info/1045763829/34#page=39) and [Koekoek and Swarttouw, recurrence (3.20.3)](https://arxiv.org/pdf/math/9602214#page=86). The direct formal-series proof treats neither code enumeration nor analytic convergence. This note has not been peer reviewed and makes no claim of priority.
