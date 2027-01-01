# The first missing triangle count

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

On $20$ vertices every integer from $0$ through $1027$ occurs as a triangle count, but $1028$ does not. Two triangular intervals suffice to locate the first gap directly. We also determine its distance from the maximum up to a linear error.

## A tie between two intervals

Take $n\ge4$ and set $C=\binom n3$, $M=n-2$ and $T_i=\binom i2$. Let $F_n$ be the first nonnegative integer that cannot occur as a triangle count, and set $\Delta_n=C-F_n$. Two rounding functions locate the triangular intervals.

$$I(w)=\left\lfloor\frac{1+\sqrt{8w+1}}{2}\right\rfloor,\qquad J(r)=\begin{cases}0&r=0,\\I(r-1)&r>0.\end{cases}$$

For integers $0\le w<M$, put $i=I(w)$. Think of $w$ as the correction for overlapping deletions. Its minimum edge budget is

$$h(w)=i+J(w-T_i).$$

Write $H$ for the largest budget and $w_*$ for its earliest occurrence. Then

$$\boxed{\Delta_n=(H-1)M-w_*,\qquad F_n=C-\Delta_n.}$$

The figure shows the last two blocks for $n=20$, with $w$ horizontal and $h(w)$ vertical. Both $14$ and $17$ reach $8$. Taking the earlier $14$ gives $\Delta_{20}=7\cdot18-14=112$ and $F_{20}=1140-112=1028$.

## Why the earliest maximum wins

For each positive deficit $D=C-k$ write $D=eM-w$ uniquely with $0\le w<M$. The [triangle spectrum criterion](https://power-series-lean-notes.sparseridge256.chatgpt.site/TriangleSpectrum-en.html) characterizes the set $\mathcal T_n$ of attainable counts.

$$k\in\mathcal T_n\quad\Longleftrightarrow\quad h(w)\le e.$$

Indeed, $J(r)$ is the smallest nonnegative $j$ with $r\le T_{j+1}$. The necessity argument in the previous note applies to every positive deficit. For low counts, sufficiency follows by adding isolated vertices.

To minimize an unavailable count, first maximize $e$ and then minimize $w$. Each extra unit of budget adds $M$ to the deficit, more than the entire range of $w$. Since $h(1)=2$, the choice $e=H-1$ is positive. Also $i\le T_i+1$ and $J(r)\le r$, so $h(w)\le w+1$. The selected deficit lies within range.

$$0<(H-1)M-w_*\le M^2\le C=\binom{n-2}3+M^2.$$

## Only two candidates

Within $T_i\le w<T_{i+1}$ the budget starts at $i$ and never decreases with $r=w-T_i$. The maximum of a full block is $i+J(i-1)$, strictly increasing with $i$. Set $a=I(M-1)$ and $R=M-1-T_a$. Only these two pairs remain.

$$(i,j)\in\big\{(a-1,J(a-2)),\ (a,J(R))\big\}.$$

Take the pair with larger $i+j$, choosing the first pair in a tie. Since $J$ first reaches a positive $j$ at $T_j+1$, we obtain a formula without a search.

$$H=i+j,\qquad w_*=T_i+\begin{cases}0& j=0,\\T_j+1&j>0.\end{cases}$$

## Two leading terms with an explicit error

Set $s=\sqrt{2M}$ and $t=\sqrt{2s}$. Then

$$(s+t-5)M<\Delta_n\le(s+t)M.$$

It suffices to control rounding. Write $H=a+\ell$. The two candidates give $\ell\ge0$, $J(a-2)\le\ell+1$ and $\ell\le J(a-1)$. Hence

$$T_a<M\le T_{a+1},\qquad a\le T_{\ell+2}+2,\qquad T_\ell+1\le a-1.$$

The first inequality yields $a-\tfrac12\le s\le a+\tfrac12$. The third gives $(\ell-\tfrac12)^2\le 2s$. When $\ell\ge1$, the second yields

$$2s\le2a+1\le\ell^2+3\ell+7\le(\ell+\tfrac52)^2.$$

If $\ell=0$, the second candidate forces $R=0$, so $M=T_a+1$ and $s\le a\le3$. Again $t\le\ell+\tfrac52$. Combining the bounds gives $H-1\le s+t\le H+3$. Substitution in the formula for $\Delta_n$ with $0\le w_*<M$ proves the error bound. Equivalently,

$$\Delta_n=\sqrt2\,M^{3/2}+2^{3/4}M^{5/4}+O(M),\qquad \frac{\Delta_n}{n^2}\longrightarrow0.$$

## Verification

Extract the project and run lake update. Then run lake build. FirstMissing.peak_spec finds the earliest maximum. Theorem first_spec proves that the stated count is missing and all smaller counts occur. Theorems two_term and subquadratic give the explicit bounds and the limit. The browser calculator implements the rounding formulas separately.

## Source and scope

Christian Stump · 2015-10-15 · [OEIS A263340](https://oeis.org/A263340) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A263/A263340.seq). See [Ben Golub’s question and Brendan McKay’s answer](https://mathoverflow.net/questions/107944/is-it-possible-to-have-t-triangles-in-some-graph-on-n-vertices). McKay marked the larger data points as tentative and described an apparent quadratic scale in small samples. Our formula follows from the preceding spectrum theorem independently of those data. It locates the first zero in each row of [A263340](https://oeis.org/A263340) for $n\ge4$. The two notes count as one problem. This note has not been peer reviewed and makes no claim of priority.
