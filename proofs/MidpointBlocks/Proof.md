# Three recurrences from the midpoint of a block

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Pair each integer with its reflection in the block. For cubic endpoints the correction to the harmonic mean cancels the curvature term at the midpoint. The resulting floors have simple differences at steps one, two or four.

## Three endpoint families

Let $g$ be a strictly increasing map from the nonnegative integers to themselves. We use the ordinary harmonic mean and index the first block by $n=0$. Write $\ell=g(n+1)-g(n)$ and set

$$H_n=\frac{\ell}{\displaystyle\sum_{g(n)<j\le g(n+1)}1/j},\qquad s_n=\lfloor H_n\rfloor.$$

All parameters are integers, with $a>0$ in each row. Put $E s_n=s_{n+1}$ and $\Delta=E-1$. The following identities hold for all sufficiently large $n$.

$$\begin{aligned}g(n)=an^2+bn+c&\quad\Longrightarrow\quad \Delta^3s=0,\\ 2g(n)=an^2+bn+c&\quad\Longrightarrow\quad \Delta^2(E^2-1)s=0,\\ g(n)=an^3+bn^2+cn+f&\quad\Longrightarrow\quad \Delta^3(E^4-1)s=0.\end{aligned}$$

## The correction from symmetric pairs

Write $A=(g(n+1)+g(n)+1)/2$ and $z=j-A$. Let $d$ be the degree. Since $\ell/A=O(1/n)$, the remainder below is uniform over the block.

$$\frac12\left(\frac1{A-z}+\frac1{A+z}\right)=\frac{A}{A^2-z^2}=\frac1A+\frac{z^2}{A^3}+O\left(\frac{\ell^4}{A^5}\right).$$

The mean squared distance of $\ell$ consecutive integers from their midpoint is $(\ell^2-1)/12$. Averaging and taking the reciprocal gives

$$H_n=A-\frac{\ell^2-1}{12A}+O\left(\frac{\ell^4}{A^3}\right).$$

The error is $O(n^{d-4})$, which tends to zero here. Put $x=n+1/2$. For either quadratic, use the notation $2g(n)=an^2+bn+c$. Then $A=g(x)+1/2+a/8$ and $\ell=ax+b/2$, so the correction tends to $a/6$.

For a cubic, $A=g(x)+1/2+(3ax+b)/4$ and $\ell=3ax^2+2bx+c+a/4$. Both leading terms cancel in $\ell^2-(9ax+3b)A$, leaving degree at most two. Thus the correction differs from $(3ax+b)/4$ by a quantity tending to zero.

## One fixed offset handles the floor

Write $H_n=T(n)/q+o(1)$. The calculation gives the following two integer polynomials.

$$\begin{aligned}q=12,\quad T_2(n)&=12\left(g(x)+\tfrac12-\tfrac{a}{24}\right),\\ q=8,\quad T_3(n)&=8\left(g(x)+\tfrac12\right).\end{aligned}$$

An error tending to zero leaves a possible ambiguity at integers. The [sign theorem in the preceding note](https://power-series-lean-notes.sparseridge256.chatgpt.site/PolynomialBlocks-en.html) applies to these polynomials of the same degree as $g$. Eventually $qH_n-T(n)$ is always nonnegative or always negative. Its absolute value is eventually below one, so for one fixed $t\in\{0,1\}$ we have

$$s_n=\left\lfloor\frac{T(n)-t}{q}\right\rfloor\qquad(n\ \text{large}).$$

Lean bounds the error using the fourth-order estimate from the preceding note and polynomial degree comparisons. Both rounding cases use the same shift lemma.

## The offset disappears under a shift

When $q$ divides $T(n+k)-T(n)$, the change in the floor equals this quotient. Returning to the notation of the three rows and putting $y=2n+1$, expansion gives

$$\begin{aligned}s_{n+1}-s_n&=2an+2a+b,\\s_{n+2}-s_n&=2an+3a+b,\\s_{n+4}-s_n&=3ay^2+(24a+4b)y+64a+16b+4c.\end{aligned}$$

Take two further differences of each linear expression and three of the quadratic. In order of increasing lag the coefficient lists are $(3,-3,1)$, $(2,0,-2,1)$ and $(3,-3,1,1,-3,3,-1)$. Trailing zeros allow for the finite initial exceptions.

The second list is printed as “2, 0-, -1, 2”. If “0-” is read as zero, this interpretation fails. Subtracting the proved recurrence would give $s_{n+1}+s_n=0$ eventually and hence $s_{n+2}=s_n$, contradicting the nonconstant increment in the second row.

## Verification

Extract the project and run lake update. Then run lake build. MidpointBlocks.quadratic_form and cubic_form give the floor representations. Theorems integer_recurrence, half_recurrence and cubic_recurrence verify the three lists. Theorem literal_fails rules out the indicated reading.

## Source and scope

Clark Kimberling · 2013-07-01 · [OEIS A227012](https://oeis.org/A227012) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A227/A227012.seq). This treats [the three coefficient questions in the A227012 comments](https://oeis.org/A227012#COMMENTS) for the ordinary harmonic mean, including the odd coefficients in the second row. The first row says order two but lists three coefficients. We use the displayed coefficients and make no claim of minimality. A public solution already covers [the pure cube](https://lefttosolve.com/p/oeis-a227012). This note has not been peer reviewed and makes no claim of priority.
