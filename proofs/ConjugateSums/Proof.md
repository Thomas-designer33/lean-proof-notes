# Three fractional-part sums from one conjugate

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Set $z=(\sqrt3-1)/2$. The powers of $1/z$ grow rapidly, yet a sequence tending to zero determines their fractional parts exactly.

## Powers next to integers

Put $x=1/z=1+\sqrt3$ and $b=\sqrt3-1$. In the binomial expansions, odd powers of the radical cancel in the sum

$$x^m+(-b)^m\in\mathbb Z.$$

Since $0<b<1$, for every positive integer $m$ we get

$$\{x^m\}=\begin{cases}b^m,&m\text{ odd},\\1-b^m,&m\text{ even}.\end{cases}$$

## Sum the two branches

Write $r=bz=2-\sqrt3$. Each geometric ratio below lies strictly between zero and one. The weighted and unweighted odd powers give, respectively,

$$\sum_{j\ge0}\{x^{2j+1}\}z^{2j+1}=\frac{r}{1-r^2}=\frac{\sqrt3}{6}=\frac{z}{2(1-z)},$$

$$\sum_{j\ge0}\{x^{2j+1}\}=\frac{b}{1-b^2}=\frac{3+\sqrt3}{3}=\frac1{1-z}.$$

The weighted even powers contribute a difference of geometric sums.

$$\sum_{j\ge1}\{x^{2j}\}z^{2j}=\frac{z^2}{1-z^2}-\frac{r^2}{1-r^2}=\frac{2\sqrt3-3}{6}.$$

Adding the first identity brings the total back to $z$.

$$\sum_{m\ge1}\{1/z^m\}z^m=\frac{\sqrt3+2\sqrt3-3}{6}=z.$$

## Verification

Extract the project and run lake update. Run lake build. Conjugate.oddPart and Conjugate.evenPart determine the fractional parts. Conjugate.A152422 uses HasSum to prove convergence and all three values.

## Source and scope

Geoffrey Caveney · Paul D. Hanna · 2026-12-06 · [OEIS A152422](https://oeis.org/A152422) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A152/A152422.seq). This note treats Paul D. Hanna’s related identities C.1, C.2 and C.3 together as one problem. This note has not been peer reviewed and makes no claim of priority.
