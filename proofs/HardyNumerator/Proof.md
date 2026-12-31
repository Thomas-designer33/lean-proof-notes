# How one numerator becomes another denominator

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Wolfdieter Lang observed that the reduced numerator of a Hardy partial sum seems to equal the denominator of a matrix column sum. There is a factor of two to account for. The parity of the first numerator resolves it.

## A one-step telescoping identity

Use $(-1)!!=0!!=1$. Write $H_n$ for the partial sum in [A278145](https://oeis.org/A278145) and define $F_n$ as follows.

$$H_n=\sum_{j=0}^{n}\frac1{j+1}\left(\frac{(2j-1)!!}{(2j)!!}\right)^2,\qquad F_n=\frac{((2n+1)!!)^2}{(n+1)((2n)!!)^2}.$$

Extracting the common double factorials in two adjacent values of $F$ leaves just $(2n+3)^2-4(n+1)(n+2)=1$. Hence

$$F_{n+1}-F_n=\frac1{n+2}\left(\frac{(2n+1)!!}{(2n+2)!!}\right)^2.$$

Since $H_0=F_0=1$, we have $H_n=F_n$. The numerator displayed for $F_n$ is odd, so it remains odd after reduction.

## Accounting for the factor of two

Take the factorial expression for the BG2 column sum in [A161736](https://oeis.org/A161736) at column $n+2$. Split the factorial into even and odd factors and simplify with $(2n)!!=2^n n!$.

$$S_{n+2}=\frac{2^{4n+3}((n+1)!)^4}{(n+1)((2n+2)!)^2}=\frac{2}{F_n}.$$

If $H_n=u/v$ is reduced, then $S_{n+2}=2v/u$. Since $u$ is coprime to $v$ and is odd, this fraction is already reduced. For every $n\ge0$ we obtain

$$\operatorname{num}(H_n)=\operatorname{den}(S_{n+2})=\mathrm{A161736}(n+2).$$

## Verification

Extract the project and run lake update. Then run lake build. HardyNumerator.closed evaluates the finite sum, reciprocal and oddNum establish the product and parity, and Lang uses reduced rational representations to conclude.

## Source and scope

Wolfdieter Lang · 2016-11-14 · [OEIS A278145](https://oeis.org/A278145) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A278/A278145.seq). This verifies the [numerator prediction in A278145](https://oeis.org/A278145#COMMENTS) using [the factorial formula in A161736](https://oeis.org/A161736#FORMULA). The argument requires no limit of the Hardy series. The analytic evaluation of the original matrix columns lies outside this proof. This note has not been peer reviewed and makes no claim of priority.
