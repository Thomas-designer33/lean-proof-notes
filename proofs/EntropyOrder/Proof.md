# Even derivatives of a symmetric logarithmic function

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Start at $a_0=4$ with $a_n=8n(2n-1)a_{n-1}$. Paul Reiser observed that these numbers occur among the even derivatives of $f(x)=x\log x+(1-x)\log(1-x)$ at the midpoint. The exact indexing is $a_n=f^{(2n+2)}(1/2)$.

## Differentiate a reciprocal

Set $g(x)=x\log x$. Near the midpoint $g''(x)=1/x$, so

$$g^{(k+2)}(1/2)=(-1)^k k!\,2^{k+1}.$$

Reflection through $x\mapsto1-x$ contributes a minus sign for each derivative. At the midpoint the odd derivatives cancel while even orders double. Consequently

$$f^{(2n+2)}(1/2)=2^{2n+2}(2n)!,\qquad \frac{f^{(2n+2)}(1/2)}{(2n+2)!}=\frac{2^{2n+2}}{(2n+1)(2n+2)}.$$

The derivative formula is the closed form recorded by Václav Kotešovec. Its successive ratio is $8(n+1)(2n+1)$ and it starts at four, verifying the recurrence. The second formula clarifies how the Taylor coefficient is normalized.

## A lower-limit issue in another comment

The entry separately suggests subtracting $2/3$ from $\pi/4$ for a series at $n=0$. With the printed starting index $k=0$ this correction cannot hold. The first summand already equals $2/3$, and all subsequent summands are positive.

$$\sum_{k\ge0}\left(\frac1{4k+1}-\frac1{4k+3}\right)\ge\frac23>\frac\pi4-\frac23.$$

## Verification

Extract the project and run lake update. Then run lake build. EntropyOrder.even, odd and coefficient verify the derivatives and coefficients. Theorem zeroCorrection excludes the proposed corrected sum for the printed lower limit.

## Source and scope

N. J. A. Sloane · 2015-05-04 · [OEIS A257583](https://oeis.org/A257583) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A257/A257583.seq). See [A257583](https://oeis.org/A257583#COMMENTS). The series argument only excludes the stated zero-order correction. It leaves the separate positive-order Euler-number formula untouched. This note has not been peer reviewed and makes no claim of priority.
