# Only powers of two survive modulo nine

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

After factoring out the initial $x$, the nonconstant terms that survive modulo nine occur precisely in degrees $1,2,4,8,\ldots$. Each doubling toggles the residue between $6$ and $3$.

## An exception at the first term

Let $A=\sum_{n\ge1}a(n)x^n$, with $a(1)=1$, satisfy

$$A(W)=xA,\qquad W=\frac{A^2}{(1+3A)^2}.$$

The first conjecture asserts divisibility by three at every positive index. The first coefficient is a counterexample. The correct range is $n>1$. We also prove the second conjecture and obtain the full expansion

$$A(x)\equiv x+6x\sum_{k\ge0}(-1)^k x^{2^k}\pmod9.$$

## First multiply by three

Write $A=xF$. Clear the denominator in $WF(W)=x^2F$ and cancel $x^2F$ over the integers to get $F F(W)=(1+3xF)^2$. Work modulo nine from here on. With $D=F-1$ this becomes

$$D=6xF-FD(W).$$

Multiply by three and put $E=3D$. Then $E=-F E(W)$. Since $E$ has zero constant term, a first term in degree $m\ge1$ is impossible. The right side would start at degree at least $2m$. Thus $3F=3$. Multiplying the defining relation for $W$ by three now gives

$$3W=3x^2,\qquad D=6x-F D(W).$$

## Double the exponent and reverse the sign

Put $B_L=6\sum_{k<L}(-1)^k x^{2^k}$. Each coefficient has a factor of three. Thus substituting $W$ has exactly the effect of substituting $x^2$, and multiplying by $F$ has no effect. Hence

$$B_{L+1}=6x-F B_L(W),\qquad D-B_{L+1}=-F(D-B_L)(W).$$

The initial error $D-B_0$ is divisible by $x$. Each step at least doubles the guaranteed order of the error, so $x^{2^L}\mid D-B_L$. This proves the expansion coefficientwise without dividing by three modulo nine.

Taking even and odd $k$ gives $a(4^j+1)\equiv6$ and $a(2\cdot4^j+1)\equiv3\pmod9$. At every other index greater than one, the coefficient is divisible by nine.

## Verification

Extract the project and run lake update. Then run lake build. DoubleOrbit.A372536 addresses both original claims, off_powers proves the remaining divisibility statement and approximation gives the error bound for every cutoff.

## Source and scope

Paul D. Hanna · 2024-05-10 · [OEIS A372536](https://oeis.org/A372536) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A372/A372536.seq). The hypotheses are the integral series, initial term and composition equation in the entry. Lean encodes the inner fraction as $W(1+3A)^2=A^2$, whose denominator has constant term one. This note has not been peer reviewed and makes no claim of priority.
