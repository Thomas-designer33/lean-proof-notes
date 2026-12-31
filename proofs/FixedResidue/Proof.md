# The strongest congruence behind a final 6

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Define a two-parameter family with Stirling numbers $S(n,k)$ of the second kind. For $a=1,b=3$ the entry observes a final 6 from the second term onward. All those terms are 16 modulo 30, and the positive moduli giving a single residue are exactly the divisors of 30.

## Move the recurrence onto the weights

$$A(n)=\sum_{k=1}^{n}S(n,k)\,\frac{(k+a)!(k+b)!}{(1+a)!(1+b)!}\qquad(a,b\ge0).$$

Let $w_i$ be the factorial ratio for column $i+1$. It starts at one and each step multiplies by $(i+2+a)(i+2+b)$. Applying the Stirling recurrence and combining columns produces a quadratic polynomial.

$$P(i)=(i+2+a)(i+2+b)+i+1,\qquad D_i=w_iP(i).$$

$$A(n+2)=P(0)+\sum_{i=1}^{n} S(n+1,i+1)D_i.$$

The diagonal entries equal one. Thus every difference $A(n+2)-P(0)$ is divisible by $M$ exactly when every $D_i$ for $i\ge1$ is divisible by $M$. For necessity, remove the known earlier terms one row at a time.

## Why three numbers suffice

A quadratic has zero third difference. Multiply the identity by $w_{i+3}$. Every earlier weight divides this one, so a common divisor of three consecutive terms passes to the next term.

$$P(i+3)+3P(i+1)=3P(i+2)+P(i).$$

The optimal modulus is therefore $\gcd(D_1,D_2,D_3)$. For the original parameters $P(0)=16$ and the three numbers are 390, 13680 and 655200. Their greatest common divisor is 30.

## Verification

Extract the project and run lake update. Then run lake build. FixedResidue.normalized verifies the normalization, shift and optimal give the general formula, and sharp and last specialize it.

## Source and scope

Karol A. Penson & Katarzyna Gorska · 2015-10-02 · [OEIS A261833](https://oeis.org/A261833) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A261/A261833.seq). See [A261833](https://oeis.org/A261833#COMMENTS). The related [Stirling truncation note](https://power-series-lean-notes.sparseridge256.chatgpt.site/StirlingCut-en.html) handles omitted columns. Here the goal is a single residue for the whole sequence from its second term. This note has not been peer reviewed and makes no claim of priority.
