# Why equality occurs only at 12

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Replace each proper positive divisor by its own divisor count and add. Leo Hennig observed that the sum seems to equal the original number only at 12. In fact it never exceeds the original number.

## One extra term restores multiplicativity

Write $\tau(n)$ for the divisor count and $S(n)$ for the proposed sum. Restoring the divisor $n$ gives

$$T(n)=S(n)+\tau(n)=\sum_{d\mid n}\tau(d),\qquad T(p^e)=\frac{(e+1)(e+2)}2.$$

The function $T$ counts ordered triples of positive integers with product $n$, hence is multiplicative. For $e\ge1$, increasing the exponent by one at most doubles $T(p^e)$.

## A gap on the odd part

Write $n=2^e m$ with $m$ odd. The growth bound gives $T(2^e)\le 3\cdot 2^e/2$. For odd primes $p\ge5$ the initial ratio is $3/p$, and $T(3^2)/3^2=2/3$. These ratios only decrease thereafter.

Consequently $T(m)\le 2m/3$ unless $m=1$ or $3$. This gives $T(n)\le n$, and subtracting the positive term $\tau(n)$ makes the inequality strict.

## A unique peak

Since $T(3)=3$ and $\tau(3)=2$, we have $3S(2^e)<S(3\cdot 2^e)$. It suffices to study the latter.

$$P(e)=S(3\cdot2^e)=\frac{(e+1)(3e+2)}2,\qquad 2P(e)-P(e+1)=\frac{3e^2-e-6}{2}.$$

The last expression is negative for $e<2$ and positive from $e=2$ onward. Thus $P(e)/2^e$ has the unique maximum $P(2)/4=3$. This gives both the bound and the equality case.

$$S(n)\le n,\qquad S(n)=n\iff n=12\quad(n\ge1).$$

## Verification

Extract the project and run lake update. Then run lake build. ProperTau.oddPart establishes the odd-part bound, peak handles the maximum, and sharp states the conclusion directly for the sum on proper divisors.

## Source and scope

Leo Hennig · 2026-05-02 · [OEIS A394710](https://oeis.org/A394710) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A394/A394710.seq). This settles the uniqueness observation in the comment, where all exponents are one. The sequence definition also permits different positive powers for different terms. The variable-exponent problem is outside this result. This note has not been peer reviewed and makes no claim of priority.
