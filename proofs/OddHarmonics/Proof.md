# The identity behind a denominator conjecture

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A binomial sum with a squared denominator appears to have the same reduced denominator as an odd harmonic sum. A parameter reveals why their numerators agree too.

## Before taking denominators

Peter Bala asked about equality of reduced denominators in A350670. We prove the following exact equality of rational numbers.

$$(2n+2)\sum_{k=0}^{2n+1}\frac{(-2)^k\binom{2n+1}{k}}{(k+1)^2}=\sum_{j=0}^n\frac1{2j+1}.$$

## Absorb one factor into the binomial coefficient

For rational $z$ put $F_m=\sum_{j=1}^m\binom mj z^j/j$. Pascal's identity and the binomial theorem give

$$F_{m+1}-F_m=\sum_{k=0}^m\binom mk\frac{z^{k+1}}{k+1}=\frac{(1+z)^{m+1}-1}{m+1}.$$

Rewrite $F_{m+1}$ with $(m+1)\binom mk=(k+1)\binom{m+1}{k+1}$ and telescope the differences. For every $m\ge0$ this gives

$$z(m+1)\sum_{k=0}^m\frac{z^k\binom mk}{(k+1)^2}=\sum_{j=1}^{m+1}\frac{(1+z)^j-1}{j}.$$

Take $z=-2$ and $m=2n+1$. On the right the numerator is zero at even indices and $-2$ at odd indices. Cancel $-2$ on both sides.

## Verification

Extract the project and run lake update. Then run lake build. OddHarmonics.parameter, value and bala give the parameter identity, the exact value and the reduced denominator assertion.

## Source and scope

Peter Bala · 2025-11-30 / Wolfdieter Lang · 2022-03-16 · [OEIS A350670](https://oeis.org/A350670) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A350/A350670.seq). The entry cites Berndt, p. 108, Entry 15, for a related sum with a single denominator. This proof treats the squared denominator observation and also gives the numerator in [A350669](https://oeis.org/A350669). It makes no assertion about finite coincidences with other sequences. This note has not been peer reviewed and makes no claim of priority.
