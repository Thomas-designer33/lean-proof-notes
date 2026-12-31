# Which moduli survive base-nine reversal?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Write a positive integer in base nine, set aside its trailing zeros, reverse the other digits and restore the zeros. Call the result $R(n)$. Hasler asked which positive integers $m$ have every multiple carried to another multiple of $m$. The proposed list contains 32, yet $32=(35)_9$ reverses to $(53)_9=48$. It also misses nine.

## The full criterion

The positive integers with this property are exactly

$$m=9^t d,\qquad t\ge0,\qquad d\mid80.$$

Since $R(9n)=9R(n)$ we can first strip all factors of nine from the modulus. If $d\mid80$, then $9^2\equiv1\pmod d$. Reversing a word of length $\ell$ in the usual way multiplies its value modulo $d$ by $9^{\ell+1}$. This follows by pairing the powers of nine at reflected positions according to exponent parity. Restoring trailing zeros preserves divisibility.

## The first family removes a factor of three

Conversely, suppose $9\nmid m$ and multiples of $m$ are closed under reversal. Choose $B=9^L$ with $L\ge2$ such that $m\mid3(B-1)$. Such an $L$ exists by Euler’s theorem since removing at most one factor of three leaves a number coprime to nine.

The base-nine digits of $3(B-1)$ start with 2 and end with 6, with only eights between them. Reversal gives $7(B-1)$. Subtracting twice the original number shows that $m\mid B-1$.

## The second family forces eighty

Take $N=(B-1)(B+10)$. Its base-nine digits from the left are one, $L-1$ zeros, $L-1$ eights, seven and eight. Reading them backwards gives the exact identity

$$9R(N)+9(B-1)=80B^2.$$

The left side is divisible by $m$, while the right side is congruent to eighty modulo $m$. This forces $m\mid80$ and completes the necessity argument.

## When every residue is preserved

For any base $b\ge3$, preserving every residue is equivalent to $m\mid b-1$. The digit sum proves sufficiency, and reversing $(12)_b$ proves necessity. In particular base-five reversal preserves residues modulo four, giving the observation in [A264995](https://oeis.org/A264995#FORMULA).

## Verification

Extract the project and run lake update. Then run lake build. NineReverse.core verifies the trailing-zero rule, testOne and testTwo construct the two families, classify gives the full criterion and sameResidues gives the residue version.

## Source and scope

Antti Karttunen · 2015-12-07 · [OEIS A264979](https://oeis.org/A264979) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A264/A264979.seq). See Hasler’s 2021 comments on [A264979](https://oeis.org/A264979#COMMENTS) and [A265338](https://oeis.org/A265338#COMMENTS). Both entries pose the same question. This note has not been peer reviewed and makes no claim of priority.
