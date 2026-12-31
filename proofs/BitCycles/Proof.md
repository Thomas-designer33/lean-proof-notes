# Infinitely many missing three-cycles in a binary sorting map

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Divide a multiple of three by three. Otherwise sort its binary digits in increasing and decreasing order and add the resulting numbers. A [comment on A271498](https://oeis.org/A271498#COMMENTS) suggests that every positive orbit enters a cycle $(M,2M,3M)$ with $M=2^r-1$ for odd $r$. We construct infinitely many cycles disjoint from all of these.

## Multiplication produces complementary blocks

Write $M_w=2^w-1$. For $1\le q\le 2^w$, split this product just above its lowest $w$ bits

$$qM_w=(q-1)2^w+(2^w-q).$$

The two blocks add to $2^w-1$, so they are complementary when padded to the same width. There are exactly $w$ ones. If $2^s<q\le2^{s+1}$, the upper block has actual length $s+1$, giving exactly $s+1$ zeros in the product.

## Arrange a division by three on the third step

For $w$ ones and $z$ zeros, the two sorted values sum to $M_w(2^z+1)$. Choose odd $w\ge5$, so $M_w\equiv1\pmod3$. Multiplier 11 gives four zeros and sends the multiplier to 17. Multiplier 17 gives five zeros and sends it to 33. Neither of the first two numbers is divisible by three, while dividing the third by three returns to the start.

$$11M_w\longrightarrow17M_w\longrightarrow33M_w\longrightarrow11M_w.$$

This family starts with $341\to527\to1023\to341$. All three entries are odd, excluding $2M_r$. Equality of either of the first two with $M_r$ would force $r=w$ by counting ones, which is impossible. The third is divisible by three, unlike $M_r$ for odd $r$. Hitting $3M_r$ would hit $M_r$ one step later. Finally the minimum $11M_w$ increases strictly with $w$, distinguishing the cycles.

## Verification

Extract the project and run lake update. Then run lake build. BitCycles.weight and shape analyse the binary digits, family proves the cycle, and firstExample specializes it directly. Theorems minimum, avoids and distinct handle all iterates and distinguish the cycles.

## Source and scope

N. J. A. Sloane · 2016-04-16 · [OEIS A271498](https://oeis.org/A271498) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A271/A271498.seq). This refutes the [comment on A271498](https://oeis.org/A271498#COMMENTS) using the map in [A271497](https://oeis.org/A271497). Lean writes the sorted sum in its equivalent binary block form. The entry also lists a table by Chai Wah Wu. No claim is made to the first observation of a numerical example. This note has not been peer reviewed and makes no claim of priority.
