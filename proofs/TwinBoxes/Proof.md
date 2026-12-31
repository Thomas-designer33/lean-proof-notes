# The extra term for two boxes

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Put $n$ identical balls in indistinguishable nonempty bags, then distribute the bags into two unlabelled boxes. Boxes may be empty. Jon Wild suggested that the generating function in [A281357](https://oeis.org/A281357) counts these arrangements.

## Equal weights need not mean equal contents

A bag is specified by its size, so the contents of a box form an integer partition. Write $p(i)$ for the number of partitions of $i$, with $p(0)=1$. When the two totals differ, list the lighter box first. This represents each arrangement once.

For two boxes of $i$ balls each, we need an unordered pair of partitions chosen from $p(i)$ possibilities, allowing repetition. Doubling the count gives

$$2\binom{p(i)+1}{2}=p(i)^2+p(i).$$

The extra $p(i)$ comes precisely from pairs with identical multisets of bag sizes. Those arrangements are fixed under exchange.

## After swapping the boxes

Let $a(n)$ count the arrangements. Combining the two cases gives

$$2a(n)=\sum_{i+j=n}p(i)p(j)+\begin{cases}p(n/2)&2\mid n,\\0&2\nmid n.\end{cases}$$

Each bag size occurs with arbitrary multiplicity, so one box has series $P(x)=\prod_{r\ge1}(1-x^r)^{-1}$. Duplicating the same contents doubles the weight, replacing $x$ by $x^2$.

$$\sum_{n\ge0}a(n)x^n=\frac{P(x)^2+P(x^2)}{2}.$$

At $n=0$ the empty arrangement contributes one. Working with the doubled identity over integer power series also certifies coefficientwise divisibility by two.

## Verification

Extract the project and run lake update. Then run lake build. TwinBoxes.Config models the arrangements by partitions and unordered pairs. Theorems swap, fixed_total and unordered count them. Theorems coeff_P, euler and series verify the generating function.

## Source and scope

N. J. A. Sloane · 2017-01-22 · [OEIS A281357](https://oeis.org/A281357) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A281/A281357.seq). The [entry](https://oeis.org/A281357#COMMENTS) records a March 2025 SeqFan discussion. Jon Wild posted the box interpretation on March 11. Alois P. Heinz gave the average of [A000712](https://oeis.org/A000712) and [A035363](https://oeis.org/A035363) that day. This verifies the box interpretation and makes no priority claim for the formula. This note has not been peer reviewed and makes no claim of priority.
