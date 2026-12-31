# The least balanced numeral without a permutation search

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Weight the decimal digits by their signed distances from the center. A numeral is balanced if this sum vanishes. Using each digit one through nine once, the minimum is $137986542$. Requiring zero once as well makes balance impossible.

## A sum of squares certificate

Write the nine digits as $d_1,\ldots,d_9$ from the left. Their sum is 45, their squared sum is 285, and balance gives $\sum i d_i=225$. Compare them with the descending list from eleven to three. Expanding the squares yields

$$\sum_{i=1}^{9}\big(d_i-(12-i)\big)^2=156.$$

This reference list makes the leading digits consume almost the whole sum. Direct substitution verifies the candidate $137986542$. A smaller number would start with one, already costing 100. A second digit below three would cost at least another 64, so it must be three.

## Only three units remain

The second digit costs 49, leaving seven. A third digit below seven would cost at least nine, so it must be seven. The six remaining squares now sum to three, and each digit must be within one of its reference.

The remaining references are $8,7,6,5,4,3$. Nine fits only in the first slot, eight then fits only in the second, and two only in the last. These placements cost all three units, forcing the middle digits $6,5,4$ and recovering the original candidate.

## Adding zero makes it impossible

With ten digits the center lies between two positions. Doubling all weights makes each odd. The weighted sum then has the same parity as the digit sum, which is 45 and hence odd.

## Verification

Extract the project and run lake update. Then run lake build. BalanceMoment.energy gives the square identity, least states minimality via IsLeast, and ten excludes the ten-digit case.

## Source and scope

Eric Angelini & M. F. Hasler · 2015-03-14 · [OEIS A256075](https://oeis.org/A256075) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A256/A256075.seq). See both observations in [A256075](https://oeis.org/A256075#COMMENTS). The distinctness of the digits also ensures that the nine-digit numeral cannot be a palindrome. This note has not been peer reviewed and makes no claim of priority.
