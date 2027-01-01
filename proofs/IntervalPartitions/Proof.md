# When consecutive sums cover every integer

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

In (5,3,2,1,1,1,1), consecutive parts can sum to any integer from 1 to 14. Remove one 1 and 9 becomes impossible. We formalize a known criterion and enumeration by a Lean bijection, then characterize uniqueness of the word for each sum.

## The largest part and the final ones

Write a partition of a positive integer n in weakly decreasing order. Reversal preserves consecutive sums. Let M be the largest part and u the number of ones. Andrew Yezhou Wang's criterion in A002865 is

$$\{1,\ldots,n\}\subseteq\{\text{consecutive sums}\}\quad\Longleftrightarrow\quad M\le u+1.$$

For 0 ≤ j < M, the target n−j exceeds the sum left after removing the first part. Its interval must therefore start at the first part, leaving a suffix of sum j. Suffix sums cannot skip a value from 0 through M−1. Since the parts are positive, the last M−1 parts must all be ones.

Conversely, start with M−1 ones and restore the remaining parts one at a time on the left. If the previous total was s and the new part is x, only the targets s+1 through s+x remain. Take the whole word and trim between zero and x−1 trailing ones.

## Why the total increases by one

Remove the first part M and the last M−1 ones. Each remaining row has at most M cells. Take its column heights, pad with zeros to M entries, and add two to every entry. This gives exactly M parts, each at least two.

$$n-M-(M-1)+2M=n+1.$$

For instance, the opening example leaves (3,2), with column heights (2,2,1,0,0), giving (4,4,3,2,2). For the inverse, subtract two from each entry, reconstruct the diagram from its column heights, and restore M and M−1 ones. The new partition's length tells us M.

Thus for n ≥ 1 the count by weight n is A002865(n+1). At n=0 the empty partition contributes one separately.

## When each sum comes from just one word

Identical words in different positions count only once. For M>1, another 1 before the last M−1 ones would give M consecutive ones with the same sum as the singleton M. A part from 2 through M−1 is also impossible, since the trailing ones can match it. The only possible shape is the following, with r ≥ 1. This includes M=1.

$$(\underbrace{M,\ldots,M}_{r},\underbrace{1,\ldots,1}_{M-1}),\qquad n+1=(r+1)M.$$

Every interval of this form consists of i copies of M and j ones with 0 ≤ j < M. Quotient and remainder on division of its sum by M recover i and j. Thus the shape is sufficient, and the possible values of M are precisely the positive proper divisors of n+1.

## Verification

Extract the project and run lake update. Then run lake build. Theorem criterion establishes coverage. Theorems A325763 and by_largest count and refine the partitions. Theorems row_shape and A325765 handle uniqueness. The included StaircaseBalance module provides the column operations.

## Source and scope

Gus Wiseman · 2019-05-19 · [OEIS A325763](https://oeis.org/A325763) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A325/A325763.seq). [A002865](https://oeis.org/A002865) records Gus Wiseman's conjecture and Andrew Yezhou Wang's criterion and bijective observation of 14 December 2019. [A325765](https://oeis.org/A325765) records the divisor formula. This is a formalization of known results and is excluded from the new solution count. We count partitions by weight and make no assertion about ordering their Heinz numbers. This note has not been peer reviewed and makes no claim of priority.
