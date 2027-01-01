# The limiting row of the partition condensation table

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Each sufficiently late row begins with a concatenation of earlier rows. This gives a sharp threshold for whole blocks to stabilize and shows that every positive integer occurs infinitely often in the limit.

## Count the final check

List the partitions of n with parts in nonincreasing order. The larger part at the first difference comes first. Each round simultaneously replaces all m copies of each x by one mx. Row Rₙ lists the round counts in this order. The program in A326371 counts the final check for equality, so a strict partition scores 1.

$$(4,2,1,1)\to(4,2,2)\to(4,4)\to(8)\to(8).$$

This example scores 4. Every round with a repeated part strictly reduces the length. Equal multisets give equal multisets after a round, so intermediate order cannot affect the score.

## Remove the first part

Give the empty partition the auxiliary row R₀=(1). For n ≥ 2r+1 the rows of weights 0 through r concatenate to a prefix of Rₙ.

$$R_n=(R_0\,|\,R_1\,|\,\cdots\,|\,R_r\,|\,\ldots),\qquad n\ge 2r+1.$$

Prepend n−s to each tail of weight s ≤ r. The heads decrease with s, and tails of equal weight retain their order. All remaining partitions have heavier tails and smaller heads. The head exceeds the entire tail sum, which is preserved by condensation. It stays isolated forever, leaving the score entirely to the tail.

The limit is the infinite concatenation starting at R₀. With columns numbered from zero, column i stabilizes by n=2i+1 since each of the first i+1 blocks contains an entry.

## Why the block cannot start one row earlier

Let r ≥ 1. Row 2r still admits all the padded tails through weight r in order. But the first tail of weight r is (r). Padding gives (r,r), scoring 2, while (r) scores 1 in the limit. The prefix through the end of Rᵣ stabilizes exactly at row 2r+1.

## A pair that doubles at each step

Start with (a) for a positive integer a and repeatedly prepend the current total. Call the result after k additions Tₖ(a). The last two entries merge first. Each merger produces the next pair until one part remains.

$$T_0(a)=(a),\quad T_{k+1}(a)=(2^k a,T_k(a)),\quad C(T_{k+1}(a))=T_k(2a).$$

Thus Tₖ(a) has weight 2ᵏa and score k+1. Varying a puts this same score in arbitrarily distant blocks.

This also gives the minimum weight for score k+1 when k ≥ 1. If all repeated values are at least b, any output below 2b can only come from a singleton of that same value. It cannot repeat. Starting at 1, the lower bound for repeated values thus doubles each round. A pair must still be present just before the kth genuine merger. Taking a=1 attains the bound.

$$n\ge 2\cdot 2^{k-1}=2^k.$$

## Verification

Extract the project and run lake update. Then run lake build. Theorems block_stability and last_exception prove the sharp block threshold. Theorem condensation_limit gives the pointwise limit and its range. Theorems frequent and least_weight establish recurrence and minimum weight.

## Source and scope

Clark Kimberling · 2019-07-06 · [OEIS A326371](https://oeis.org/A326371) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A326/A326371.seq). This addresses the limiting-row question in the comment. The order follows the [IntegerPartitions documentation](https://reference.wolfram.com/language/ref/IntegerPartitions.html). [A326370](https://oeis.org/A326370) takes row maxima and omits the final stability check. This note has not been peer reviewed and makes no claim of priority.
