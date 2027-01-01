# Five gaps in the maximum multiplicity score

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Replace a partition by the multiplicities of its distinct parts. How many entries can we write in total? From weight 7 onward the maximum exceeds the weight by exactly five. At 14 a second optimal length appears.

## The five missing values

For a partition P into positive integers, let F(P) collect the multiplicities of its distinct parts. Start with P and stop at the first singleton. The score S(P) adds all row lengths, with zero for the empty partition. For example, at weight 9 we can write

$$(3,2,1,1,1,1)\to(4,1,1)\to(2,1)\to(1,1)\to(2).$$

This gives 14 entries. Write M(n) for the maximum score at weight n. We will prove

$$(M(0),\ldots,M(6))=(0,1,3,5,8,9,10),\qquad M(n)=n+5\quad(n\ge7).$$

Thus the maxima skip exactly 2, 4, 6, 7 and 11. The distinction between scores and maxima matters. Three ones score 4 but lose to (2,1), which scores 5.

## Skip a row before applying induction

Let ℓ be the initial length and k the number of distinct parts. Give each part one unit of weight and call the remaining weight d. Taking just one copy of each distinct part already forces

$$d=n-\ell\ \ge\ 0+1+\cdots+(k-1)=\binom{k}{2}.$$

At equality only ones can repeat, so F(P) has at most two distinct values. Also, if k equals ℓ, all multiplicities are ones.

For k at least two, the third row has weight k, the length of the second row. This is strictly less than n. Induct on weight and let u be the score starting at the third row. Then

$$S(P)-n=k+u-d,\qquad u=S(F^2(P))\le M(k).$$

With at most one distinct part we stop immediately or at the next row. For k at least five we have d at least 2k, so the excess is at most five. In fact it is smaller, since M(5) is only 9 and for larger k we have d strictly above 2k.

## When can the bound be sharp?

For k equal to two, u is at most three, so the excess is at most four. At weight three the two parts must be distinct, so u is one and the excess is at most two.

For k equal to three, u is at most five and d at least three. An excess of five requires d equal to three. At the smallest possible weight, six, all three parts are distinct and u is again one.

For k equal to four, u is at most eight and d at least six. If d equals six, the third row has at most two entries and scores at most five, since its longest possible chain of lengths is (2,2,1). Thus an excess of five requires d equal to seven and u equal to eight.

The third row must then contain at least three entries. The second row consists of four numbers with at least three distinct values. Their sum ℓ is at least 1+2+3+1, so the second optimal length cannot appear before weight 14.

## Writing down the optimizers

Use exponents for repetitions. Take all ones at weights zero through two. At weights three through six take one two and fill the rest with ones. For the larger weights use the following families.

$$(3,2,1^{n-5})\quad(n\ge7),\qquad (4,3,2,2,1^{n-11})\quad(n\ge14).$$

The first family has lengths (n−3,3,2,2,1). The next row of the second family is (n−11,2,1,1), so its lengths are (n−7,4,3,2,2,1). Both score n+5. This realizes every possible optimal length.

## Verification

Extract the project and run lake update. Then run lake build. Theorems cost_bound and tight control excess weight and equality. Theorems maximum and exact_score give the maximum. A325413 proves the five omissions and optimal_lengths characterizes all optimal lengths.

## Source and scope

Gus Wiseman · 2019-04-24 · [OEIS A325413](https://oeis.org/A325413) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A325/A325413.seq). The question is the conjectured set of omissions in the entry's comments. The exact formula and the classification of optimal lengths count as one problem. We make no uniqueness claim for partitions of a given length. This note has not been peer reviewed and makes no claim of priority.
