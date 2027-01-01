# Reserving a place for every missing number

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Can the positive integers be permuted so that each position divides a prefix sum determined by the value at that position? Using the sum itself as a position solves two questions at once and leads to a proof that a lexicographically least permutation exists.

## Two questions and one shift

Fix a nonnegative integer d. Among permutations of the positive integers satisfying the condition below there is a unique lexicographically least one.

$$S(t)=\sum_{j=1}^t a(j),\qquad i\mid S(a(i)+d)\quad(i\ge1).$$

Jaroslav Krizek asks about d=0 and d=1 in the comments of A319736 and [A319737](https://oeis.org/A319737). We study the bijections requested in those comments. The increasing sequences listed in the entries concern a separate question.

## A construction that always continues

First construct a valid permutation. Put a(1)=d+1. For each positive v, check for it once, just after writing term u=v+d. If it is still missing, reserve position S(u) for it. When v reaches that position, the required divisibility simply says that a number divides itself.

At position t honour any earlier reservation. Otherwise, for t≥2, put s=S(t−1) and choose

$$a(t)=2(s+1)t!-s,\qquad S(t)=2(s+1)t!.$$

Two features matter. The new value exceeds the sum of all preceding terms, and the new prefix sum is divisible by every number from one through t. All terms are positive, so S increases strictly. Reservations from different checks cannot collide.

For d=0 the first terms are 1 and 7. The missing two gets position eight. The third term is 100, so three gets position 108. This example is a witness for existence.

## Why every value appears exactly once

Whenever a(t)+d<t, position t must be reserved. At a free position the new value exceeds S(t−1)≥t−1, so it cannot be past its own check.

A second occurrence of v would have to use a reservation. Since v was absent at its check u=v+d, both occurrences would be later than u. The preceding observation forces both to occupy the very same position S(u), a contradiction.

Distinctness also gives S(t)>t for t≥2. A check at time one is possible only for d=0 and v=1, already present. Every other missing value gets a strictly later position and is eventually written.

## Could a reservation block a divisibility condition?

Consider i≥2 and put t=a(i)+d. If t<i we already know S(t)=i. If t≥i, position i is free because a reserved value always appears after its check. Consequently

$$S(i-1)<a(i)\le t<S(i).$$

The last strict inequality follows from S(i−1)≥d+1. The number t lies strictly between consecutive prefix sums, so it cannot be a reserved position. Hence S(t) is a multiple of t! and therefore of i. Position one needs no condition.

## Why the least sequence remains a bijection

At each position choose the smallest positive value for which the prefix still extends to a valid permutation. Every finite prefix has a full witness, so repetitions are impossible. For each i a prefix covering i and a(i)+d transfers the divisibility relation from its witness.

Surjectivity needs one more step. Fix v. As soon as the first v+d terms are chosen, the positive number B=S(v+d) is fixed. In every extending witness the position of v divides B and is at most B. A prefix covering both v+d and B must therefore contain v.

Thus the successive choices give a valid permutation. Compared with any other solution it is smaller at the first difference, proving uniqueness. The argument uses extendibility and supplies no algorithm for deciding it for an arbitrary prefix.

## Verification

Extract the project and run lake update. Then run lake build. Theorems construction, Built.inj, Built.onto and Built.divides verify the construction. Theorems closed, least_of_exists and all_shifts establish existence and uniqueness of the least solution. In Lean a(0)=0 is a sentinel. The problem indices start at one.

## Source and scope

Jaroslav Krizek · 2018-09-26 · [OEIS A319736](https://oeis.org/A319736) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A319/A319736.seq). Theorems A319736 and A319737 specialize all_shifts to the first two offsets. We use the usual lexicographic order determined by the first difference. This note has not been peer reviewed and makes no claim of priority.
