# One vertex suffices

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Count sets of divisors with sum at most $n$, then sets connected by common factors. Both counts require least common multiple $n$. Karttunen suggested that the second count is at least the first. Removing or adjoining $n$ gives a quantitative improvement.

## First remove the largest divisor

Fix $n>1$. Let $P$ consist of its positive divisors strictly between 1 and $n$, with $r=|P|$. Write $S(n)$ for the sum-restricted count in [A318670](https://oeis.org/A318670) and $C(n)$ for the connected count in [A286518](https://oeis.org/A286518). The least common multiple condition forces every element to divide $n$. Both problems exclude 1.

Delete $n$ from every set counted by $S(n)$. If it was present, the sum bound forces the original set to be $\{n\}$. Thus the empty image comes only from $\{n\}$ and every other image is the original set. This injects the family into the power set of $P$.

There are at least $r$ unused places. A singleton $\{d\}$ with $d\in P$ has least common multiple $d$, so it cannot occur as an image.

$$S(n)+r\le 2^r.$$

## Now add one common neighbor

Adjoin $n$ to any subset of $P$. The least common multiple is now $n$. Every other vertex $d$ satisfies $\gcd(d,n)=d>1$ and is therefore adjacent to $n$. Any two vertices are joined by at most two edges. Deleting $n$ recovers the subset.

$$S(n)+r\le2^r\le C(n).$$

For composite $n$, $r>0$ makes the original inequality strict. For prime $n$ both families consist only of $\{n\}$. Thus equality characterizes primes.

## Verification

Extract the project and run lake update. Then run lake build. DivisorStars.valid_iff justifies the divisor restriction. Theorems saved and stars give the two bounds, and Karttunen and equality give the comparison and equality criterion.

## Source and scope

Gus Wiseman · 2017-07-24 · [OEIS A286518](https://oeis.org/A286518) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A286/A286518.seq). Antti Karttunen recorded the comparison in the [formulas for A286518](https://oeis.org/A286518#FORMULA) on February 17, 2024. The domain is $n>1$. Connectivity is defined by finite paths, allowing a path of length zero. This note has not been peer reviewed and makes no claim of priority.
