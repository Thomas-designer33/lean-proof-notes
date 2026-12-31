# Cut at the first letter-disjoint boundary

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

ABABCDCD splits in the middle, while ABCDABCD has no such cut. The first admissible cut determines the generating functions for three sequences of entangled words at once.

## The shortest complete prefix

Take $n$ different letters, each occurring exactly $s\ge1$ times. A word is entangled if it cannot be split into two nonempty words with disjoint alphabets. Write $w_n$ for the total count and $e_n$ for the entangled count. Include the empty word by setting $w_0=e_0=1$.

Take the shortest nonempty prefix whose letters never appear later in the word. At worst, take the entire word. This prefix is entangled, since a split within it would give an earlier boundary. Conversely, concatenating an entangled nonempty prefix with a letter-disjoint suffix puts the first admissible cut precisely at their junction.

## From a cut to a convolution

For a suffix using $k$ letters, choose those letters and then build the suffix and prefix independently. An empty suffix is allowed. Hence

$$w_n=\frac{(sn)!}{(s!)^n}=\sum_{k=0}^{n-1}\binom nk w_k e_{n-k}\qquad(n\ge1).$$

The $k=0$ term is $e_n$. Isolating it gives the proposed recurrence in each entry. For $s=2$, divide by $n!$ and use $w_n/n!=(2n-1)!!$ to obtain $e_n=n!\,\mathrm{A000698}(n)$.

## The constant from the empty word

Set $A(x)=\sum_{n\ge0}w_nx^n/n!$ and $F(x)=\sum_{n\ge0}e_nx^n/n!$. The prefix must be nonempty and the suffix is unrestricted, giving

$$A(x)-1=A(x)(F(x)-1),\qquad F(x)=2-\frac1{A(x)}.$$

The three sequences take $s=2,3,4$ and list positive indices. If only nonempty words are counted, the generating function is $1-1/A(x)$.

## Verification

Extract the project and run lake update. Then run lake build. EntangledWords.multinomial derives the count from letter multiplicities. cut, cut_unique and decompose prove the bijection. count_core, labelled and Bala give the counts and series. A000698 handles double occurrences.

## Source and scope

N. J. A. Sloane · Peter Bala · 2012-09-05 · [OEIS A211309](https://oeis.org/A211309) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A211/A211309.seq). The companion entries are [A211310](https://oeis.org/A211310) and [A211311](https://oeis.org/A211311). See pages 13–15 of [Jenča and Sarkoci’s first preprint](https://arxiv.org/pdf/1112.5782v1#page=13) for the definition and an inclusion-exclusion formula. [A000698](https://oeis.org/A000698) uses its defining recurrence. This note has not been peer reviewed and makes no claim of priority.
