# A direct injection between two divisor sums

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Barry Smith asked for a direct comparison of two divisor sums. A shift turns a factor into a new index, yielding both an injection and a lower bound for the gap that grows with $n$.

## Which divisors count?

Fix an integer $n\ge3$ and count positive divisors throughout. Put $M_k=k(n-k)-1$ and $N_s=s(n+s)+1$. Define

$$L=\sum_{k=1}^{n-1}\#\{g\mid M_k: g<k\},\qquad R=\sum_{s=1}^{n-1}\left(\#\{d\mid N_s:d\equiv 1\pmod s\}-2\right).$$

The post starts at $n\ge1$ and mentions nontrivial factorizations before subtracting two. Here we take $n\ge3$ and follow A257010. We count all positive divisors in the residue class, then remove $1$ and $N_s$ once each. Factor pairs are ordered, so one divisor specifies its partner. We prove

$$L-R\ge 1+\max(0,n-4).$$

## A factor becomes a shift

Take $(s,d)$ counted on the right and write $de=N_s$. As $d\equiv1\pmod s$, its partner $e$ is also $1$ modulo $s$. Both exceed $1$, so both are at least $s+1$. From $e>s$ we get $d<n+s$. Set

$$k=n+s-d,\qquad \ell=n-k=d-s,\qquad g=k+s-e.$$

Then $1\le k<n$ and $g<k$. The key identity is

$$dg=d(k+s)-s(n+s)-1=k\ell-1=M_k.$$

Since $k\ell\ge n-1>1$, we have $g>0$. This gives a pair $(k,g)$ on the left. One division recovers $d=M_k/g$, then $s=d-\ell$. This proves injectivity.

## Which pairs are missed?

First, $(n-1,n-2)$ counts on the left but would give $d=1$. Second, every $(k,1)$ with $3\le k\le n-2$ counts on the left and cannot be in the image. Indeed it would force

$$d=k\ell-1,\qquad s=(k-1)\ell-1>\ell-1>0.$$

Yet $s\mid d-1$ and $\ell=d-s$ would imply $s\mid\ell-1$, a contradiction. These two disjoint families of missed pairs give the claimed bound.

## Verification

Extract the project and run lake update. Then run lake build. DivisorInjection.image_rule verifies the map and recovery, omitted bounds the missing pairs, and gap and Smith prove the strengthened bound and the requested strict inequality.

## Source and scope

Barry R. Smith · 2016-01-18 / 2016-01-24 · [OEIS A257010](https://oeis.org/A257010) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A257/A257010.seq). [Smith’s question](https://math.stackexchange.com/questions/1617539/inequality-between-two-sums-of-numbers-of-divisors) already explains strictness via quadratic forms and asks for a direct proof. We answer that request and strengthen the bound. The left sum appears in [OEIS A257007](https://oeis.org/A257007). Negating $k(n-k)-1$ as in the post leaves the positive divisors unchanged. This note has not been peer reviewed and makes no claim of priority.
