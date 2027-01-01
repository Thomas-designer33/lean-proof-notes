# Why do noncrossing partitions have two short periods?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Place $n$ labeled points around a circle. Partition them into noncrossing blocks with pairwise distinct sizes. Let $A(n)$ count these partitions, including one empty partition. Peter Kildeager observed periods four modulo two and eighteen modulo three in A361529. Both follow from a theorem for every prime.

## A period for every prime

For any prime $p$, any positive common multiple $L$ of $1,\ldots,p$, and every $n\ge0$,

$$A(n+pL)\equiv A(n)\pmod p.$$

Taking $L=p!$ for $p=2,3$ gives the two stated periods. The theorem supplies a period and makes no assertion of minimality.

We first fix the block sizes and show that the count contains a product of consecutive integers. Modulo $p$ this removes every term with more than $p$ blocks. At most $p$ finite differences handle the remaining terms.

## Cutting at the first block

Label every vertex by its block size. Since the sizes are distinct, equal labels identify exactly one block. Each label $b$ that occurs must occur $b$ times. Noncrossing means that no subsequence has the form $a,b,a,b$ with $a\ne b$. The positions need not be consecutive.

Fix the set $S$ of sizes. Write $k=|S|$ and $N=\sum_{b\in S}b$. Let $F_r(S)$ count arrangements in $r+1$ ordered segments, each noncrossing, with no block spanning segments. Empty segments are allowed. Use $r$ zeros as separators. The diagram encodes the word $3,2,2,3,1,3$.

If the first segment is nonempty, call its first label $b$. Delete the first point and replace the other $b-1$ copies of $b$ by zeros. Any other block spanning a new separator would have crossed the first block. To reverse the operation, recolor the first $b-1$ zeros as $b$ and prepend a $b$. The example gives $2,2,0,1,0$ with an empty last segment.

If the first segment is empty, simply remove the leading zero. Thus for nonempty $S$,

$$F_r(S)=[r>0]F_{r-1}(S)+\sum_{b\in S}F_{r+b-1}(S\setminus\{b\}).$$

The first term is omitted at $r=0$. An empty set of sizes leaves only a string of separators, so $F_r(\varnothing)=1$.

## A product independent of the first block

Write $(x)_{\underline j}=x(x-1)\cdots(x-j+1)$, with empty product one. For $k\ge1$ we claim

$$F_r(S)=(r+1)(r+N)_{\underline{k-1}}.$$

With a single block, simply choose its segment. For $k\ge2$, induction on the number of blocks gives the contribution of each branch as

$$(r+b)\big((r+b-1)+(N-b)\big)_{\underline{k-2}}=(r+b)(r+N-1)_{\underline{k-2}}.$$

The $b$ in the falling factorial cancels. Summing gives $(kr+N)(r+N-1)_{\underline{k-2}}$, exactly the difference of the claimed expressions at $r$ and $r-1$. This also gives the initial value at $r=0$.

At $r=0$ we recover Kreweras's formula for distinct block sizes. Let $D_k(n)$ count partitions of $n$ into $k$ distinct positive integers. For $n>0$,

$$A(n)=\sum_{k=1}^n D_k(n)(n)_{\underline{k-1}}.$$

For $k>p$ the product contains at least $p$ consecutive integers, so the whole term vanishes modulo $p$.

## One difference removes a block

Subtract one from every part of a partition of $n+k$ into $k$ distinct positive parts. Drop zero if it appears. The operation is reversible and gives

$$D_k(n+k)-D_k(n)=D_{k-1}(n)\qquad(k\ge1).$$

On sequences indexed by positive integers define $E_h f(n)=f(n+h)$ and $\Delta_h=E_h-I$. For $k\le p$ we prove by induction that

$$\Delta_L^k D_k=0.$$

The base case is $D_0(n)=0$. Differences of distinct step sizes commute, so

$$\Delta_k(\Delta_L^{k-1} D_k)=\Delta_L^{k-1}D_{k-1}=0.$$

The sequence in parentheses has period $k$, which divides $L$. Its next difference of step $L$ is therefore zero.

## Combining shifts modulo a prime

Now work modulo $p$. The intermediate binomial coefficients are multiples of $p$, so

$$\Delta_L^p=(E_L-I)^p=E_L^p-I=\Delta_{pL}.$$

Thus $D_k(n+pL)\equiv D_k(n)$ for $1\le k\le p$. Each falling factorial is also unchanged modulo $p$ by the shift. With unattainable part counts contributing zero, both sums can stop at $p$. This proves $A(n+pL)\equiv A(n)$.

It remains to handle the empty set. At positive multiples $n$ of $p$, every term with two or more blocks contains a factor $n$. Only the single block contributes one. Hence $A(pL)\equiv1=A(0)$, without a table of initial values.

## Verification

Extract the project and run lake update. Then run lake build. In DistinctArcs, Planar, Profile and NC define the partitions. The lemmas peel_planar and paint_mark justify the cut and its inverse. Theorems forest_formula, expansion and D_step give the enumeration and recurrence. The theorem period covers all primes, and kildeager specializes it to the two congruences.

## Source and scope

Peter Kildeager · 2023-03-14 · [OEIS A361529](https://oeis.org/A361529) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A361/A361529.seq). For the classical fixed-size formula see Kreweras, [Sur les partitions non croisées d’un cycle](https://doi.org/10.1016/0012-365X%2872%2990041-6), and [equation (6.1)](https://www-users.cse.umn.edu/~reiner/Papers/SievingNC.pdf#page=18). Here Lean derives the distinct-size case from the noncrossing condition before proving the periods. This note has not been peer reviewed and makes no claim of priority.
