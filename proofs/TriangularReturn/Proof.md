# The first collision of triangular residues

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Read triangular numbers at positive indices until two agree modulo $n$. If their difference exceeds $n$, it equals $2n$. Moreover, except for $n=1$, the modulus itself must be an even triangular number.

## Replace indices by a pair of factors

Write $T_k=k(k+1)/2$. For $k>j\ge1$ the two factors below have opposite parity. Call the odd one $o$ and the even one $e$. They differ by at least three and add to $2k+1$.

$$2(T_k-T_j)=(k-j)(k+j+1)=oe.$$

Conversely every such positive pair recovers valid indices. The first collision minimizes $o+e$ subject to $2n\mid oe$. No tie-breaking rule on $j$ is needed.

## Consecutive factors are the only obstruction

Suppose $oe>2n$. Split $2n=pq$ with $p\mid o$ and $q\mid e$. Then $p$ is odd and $q$ even. A gap of at least three would give a smaller sum. So they must be consecutive, making $n$ triangular.

For $q\ge4$ the pair $(p,2q)$ is admissible. Increasing the odd factor costs at least $3p+q>p+2q$. The minimizing pair must therefore be $(p,2q)$, giving the difference $2n$.

If $q/2$ were odd, the pair $(q/2,2p)$ would be admissible with product $2n$ and smaller sum. Hence $4\mid q$ and $n$ is even.

At the boundary $q=2$ we have $n=1$ or $3$. The witnesses $(1,4)$ and $(1,6)$ give sum bounds five and seven. Since $4oe=(o+e)^2-(o-e)^2$, the first forces product four and the second excludes any multiple of six greater than six.

## Verification

Extract the project and run lake update. Then run lake build. TriangularReturn.descent is the factor argument and karttunen gives the quotient and necessary condition in triangular numbers.

## Source and scope

Antti Karttunen · 2018-09-28 · [OEIS A318894](https://oeis.org/A318894) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A318/A318894.seq). The definitions follow [A205006](https://oeis.org/A205006) and [A205007](https://oeis.org/A205007) with indices starting at one. The condition is necessary. No converse for all even triangular numbers is claimed. This note has not been peer reviewed and makes no claim of priority.
