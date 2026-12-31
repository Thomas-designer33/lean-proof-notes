# Triangular shifts and the converse to a bound

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Let $T_k=k(k+1)/2$. Given $n$, seek the least positive triangular number $t$ for which $n^2+8t$ is a square. Odd inputs turn into addition of triangular numbers. Even inputs reveal why twin primes occur.

## Odd inputs preserve every solution

The identity $8T_r+1=(2r+1)^2$ pairs odd squares with triangular numbers. Consequently

$$(2r+1)^2+8T_k=(2m+1)^2\iff T_r+T_k=T_m.$$

For $r\ge2$, one solution is $k=T_r-1$. Let $b(r)$ be the least positive index, as in [A082183](https://oeis.org/A082183). Since $T_k$ increases strictly, taking minima gives Marcus's formula

$$a(2n+3)=T_{b(n+1)},\qquad n\ge1.$$

The index range matters. For $k>0$, $T_1+T_k$ falls strictly between consecutive triangular numbers, so $a(3)=-1$.

## Factor gaps for even inputs

Now let $n=2q\ge4$. With $k=q^2-1$ we get $n^2+8T_k=(2q^2)^2$, giving Robert Israel's bound

$$a(n)\le T_{q^2-1}=\frac{n^4-4n^2}{32}.$$

If $s^2=n^2+8T_k$, factor $s^2-(2k+1)^2$. The factors $u=s-(2k+1)$ and $v=s+(2k+1)$ satisfy

$$uv=(n-1)(n+1),\qquad v-u=4k+2,\qquad 1\le u<n-1.$$

Conversely take any positive divisor $u<n-1$. Its partner $v$ and $u$ are odd, and their product is 3 modulo 4. Their difference is therefore 2 modulo 4 and exceeds 2, giving a positive index $k$. The factor 1 produces the bound, and every larger admissible factor improves it.

## When the bound is sharp

If $n-1,n+1$ are both prime there is no divisor strictly between 1 and $n-1$. Conversely, a composite neighbor has a prime divisor at most $(n+1)/2<n-1$. The sufficient condition for equality is therefore necessary too.

$$a(n)=\frac{n^4-4n^2}{32}\iff n-1,\ n+1\ \text{are prime}\qquad(2\mid n,\ n\ge4).$$

## Verification

Extract the project and run lake update. Then run lake build. TriangleShift.marcus and noThree cover the odd identity and its boundary. The declarations tight, twins and size check the factor criterion, the equivalence and the bound.

## Source and scope

Michel Marcus · 2025-09-22 · [OEIS A386849](https://oeis.org/A386849) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A386/A386849.seq). A386849 records Israel's bound and sufficient condition. Existence for the odd identity uses Allan C. Wechsler's construction in [A082183](https://oeis.org/A082183). We also establish the converse for even inputs. This note has not been peer reviewed and makes no claim of priority.
