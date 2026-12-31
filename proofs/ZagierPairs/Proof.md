# Why exactly half the divisor pairs give reduced forms

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

How many Zagier-reduced forms have discriminant $n^2+4$? Swapping the factors and reflecting the index together explains the factor $1/2$ in Ridouane Oudra’s formula.

## Paired factorizations

For $n\ge1$, let $Z(n)$ count integer triples with $A,C>0$, $B>A+C$ and $B^2-4AC=n^2+4$. Write $\tau$ for the number of positive divisors. We will show

$$2Z(n)=\sum_{k=0}^n\tau\bigl(k(n-k)+1\bigr).$$

Write $\ell=n-k$. The right side counts solutions of $k+\ell=n$ and $hg=k\ell+1$ with $k,\ell\ge0$ and $h,g>0$. Exactly one of $h>\ell$ and $g>k$ holds. If neither held, the product would be at most $k\ell$. If both held, it would be at least $k\ell+n+1$.

Pair $(k,\ell,h,g)$ with $(\ell,k,g,h)$. In each pair keep the side with $h>\ell$.

## The correspondence in both directions

Since $h>\ell$ and $k\ge g$, the following assignment gives $C>0$ and $B>A+C$.

$$A=h,\qquad C=h+k-\ell-g,\qquad B=h+g+C.$$

Now $B-2A=k-\ell$, so

$$B^2-4AC=(B-2A)^2+4Ag=(k-\ell)^2+4(k\ell+1)=n^2+4.$$

Conversely, given a reduced form set

$$h=A,\quad g=B-A-C,\quad k=\frac{B+n-2A}{2},\quad \ell=n-k.$$

The discriminant gives $B\equiv n\pmod2$ and $(B-2A)^2=n^2+4-4Ag\le n^2$. Hence $k,\ell$ are nonnegative integers. Reading the identity backwards gives $hg=k\ell+1$. Positivity of $C=h+k-\ell-g$ rules out the side $g>k$. This recovers exactly the retained solutions and the two constructions are inverse.

## Verification

Extract the project and run lake update. Run lake build. Zagier.half verifies the pairing, Zagier.forwards and Zagier.backwards verify the inverse maps, and Zagier.A257008 proves finiteness and the exact count.

## Source and scope

Barry R. Smith · Ridouane Oudra · 2026-12-03 · [OEIS A257008](https://oeis.org/A257008) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A257/A257008.seq). We use the reduction conditions on [page 3 of Smith 2014](https://cs.uwaterloo.ca/journals/JIS/VOL17/Smith/smith5.pdf). We count coefficient triples, including imprimitive forms, without identifying equivalent forms. This note has not been peer reviewed and makes no claim of priority.
