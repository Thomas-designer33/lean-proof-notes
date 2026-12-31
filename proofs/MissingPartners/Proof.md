# When squares and triangles cannot pair

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

For every $n=441t+13$, no positive integer $k$ makes one of $n+k$ and $nk$ a square and the other triangular. This progression proves that A401860 has infinitely many entries equal to $-1$.

## One test for both arrangements

A triangular number $m=u(u+1)/2$ satisfies $8m+1=(2u+1)^2$. We rule out every partner $k$ under these conditions.

$$n\equiv-1\pmod7,\quad n\not\equiv27\pmod{49},\qquad n\equiv1\pmod3,\quad n\not\equiv1\pmod9.$$

For $p=3$ or $7$, divisibility of $x^2+y^2$ by $p$ forces both $x$ and $y$ to be divisible by $p$. Raise $x^2\equiv-y^2$ to the even power $(p+1)/2$. Fermat's little theorem then gives $x^2\equiv y^2$.

## If the sum is square

Suppose $n+k=s^2$ and $8nk+1=t^2$. Eliminate $k$.

$$t^2-8ns^2=1-8n^2.$$

Modulo $7$ this says $t^2+s^2\equiv0$, so the left side is divisible by $49$. Write $n=7a+6$. Then $49\mid8n^2-1$ forces $a\equiv3\pmod7$ and hence $n\equiv27\pmod{49}$, a contradiction.

## If the product is square

Suppose $nk=s^2$ and $8(n+k)+1=t^2$. Modulo $3$ we get $s^2\equiv k$ and $t^2\equiv-k$. Thus $3$ divides both $s$ and $t$. Since $3\nmid n$, this implies $9\mid k$. Substitution gives $0\equiv8n+1\pmod9$, forcing the excluded $n\equiv1\pmod9$.

There are six allowed lifts modulo $49$ and two modulo $9$. The Chinese remainder theorem gives twelve complete classes modulo $441$. The class of $13$ alone settles the conjecture.

## Verification

Extract the project and run lake update. Partners.obstruction proves the modular test, Partners.progression gives the progression and Partners.A401860 proves infinitude. The count of twelve classes is a corollary in the text.

## Source and scope

An [earlier public proof dated 25 December 2026](https://github.com/lefttosolve2/open-math-agents/issues/359895) gives infinite families modulo 49. This independent derivation uses direct congruence contradictions.

Alex Ratushnyak · 2026-11-07 · [OEIS A401860](https://oeis.org/A401860) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A401/A401860.seq). [A402168](https://oeis.org/A402168) lists missing indices and reports modular arguments for individual values. Here one sufficient criterion applies to entire progressions. This note has not been peer reviewed and makes no claim of priority.
