# Add one to the cubic to rule out squares

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Let $a_n=n^3+(n+1)(n+2)$. The sequence recorded by Bruno Berselli appears to skip every square. Adding one reveals an impossible factor.

## Divisors of a sum of squares

If $d\mid x^2+y^2$ with $x,y$ coprime, then $-1$ is a square modulo $d$. A consequence of the two-square theorem writes $d$ itself as a sum of two squares, ruling out residue three modulo four. A multiple of four would force both $x$ and $y$ even. Therefore

$$d\equiv1\ \text{or}\ 2\pmod4.$$

Now suppose $a_n=x^2$. Adding one and factoring gives

$$x^2+1=(n+1)(n^2+3).$$

The second factor can only be three or zero modulo four, a contradiction. In fact no $n^2+4k+3$ divides a sum of two coprime squares. Strict increase makes the given sequence a subsequence of the nonsquares.

## A second observation about rounding

The entry also mentions a floor formula reproducing consecutive terms. It works for every $n\ge2$. With $b=n^3+3n$, consider the two differences

$$(n^2+2)^3-b^2=3n^2+8,\quad(b+1)^2-(n^2+2)^3=(2n-3)n^2+6n-7.$$

Both are positive, giving

$$a_n=\left\lfloor\sqrt{(n^2+2)^3}\right\rfloor+n^2+2.$$

## Verification

Extract the project and run lake update. Then run lake build. SquareBarrier.primitive and barrier give the general restriction, nonsquare and increasing prove the subsequence claim, and floorFormula certifies the floor formula.

## Source and scope

Bruno Berselli · 2016-03-11 · [OEIS A270109](https://oeis.org/A270109) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A270/A270109.seq). The [entry A270109](https://oeis.org/A270109#COMMENTS) credits a suggestion by Giuseppe Amoruso on the BASE Cinque forum. The two-square step uses mathlib’s Nat.eq_sq_add_sq_of_isSquare_mod_neg_one. This note has not been peer reviewed and makes no claim of priority.
