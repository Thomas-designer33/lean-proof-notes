# Alternating least prime factors

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Start with two. At each even position, multiply all earlier odd-positioned values, add one and take the least prime factor. At odd positions use the earlier even positions instead. Michel Marcus conjectured that the odd places always give two and the even places reproduce a familiar factor sequence.

## Induct on both parities together

Let $b(n)$ be the least prime factor of $2^n+1$. For $n\ge1$ it is odd. Suppose all earlier even places give their corresponding $b$ values. Their product is odd, so adding one makes its least prime factor two. The initial empty product is odd as well.

The first $t+1$ odd places now all equal two. Their product is exactly $2^{t+1}$. This proves both formulas together

$$a(2t+1)=2,\qquad a(2t+2)=b(t+1).$$

## Every value recurs

Set $P=b(n)$. For every odd prime $p$ at most $P$, we have $p-1\mid P!$. Increasing the exponent by any multiple of $P!$ therefore leaves $2^n+1$ unchanged modulo $p$. Thus $P$ remains a divisor and every smaller prime stays excluded.

$$b(n+jP!)=P\qquad(n\ge1,\ j\ge0).$$

## Infinitely many different values

Taking $n=2^k$ gives the Fermat numbers $2^{2^k}+1$. Distinct Fermat numbers are coprime, so their least prime factors are pairwise distinct. The even places therefore assume infinitely many different values, each infinitely often.

## Verification

Extract the project and run lake update. Then run lake build. AlternatingFactors.solve proves equivalence with the defining rule, existsSolution constructs a solution, repeats gives the arithmetic progressions and distinct proves injectivity on the indicated subsequence.

## Source and scope

Anders Hellström · 2015-07-19 · [OEIS A260218](https://oeis.org/A260218) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A260/A260218.seq). See the conjecture in [A260218](https://oeis.org/A260218#FORMULA). Israel already noted recurrence of each value in [A002586](https://oeis.org/A002586#COMMENTS). Here we give an explicit common difference and use Mathlib’s classical coprimality theorem for Fermat numbers. This note has not been peer reviewed and makes no claim of priority.
