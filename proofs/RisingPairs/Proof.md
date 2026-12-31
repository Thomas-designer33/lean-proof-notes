# Add a column, cancel a term

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Place the largest unused letter of each row at its front. Sometimes this column can be added, and sometimes the first column should be removed. Pairing the two possibilities leaves only the constant term.

## No common rise

Let $a_d(n)$ count arrays of $d$ permutations of length $n$ in which no two adjacent columns rise in every row. For $d=2$ this is A000275. We prove

$$\sum_{n\ge0}a_d(n)x^n\sum_{k\ge0}\binom{n+k}{k}^{d}(-x)^k=1.$$

Fix the total degree $N=n+k$. In each row choose $n$ distinct letters from $1,\ldots,N$ and use the permutation to specify their order. Each legal array of width $n$ appears once with sign $(-1)^{N-n}$.

## When to delete the first column

Call a nonempty array locked if the first entry of every row exceeds every unused letter of that row. A row with no unused letters satisfies the condition automatically. The empty array is unlocked.

For an unlocked array, prepend the largest unused letter in each row. A new common rise would mean that the previous first entry exceeded all unused letters in every row, a contradiction. The enlarged array is locked.

For a locked array, delete column one. The deleted letters are now the largest unused ones, and putting them back is legal. Thus the shorter array is unlocked and the two operations are inverse. When $N>0$, the empty array can grow and every full array can shrink.

## What survives a cutoff

Cutting off at width $m$ leaves precisely the unlocked arrays of width $m$. Writing their number as $U_d(N,m)$ gives

$$\sum_{n=0}^{m}(-1)^{m-n}\binom{N}{n}^{d}a_d(n)=U_d(N,m)\qquad(0\le m\le N).$$

For $m=N>0$ this is zero. At $N=0$ there is exactly one empty array, giving the constant term one.

## Verification

Extract the project and run lake update. Then run lake build. RisingPairs.standardize separates letter choice from rank order, bijection proves that insertion and deletion are inverse and alternating counts the surviving terms. The theorem all_rows permits independent cutoffs for the two sums.

## Source and scope

Peter Bala · 2011-08-08 · [OEIS A000275](https://oeis.org/A000275) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A000/A000275.seq). Collecting equal degrees also reduces the original double sum to a recurrence already in the entry. Here we give a direct pairing proof from the permutation definition. For previous work on common rises in arrays see [Abramson and Promislow, 1978](https://doi.org/10.1016/0097-3165(78)90012-2). This note has not been peer reviewed and makes no claim of priority.
