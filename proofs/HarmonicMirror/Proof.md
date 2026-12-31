# Harmonic numbers reflected across Pascal’s triangle

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Peter Bala’s conjecture concerns the even rows of Pascal’s triangle. Centering the sum on the midpoint of row $m$ gives an identity for every positive integer $m$.

## All positive rows

Let $H_k=\sum_{i=1}^k 1/i$, $H_0=0$ and $W_k=\binom mk^2$. We prove

$$\sum_{k=0}^m W_k(2k-m)(H_k-H_{m-k})=\binom{2m}m.$$

Set $m=2n$, put $j=k-n$, and divide by two to recover

$$\sum_{j=-n}^n\binom{2n}{n+j}^2 j(H_{n+j}-H_{n-j})=\binom{4n-1}{2n}.$$

## Cancel the denominator

Use $V_k=W_k(k^2H_k-k)$. The term $-k$ cancels the extra $1/(k+1)$ in $H_{k+1}$. Since $(k+1)^2W_{k+1}=(m-k)^2W_k$,

$$V_{k+1}-V_k=W_k\bigl(k-m(2k-m)H_k\bigr).$$

Write the same equation at $m-k$ and add, using $W_{m-k}=W_k$. For $J_k=V_k-V_{m+1-k}$ the result is

$$J_{k+1}-J_k=mW_k\bigl(1-(2k-m)(H_k-H_{m-k})\bigr).$$

Both endpoints $J_0$ and $J_{m+1}$ vanish. Sum, cancel the positive factor $m$, and apply Vandermonde’s identity $\sum_k W_k=\binom{2m}m$.

## Verification

Extract the project and run lake update. Run lake build. Mirror.diff is the reflected difference, Mirror.all_rows the general identity and Mirror.A259557 the original claim with the natural index $k=n+j$.

## Source and scope

Peter Bala · 2026-11-27 · [OEIS A259557](https://oeis.org/A259557) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A259/A259557.seq). We use Mathlib’s harmonic numbers and Vandermonde identity. The even-row case and its generalization count as one problem. This note has not been peer reviewed and makes no claim of priority.
