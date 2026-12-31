# Why a cosine threshold moves by four or five

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

For each positive integer $n$, let $a(n)$ be the least positive integer $k$ such that $\cos(\pi/k)+1/(kn)>1$. We prove that adjacent differences are four or five and bound the error in the number of fives in every prefix.

## Keep the scale of the error

Put $C=\pi^2/2$ and $B(x)=x^2(1-\cos(\pi/x))$. The test is $nB(k)<k$. For $x\ge 1$ the chord bound for sine and quadratic and quartic bounds for cosine give

$$2\le B(x)<C,\qquad x^2(C-B(x))\le \pi^4/24<9/2.$$

Take $k=a(n)$. It exceeds $2n$ and hence is at least three. The estimate and $4.9<C<5$ give $B(k)>4$, so $k>4n$. Feed this improvement back into the remainder and note that $\lceil Cn\rceil$ always passes the test.

$$Cn-\frac{3}{10n}<a(n)\le\lceil Cn\rceil<Cn+1.$$

## The integer gap rules out a sixth step

The estimate immediately gives $a(n+1)-a(n)>3$. For the other direction it suffices to have $k+5\ge C(n+1)$. Otherwise $k<5n$, so integrality gives $k+1\le5n$. Together with $k>Cn-3/10$ this forces $(5-C)n>7/10$.

Yet the very same assumption yields $(5-C)n<n(Cn-k)<3/10$, a contradiction. Here the shrinking error is essential.

## Counting jumps of five

Let $H_m$ count jumps of five among the first $m$ increments. Since $a(1)=5$, telescoping gives $a(m+1)=5+4m+H_m$. Substitution into the two bounds yields more than an average.

$$\left|H_m-\left(\frac{\pi^2}{2}-4\right)m\right|<1.$$

The frequency of fives therefore tends to $C-4$ and that of fours to $5-C$. Both are positive.

## Verification

Extract the project and run lake update. Then run lake build. CosineStep.least certifies the minimum, jump proves the step claim, and discrepancy and density give the counting bound and limiting frequency.

## Source and scope

Clark Kimberling · 2014-10-07 · [OEIS A248359](https://oeis.org/A248359) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A248/A248359.seq). See [A248359](https://oeis.org/A248359#COMMENTS) for the question and Václav Kotešovec's observation about the mean growth rate and the lack of a limit for the differences. This note has not been peer reviewed and makes no claim of priority.
