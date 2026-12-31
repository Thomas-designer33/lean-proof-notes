# How a rounded square root gives cubic growth

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Start at an integer $a_0=b\ge1$. At each step add the integer part of the square root of the running sum to the last term. Can the initial value change the leading term? Two quartic polynomials answer the question.

## Absorb the rounding error in a second difference

$$S_n=\sum_{i=0}^n a_i,\qquad a_{n+1}=a_n+\lfloor\sqrt{S_n}\rfloor .$$

Scale the sum and the current term by 144. Compare the sum with $P$ and the term with its difference $Q$. The square in $P$ leaves a quadratic after taking the root.

$$P_c(t)=(t^2+c)^2,\qquad Q_c(t)=P_c(t)-P_c(t-1).$$

$$Q_c(t+1)-Q_c(t)=12t^2+2+4c.$$

Write $d=\lfloor\sqrt{S_n}\rfloor$. If $144S_n\ge P_{24}(t)$, then $t^2+24<12(d+1)$, so $144d>12t^2+144$, exceeding the required $12t^2+98$. Conversely, $144S_n\le P_0(t)$ gives $144d\le12t^2$. Both comparisons advance one step for the term. Adding that new term advances the sum.

## Two shifts and two limits

Start the lower bound at $n=3,t=0$ since $S_3\ge4$ and $Q_{24}(0)=-49$. Start the upper bound at $n=0,t=144b$. Relax the two polynomials slightly for $n\ge4$ to obtain

$$(n-4)^3\le36a_n\le(n+144b)^3,\qquad(n-4)^4\le144S_n\le(n+144b)^4.$$

Divide by $n^3$ and $n^4$ respectively. Both ends approach one. Every fixed positive integer start therefore has the same leading terms. Starting at zero keeps both sequences at zero forever.

$$a_n\sim n^3/36,\qquad S_n\sim n^4/144.$$

## Verification

Extract the project and run lake update. Then run lake build. RootGrowth.total identifies the running sum, bounds gives the pointwise inequalities, asymptotics proves both limits, and zeroStart covers the exception.

## Source and scope

Hugo van der Sanden · 2016-08-02 · [OEIS A275580](https://oeis.org/A275580) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A275/A275580.seq). [Sequence A275580](https://oeis.org/A275580#COMMENTS) starts at one. Robert Israel gave [formulas](https://oeis.org/A275580/a275580.pdf) for that start. This note addresses the observation about varying the initial value among nonnegative integers. This note has not been peer reviewed and makes no claim of priority.
