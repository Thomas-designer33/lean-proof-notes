# One residue bounds every gap

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

If the coefficients sum to one and the last is $+1$ or $-1$, every infinite greedy run has bounded, eventually periodic gaps. For $(-b,b+2,-1)$ a run exists for every integer $b$, including the book's example $b=49$.

## A more general residue condition

Start at $1,\ldots,W$. Each new term completes a window of length $W+1$. The term must avoid all previous values of the linear form, and the new value must avoid the trial term and all earlier terms. Choose the least larger integer satisfying these restrictions.

Write $t\ne0$ for the last coefficient. Together with the $W$ earlier coefficients it sums to one. Suppose one earlier position can be distinguished so that every other earlier coefficient is divisible by $t$. Then every value of the form is congruent modulo $|t|$ to the term at the distinguished position.

Under this condition every infinite run has bounded, eventually periodic gaps. If $t\ne1$, a sufficiently large trial avoids all the forbidden equalities and continuation is always possible. For $t=1$ the hypothesis of an infinite run is retained.

## A progression that cannot be selected

Let $L$ be the sum of absolute values of the coefficients, $C=LW$, and $s=|t|$. No arithmetic progression of length $2C+1$ with step $s$ can lie entirely in the selected set.

Suppose one did. Place its central term $z$ at the distinguished position of a completed window. There are at least $W$ terms of the progression on either side, so every term in the window lies within $Ws$ of $z$. The coefficients sum to one, hence the value of the form lies within $LWs=Cs$ of $z$. Congruence forces that value into the progression. This contradicts disjointness of all completed values from all selected terms.

## A long rejection needs an old value

Fix the current term $a_n$ and try successive increments $d=1,2,\ldots$. The newly generated value is affine in $d$ with slope $t$. Among any $H=2C+1$ consecutive trials at least one new value must be absent from the selected set. For negative $t$, read the progression in reverse.

Equality of a trial term with its own value can occur at most once. Two such equalities would make the affine functions identical, preventing any continuation. Thus every interval of $2H$ consecutive rejections needs a trial that hit a previously generated value.

## How many old values can reach that far?

Set $N=2C^2+1$, $D=2HN$ and $G=2LD$. Suppose the current gap is the first larger than $G$. All $D$ trials starting at $LD+1$ are rejected. Divide them into $N$ blocks of length $2H$. They require at least $N$ distinct old windows.

Each such window ends at a term at most $a_n$, yet produces a value greater than $a_n+LD$. Centering the form at the endpoint bounds this difference by $L$ times the span of the window. Its span must therefore exceed $D$. Every preceding gap is at most $G$, so each window spans at most $WG$. Its endpoint thus lies in $(a_n-CG+LD,a_n]$.

Group windows by the index of their final term modulo $W$. Within one group the windows use disjoint gaps. Take the final $D$ integer positions of each window, including the endpoint. These lie in $(a_n-CG,a_n]$. The total number of windows is at most

$$\frac{WCG}{D}=2C^2<N.$$

This contradiction gives an explicit bound $G$ without simulating long sequences.

## A finite memory

Put $M=CG+W$. Record the distances of the last $M$ steps from the current term. Each distance lies between 0 and $MG$. The bounds on completed and proposed values ensure that this record suffices for every comparison affecting a trial with $d\le G$.

Equal records give equal next gaps and equal updated records. There are only finitely many records, so the gaps eventually repeat, and the terms translate by the same positive integer over each period.

## Verification

The archive includes two Lean files. Run lake update once in the extracted project. The code uses $r=W-1$ and lists the old coefficients starting from the most recent term.

| Theorem | Content |
| --- | --- |
| Pivot.Form.Run.avoid | Exclusion of long complete progressions |
| Pivot.Form.Run.old_block | A block of rejections needs an old value |
| Pivot.Form.Run.packing | Bound on the number of distant old windows |
| Pivot.Form.residue_pivot | General residue criterion |
| Pivot.Form.unit_tail | Both unit final coefficients |
| Pivot.Form.all_triples | Every triple $(-b,b+2,-1)$ |
| Pivot.Form.forty_nine | The parameter $b=49$ |

## References and scope

Chapter 6, Questions 1 and 3 of Hoang Xuan Thanh's [Volume I, version 2.1](https://doi.org/10.5281/zenodo.25410610) discuss these issues. The book lists $b=49$ among parameters lacking period certificates. Here we establish existence of periods for the whole family. The numerical least periods, the occurrence of rejections caused solely by new values, and the unrestricted sum-one conjecture remain outside this result.

AI-generated proof and code, without peer review or a claim of priority.
