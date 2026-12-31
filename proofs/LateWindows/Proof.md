# A remainder predicts late deviations

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Some ascending Chebyshev vectors leave the predicted pattern early. Others follow it for hundreds of thousands of terms. Among the two degree classes left by the preceding note, a single remainder gives an exact formula in half the cases and a uniform lower bound in the others.

## The prediction

Take $j\ge10$ congruent to $2$ or $3$ modulo four. Write $r=j\bmod2$, and let $A_i$ be the coefficient of $x^i$ in the first-kind Chebyshev polynomial $T_j$. Use the ascending vector $(A_r,\ldots,A_j)$ with all internal zeros retained. Put

$$W=j-r,\qquad m=j+r,\qquad L=mW,\qquad D=(m-1)W,\qquad M=L+D.$$

Start with $1,\ldots,W$. Append a trial and take the dot product of the latest $W+1$ terms with the vector to form a new forbidden value. The trial must exceed the last term and avoid all old forbidden values. Its new value must avoid all earlier terms and the trial itself. Choose the least eligible integer.

The block prediction takes the first $L$ positive integers of every row of length $M$. We seek the first positive integer $Y$ at which actual membership differs.

## A test by a single division

Set $h=1-A_r$ and $B=A_{r+2}-h$. Both have simple expressions.

| Degree | $h$ | $B$ |
| --- | --- | --- |
| Even | $2$ | $j^2/2-2$ |
| Odd | $j+1$ | $j(j^2-1)/6-j-1$ |

Divide $mB$ by $2m-1$. Subtract the quotient from $B$ to obtain $Q$, and call the remainder $E$.

$$E=mB\bmod(2m-1),\qquad Q=B-\left\lfloor\frac{mB}{2m-1}\right\rfloor.$$

**If $E<m$**, the first disagreement is exactly $Y=MQ+W-3$. The pattern predicts it and the greedy rule rejects it.

**If $E\ge m$**, the two sets agree at every positive integer strictly below $DK$, where

$$K=\min\{2^{j-1},-A_{r+4}-B\}\ge3B.$$

This bound leaves open whether a deviation ever occurs. The calculator evaluates the formulas in the browser. Its input limit applies only to this page.

## Why the other windows cannot interfere

Use zero-based rows and columns. A full window in the predicted pattern ending at $x=qM+u+1$ produces the forbidden value

$$f=x+D H_u,\qquad H_u=\sum_{i=0}^{\min(u,W)} A_{j-i}.$$

This follows by subtracting an extra $D$ from every earlier term across a row boundary. For $u\ge W$, $H_u=1$. By the end of each occupied run these windows mark the whole skipped interval. Among crossing windows the last two columns have $H_u=h$ and the preceding two have $H_u=-B$. All the others satisfy $|H_u|\ge K$.

The estimate comes from the recurrence

$$(p+1)(p+2)A_{p+2}=-(j^2-p^2)A_p.$$

Nonzero coefficients alternate in sign and the ratio of successive magnitudes decreases with the degree. Cut the list at the summation boundary. From one end we can approach the cut with nondecreasing magnitudes. At the high end the first term is $2^{j-1}$ and the second has at least twice this magnitude. At the low end use the total $1$ to compute the complementary sum. The first column sum after the two exceptional pairs is $-A_{r+4}-B$, and the next coefficient $A_{r+6}$ is at least $-2A_{r+4}$.

The same induction applies at either end. Once a partial sum is between zero and the last summand, at least $K$ from each, adding a summand of opposite sign and greater or equal magnitude preserves both margins. Finally $-A_{r+4}\ge4A_{r+2}$ and $6A_{r+2}\le j^3\le 2^j$ give $K\ge3B$.

## Which row receives the mark

The last two crossing columns have even $h$ with $2\le h\le m$. Since $2D=M-W$, shifting either column by $Dh$ always lands in a skipped interval.

The preceding pair has displacement $-DB$. Division gives $MQ=DB+EW$, so the forbidden value is

$$f=(q-Q)M+EW+u+1.$$

If $E\ge m$, this value is either nonpositive or in a skipped interval. More distant collisions cannot have both endpoints below $DK$. Thus agreement holds strictly below that bound.

If $E<m$, the mark is nonpositive for $q<Q$. In row $Q$ we first reach $u=W-4$, whose forbidden value $EW+W-3$ was selected in the first row. Here $Y=MQ+W-3\le DB+L\le DK$. Every earlier predicted term is legal and earlier windows have marked all intervening gaps. This proves first disagreement.

## A quartic for even degrees

For $j=8k+2$ with $k\ge1$, multiplication gives $Q=16k^2+7k$ and $E=5k<j$. Hence

$$Y=j(2j-1)(16k^2+7k)+j-3.$$

For instance $j=10$ gives $4{,}377$. For $j=8k+6$ with $k\ge1$ we have $E=13k+8\ge j$, so the lower bound applies.

## A quintic for odd degrees

For $j\equiv3\pmod4$, define

$$P=8j^3-4j^2-54j-21,\qquad \gamma=(-P)\bmod96.$$

The identity $96jB=(2j+1)P+21$ gives $96Q=P+\gamma$ and $96E=(2j+1)\gamma-21$. Since $\gamma\equiv3\pmod8$ and $j\ge11$, the test $E<m$ is equivalent to $\gamma<48$. When it holds,

$$Y=(j-1)(2j+1)\frac{P+\gamma}{96}+j-4.$$

This is a quintic on each fixed residue class modulo $48$. For example $j=19$ gives $383{,}307$. Increasing the degree by $24$ moves $\gamma$ by $48$ modulo $96$, reversing the test. Adding $48$ restores it. This explains part of the variation between degrees.

## Checking the proof

The project contains five Lean files. Run lake update in the extracted project first. The exact statements prove full agreement before the indicated integer and rejection of that integer. The lower bounds give agreement strictly below the cutoff. The browser calculator is separate from the formal proofs.

| Theorem | Content |
| --- | --- |
| Later.Late.remote | Uniform bound on the other crossing windows |
| Later.Late.dichotomy | The two outcomes of the remainder test |
| Later.quartic | Quartic formula |
| Later.even_later | Bound for the other even degrees |
| Later.odd_test | Test modulo $96$ for odd degrees |
| Later.switch and Later.periodic | Shifts by $24$ and $48$ |
| Later.quintic | Quintic formula and the complementary lower bound |

## References and scope

Hoang Xuan Thanh, [Volume I, version 2.1](https://doi.org/10.5281/zenodo.25410610), Chapter 6, Question 6 asks about late and irregular departures. The examples for $j=10,19$ are from that source. Here we derive two families of exact formulas and bounds in the complementary cases. The complete list of first departures in the lower-bound branch and the classification of degrees with permanent blocks remain open in this analysis.

AI-generated proof and code, without peer review or a claim of priority.
