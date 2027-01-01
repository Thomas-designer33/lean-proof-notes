# Two diagonals separated by a single letter

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

In every prefix of a word on $A,B,C$, require at least as many $A$’s as $B$’s and at least as many $A$’s as $C$’s. Starting with the second diagonal, the first nonzero terms repeat in pairs. A forced last letter explains why. Splitting at the final letter also gives the exact denominator of each diagonal.

## The first term counts returns to the origin

Write $D_d(k)$ for the number of valid words with $k$ copies of $A$ and a total of $d$ copies of $B$ or $C$. This is row $k+d$, column $k$ of the array. Number the main diagonal first, so $m=d+1$. Since each of $B,C$ occurs at most $k$ times, we need $2k\ge d$. Put

$$s=\left\lceil\frac d2\right\rceil=\left\lfloor\frac m2\right\rfloor.$$

Interpret $A,B,C$ as the steps $(1,1),(-1,0),(0,-1)$. Valid words give walks in the closed first quadrant. If $d=2s$ and $k=s$, each letter occurs $s$ times and the walk returns to the origin.

If $d=2s-1$ and $k=s$, one of $B,C$ occurs $s$ times and the other $s-1$ times. Append the missing letter. Conversely, any nonempty return ends in $B$ or $C$, so dropping its last step reverses the construction. The gold step in the figure completes $AABBC$ to $AABBCC$.

There is always a balanced word, for instance $(ABC)^s$. Thus the first nonzero term occurs at $s$ and equals the Kreweras number $K_s$. The classical counting theorem gives

$$D_d(s)=K_s=\frac{4^s(3s)!}{(s+1)!(2s+1)!}.$$

## Only the initial terms need correction

For $k\ge d+1$, split $D_{d+1}(k)$ by the last letter. Exactly $D_{d+1}(k-1)$ words end in $A$. Every word counted by $D_d(k)$ permits both a left step and a down step because the combined count of the other letters is still less than $k$. Hence

$$D_{d+1}(k)-D_{d+1}(k-1)=2D_d(k).$$

Let $F_d(x)=\sum_{k\ge0}D_d(k)x^k$. The recurrence makes every coefficient above degree $d$ vanish in the following difference. Thus it is an integer polynomial of degree at most $d$.

$$B_d(x)=2F_d(x)-(1-x)F_{d+1}(x).$$

## No factor cancels

Define $P_d=(1-x)^{d+1}F_d$. With $d=0$ only the word consisting entirely of $A$’s is possible at each length, giving $P_0=1$. We have

$$P_{d+1}=2P_d-(1-x)^{d+1}B_d.$$

Inductively each $P_d$ is an integer polynomial with $P_d(1)=2^d$. Removing the $s$ initial zeros divides out $x^s$ and preserves the value at $1$. With $Q_m=P_d/x^s$, this gives

$$\sum_{j\ge0}D_d(s+j)x^j=\frac{Q_m(x)}{(1-x)^m},\qquad Q_m(1)=2^{m-1}.$$

The denominator has exponent exactly $m$. Only polynomials were evaluated at $1$, so no convergence at that point is required.

## Verification

Extract the project and run lake update. Then run lake build. KrewerasDiagonal.diagonal_coeff matches the shifted series to the array. Theorems one_left and balanced verify the first-term correspondence. A398472 and exact_order give the first nonzero term, the integer numerator and the exact pole order. Lean defines K by the balanced words. The factorial evaluation uses the classical theorem cited below.

## Source and scope

John Tyler Rascoe · 2026-07-30 · [OEIS A398472](https://oeis.org/A398472) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A398/A398472.seq). See the observation in [A398472](https://oeis.org/A398472#COMMENTS). The balanced-word count is [A006335](https://oeis.org/A006335). For the definition and classical evaluation see Sam Hopkins and Martin Rubey, [Promotion of Kreweras words](https://link.springer.com/article/10.1007/s00029-021-00714-6). We number the main diagonal one and begin each generating function at the first nonzero term. This note has not been peer reviewed and makes no claim of priority.
