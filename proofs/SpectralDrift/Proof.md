# An error that gains one at every step

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The spectral criterion predicts bounded distance from an affine function if every eigenvalue except the leading one has modulus at most one. The greedy form $(2,1)$ disproves this implication.

## A ternary example

Start at $a_0=1$ and take the least larger integer avoiding all previously formed $2a_i+a_{i+1}$. These values are exactly the holes. Consecutive forbidden values differ by at least three, so all gaps are one or two.

Let $\chi$ be the membership bit, with $\chi(0)=0$. For $n\ge1$ we have

$$\chi(3n)=1,\quad \chi(3n+1)=1-\chi(n)\chi(n+1),\quad \chi(3n+2)=\chi(n+1).$$

The first two identities follow because a forbidden value is either $3a_i+1$ or $3a_i+2$. For the third, a hole at $n+1$ has selected neighbors on both sides, producing a hole at $3n+2$. Conversely such a hole requires a gap of two.

## Two exact indices

Let $C(x)$ count selected integers strictly below $x$. Each triple $3n,3n+1,3n+2$ contains $3-\chi(n)$ selected integers. Including the initial $1,2$ gives $C(3n)=3n-1-C(n)$. Applying this twice gives

$$C(9x)=6x+C(x),\qquad C(9x+3)=6x+C(x)+2.$$

Both endpoints are selected. Taking $x=a_i$ yields

$$a_{i+6x}=9x,\qquad a_{i+6x+2}=9x+3.$$

If $a_i=si+c+O(1)$, subtracting the starting relation from the first identity forces $(8-6s)x$ to be bounded, so $s=4/3$. But each use of the second identity adds one to the scaled error.

$$3(9x+3)-4(i+6x+2)=(3x-4i)+1.$$

We can start at any index and repeat indefinitely. No affine approximation has bounded error.

## Three neighboring states

At a positive integer only three pairs of consecutive bits are possible, $A=11$, $B=10$, $C=01$. The ternary rule gives the following children.

| State | 0 | 1 | 2 |
| --- | --- | --- | --- |
| A | B | C | A |
| B | A | B | C |
| C | A | A | A |

The sum of the three digit transition matrices has characteristic polynomial $z(z-3)(z+1)$. The eigenvalue $-1$ has modulus one, yet error can accumulate along a chosen path.

## Why larger windows do not rescue the criterion

Let $v(n)$ depend only on the bits in a fixed finite window about $n$. The eigenvector equation for the transition sum reads

$$zv(n)=v(3n)+v(3n+1)+v(3n+2).$$

It is enough that this hold on a tail. Suppose $z\ne0,\pm1$. Write the window as $[n-r,n+r+1]$. When $r\ge1$ this window determines the windows of parameter $r+1$ at all three children. Dividing by $z$ repeatedly reduces the required information to the four bits on $[n-1,n+2]$.

Suppose $n,m$ share their neighboring state. Since $\chi(3n-1)=\chi(n)$, the first two children have matching four-bit windows. Put $T(n)=3n+2$. Then

$$z(v(n)-v(m))=v(T(n))-v(T(m)).$$

The two points on the right still share a neighboring state. After two applications of $T$ both have state $A$. From $A$ the next four-bit window is $(0,1,1,1-\chi(n+2))$. Its final bit then flips at each step and returns after two steps. Any nonzero difference would force $z^2=1$. Thus $v$ depends only on the neighboring state, and the table forces $z=3$.

The constant function realizes $3$. Giving selected integers value $1$ and holes value $-3$ realizes $-1$. The second largest modulus is therefore exactly one in every such window presentation.

## Verification

Run lake update after extraction. Drift.indices gives the index identities. Drift.no_affine handles arbitrary real slopes, intercepts, bounds and starting points. Drift.spectral_counterexample combines this with deterministic finite windows and a complex eigenvalue bound. The project reuses the two-term greedy definitions and existence and uniqueness argument from MixedScales.

## Source and scope

See Hoang Xuan Thanh, [Greedy sequences avoiding linear expressions, volume I, version 2.1](https://doi.org/10.5281/zenodo.25410610), the spectral criterion of chapter 1 and open question 3 of chapter 3. The spectrum here is for the sum of the digit matrices. The counterexample addresses the modulus-at-most-one assertion. It leaves the growth formula for larger moduli undecided. This note has not been peer reviewed and makes no claim of priority.
