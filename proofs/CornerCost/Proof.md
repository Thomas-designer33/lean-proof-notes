# Two ceilings and a minimum semiperimeter

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Fit $n$ unit cells into a rectangle with integral sides, allowing empty cells. Put $r=\lceil\sqrt n\rceil$. For every positive integer $n$, fixing one side at $r$ and making the other just long enough minimizes the semiperimeter and gives

## An error of at most one

$$r+\left\lceil n/r\right\rceil=\left\lceil 2\sqrt n\right\rceil.$$

Let $k=\lceil 2\sqrt n\rceil$. Every feasible rectangle satisfies $(x+y)^2\ge 4xy\ge 4n$, so its semiperimeter is at least $k$. Try the two sides $r$ and $k-r$. The ceilings give $0\le 2r-k<2$. This is an integer, so its square is at most one.

$$4n\le k^2=4r(k-r)+(2r-k)^2\le 4r(k-r)+1.$$

Both $4n$ and $4r(k-r)$ are multiples of four. The unit of slack therefore disappears, giving $n\le r(k-r)$. This achieves the lower bound, so shortening the second side to $\lceil n/r\rceil$ cannot improve it.

## When the rectangle is full

For $n=xy$ the entry asks when these two positive factors attain the minimum sum. Since $2\sqrt{xy}\le x+y$, it suffices to test $x+y-1<2\sqrt{xy}$. Squaring yields a criterion using the gap between the factors.

$$(x-y)^2<2(x+y)-1.$$

## Verification

Extract the project and run lake update. Then run lake build. CornerCost.formula proves the rounding identity, minimum realizes the least semiperimeter, and pair characterizes the factor pairs.

## Source and scope

Michel Marcus · 2015-06-21 · [OEIS A259227](https://oeis.org/A259227) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A259/A259227.seq). See the observation in [A259227](https://oeis.org/A259227#COMMENTS). The right side uses Mircea Merca's formula in [A027434](https://oeis.org/A027434#FORMULA). This note has not been peer reviewed and makes no claim of priority.
