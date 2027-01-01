# Which rectangle comes first?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Clark Kimberling proposed three order patterns for blocks in the same array of natural numbers. One comparison rule settles all three. Conversely, the entire aspect ratio can be recovered from the ranks.

## Three conjectures, one formula

Use zero-based coordinates and one-based ranks. Fill an infinite grid with the positive integers along successive antidiagonals, from top to bottom. Cell $(x,y)$ contains

$$W(x,y)=\frac{(x+y)(x+y+1)}2+x+1.$$

Tile the grid with disjoint rectangles of $h$ rows and $w$ columns, with $h,w\ge1$. Sum the entries of each block and rank all block sums in increasing order. The rank of block $(x,y)$ is

$$R_{h,w}(x,y)=1+x(y+1)+\sum_{i=1}^{x}\left\lfloor\frac{hi}{w}\right\rfloor+\sum_{j=1}^{y}\left\lceil\frac{wj}{h}\right\rceil.$$

This gives the three order arrays asked for in [A361974](https://oeis.org/A361974), [A361975](https://oeis.org/A361975) and [A361976](https://oeis.org/A361976). The proof uses only strict increase in the specified order, so the result also holds for any strictly increasing sequence of natural numbers placed in the same order.

## Compare corresponding cells

Block $(x,y)$ begins at $(hx,wy)$. Write $D=hx+wy$. At offset $(i,j)$ its antidiagonal number is $D+i+j$. If two blocks have different $D$, the smaller one has a smaller entry at every corresponding position. For equal $D$, the smaller row index gives the smaller entry throughout.

Consequently, distinct blocks have distinct sums. Block $(u,v)$ precedes $(x,y)$ exactly when

$$hu+wv<hx+wy\quad\text{or}\quad(hu+wv=hx+wy\ \land\ u<x).$$

## Two regions to count

Rows $u<x$ include equality. At fixed $u$ we may take $0\le v\le y+\lfloor h(x-u)/w\rfloor$, giving $x(y+1)$ and the first sum.

For the remaining rows $u\ge x$ we must have $v<y$ and $0\le u-x<w(y-v)/h$. At fixed $v$ there are exactly $\lceil w(y-v)/h\rceil$ choices. This is the second sum. The regions are disjoint. Add one for the target itself.

Every positive rank occurs exactly once. Ranks increase strictly with the sums. To find rank $k$, take the smallest sum among blocks of rank at least $k$. Such a block exists since infinitely many blocks have distinct ranks. Its predecessors can occupy only ranks 1 through $k-1$, forcing its rank to be $k$.

## Identifying the three arrays

For square blocks the two sums are triangular numbers, giving $R_{d,d}(x,y)=W(x,y)$. At $d=2$ this is the natural number array in A361976.

Next use $\sum_{i=1}^x\lfloor i/2\rfloor=\lfloor x^2/4\rfloor$. Advancing from $x$ to $x+2$ adds $x+1$ to both sides, and their first two values agree. Thus

$$R_{2,1}(x,y)=1+x(x+y+2)+\left\lfloor\frac{(y+1)^2}{4}\right\rfloor.$$

In the triangle of [A056537](https://oeis.org/A056537), set $n=x+y+1,k=x+1$. This is exactly $\lfloor(n-k+1)^2/4\rfloor+kn+k-n$, settling A361975.

For horizontal pairs the ranks are

$$R_{1,2}(x,y)=1+x(y+1)+\left\lfloor\frac{x^2}{4}\right\rfloor+y(y+1).$$

[A163255](https://oeis.org/A163255) is defined as the order array of [A163254](https://oeis.org/A163254). Translating the latter’s row-parity formula into our coordinates gives

$$S(x,y)=R_{1,2}(x,y)+\left\lfloor\frac{x+2y}{2}\right\rfloor+1.$$

The added quantity is nondecreasing in $D=x+2y$ and constant at fixed $D$. It preserves every comparison. Thus the order array in A361974 is A163255.

## Recovering the aspect ratio

Scaling both dimensions by the same positive integer preserves the order. Conversely, even the first column identifies the ratio, since

$$R_{h,w}(x+1,0)-R_{h,w}(x,0)=1+\left\lfloor\frac{h(x+1)}{w}\right\rfloor.$$

If dimensions $(h,w)$ and $(a,b)$ give the same ranks, take $x+1=wb$ to get $hb=aw$. Conversely, scale the first by $b$ and the second by $w$ to obtain identical dimensions.

Only $xy$ involves both coordinates in the rank formula. Consequently, any four neighboring ranks satisfy

$$R(x+1,y+1)+R(x,y)=R(x+1,y)+R(x,y+1)+1.$$

## Verification

Extract the project and run lake update. Then run lake build. Theorem rectangle counts the predecessors, kimberling covers all three entries, IsOrder.complete proves no ranks are skipped, and rigidity characterizes the aspect ratio.

## Source and scope

Clark Kimberling · 2023-04-01 · [OEIS A361974](https://oeis.org/A361974) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A361/A361974.seq). Clark Kimberling recorded the three observations on April 1, 2023. We use the definition of order array in [A333029](https://oeis.org/A333029), Philippe Deléham’s triangular formula for A056537 and the quarter-squares of [A002620](https://oeis.org/A002620). We count the three instances as one problem. This note has not been peer reviewed and makes no claim of priority.
