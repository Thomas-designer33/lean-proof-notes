# How many circles do two rows determine?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Four concyclic points give the same circle four times. Fix its vertical axis first and just two distances, one in each row, specify the circle uniquely.

## From three points to two distances

Put the rows at $y=0,1$ with columns $0,\ldots,n-1$. Let $a(n)$ count the distinct circles through noncollinear triples. The two formulas conjectured by Shannon and Sloane combine into

$$\boxed{4a(n)=2n^3-n^2-4n+3(n\bmod 2).}$$

Two of the points are in one row, say at columns $i,j$. The center has abscissa $s/2$ with $s=i+j$. Label each column by $|2x-s|$, twice its distance to the axis. Given labels $a$ below and $b$ above, the equation is

$$(2x-s)^2+4y(y-1)=(1-y)a^2+yb^2.$$

Conversely the coefficients recover $s,a^2,b^2$ and hence the nonnegative labels. The only choices to discard are those for which each row supplies just one point.

## Count along one axis

Take $0\le s\le n-1$. In one row there are $p=\lfloor(s+1)/2\rfloor$ mirror pairs, indexed by their larger column $s/2<x\le s$. Each pair shares a label. Thus there are $n-p$ labels, of which $n-2p$ occur only once.

$$f_n(s)=(n-p)^2-(n-2p)^2=2np-3p^2.$$

For instance at $n=6,\ s=5$ the labels read $5,3,1,1,3,5$. Each row gives three choices, all paired, so exactly nine circles have this axis.

## Count the middle axis once

Reflecting the grid pairs the axes $s$ and $2n-2-s$. Double the left half and remove the extra copy of the middle axis.

$$a(n)=2\sum_{s=0}^{n-1}f_n(s)-f_n(n-1).$$

Set $H_m=\sum_{s=0}^{2m-1}f_n(s)$. The two new terms in $H_{m+1}$ have $p=m,m+1$. Starting with $H_0=0$, induction gives

$$H_m=2nm^2-2m^3-m.$$

At $n=2m$ the total is $2H_m-(2nm-3m^2)$. At $n=2m+1$ it is $2H_m+(2nm-3m^2)$. Substitution gives the stated formula.

## Verification

Extract the project and run lake update. Then run lake build. GridCircles.circle_iff characterizes normalized equations through at least three grid points. GridCircles.equation_inj proves uniqueness. GridCircles.shannon_sloane proves the count.

## Source and scope

Scott R. Shannon & N. J. A. Sloane · 2025-06-07 · [OEIS A384700](https://oeis.org/A384700) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A384/A384700.seq). This counts distinct circles. The numbers of intersection points and regions are separate problems. [Blake Stone](https://github.com/blakestone-x/math/blob/36097f0b8bfcf28c8d98278c40a84a2e7f72ff9c/A384700/README.md) previously proved the same formula by correcting a count of triples for concyclic quadruples. This independent proof counts by symmetry axis and distances. This note has not been peer reviewed and makes no claim of priority.
