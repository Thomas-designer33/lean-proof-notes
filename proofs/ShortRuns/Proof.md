# Does trimming every run change the growth constant?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Remove one copy from every run of Golomb’s sequence. The single 1 disappears first. In the long run both the exponent and the leading constant survive.

## From ten thousand terms to a limit

N. J. A. Sloane noted an apparent exponent of 0.640 after ten thousand terms of A319434. Interpreted as a power law at infinity, that exponent is slightly too large. Let g be the original sequence and a the shortened one, both indexed from 1.

$$\varphi=\frac{1+\sqrt5}{2},\qquad b=\varphi-1,\qquad C=\varphi^{1-b}.$$

$$\lim_{n\to\infty}\frac{a(n)}{n^b}=C,\qquad\lim_{n\to\infty}\frac{a(n)}{n^{0.640}}=0.$$

## Put back the missing positions

Golomb’s sequence is nondecreasing and each integer m occurs g(m) times. Let S(m) be the sum of the first m terms. The run of m ends at S(m) before trimming and at S(m)−m afterwards. Thus a(n)=m gives

$$S(m-1)-(m-1)<n\le S(m)-m.$$

Putting m positions back takes n+m into the original run of m. This gives the link between the sequences.

$$a(n)=g(n+a(n)).$$

## A pair of inverse functions

We derive the classical asymptotic for the original sequence from its run lengths. Take F and its integral W from zero. Since φb=1 and C(C/φ)ᵇ=1, the functions are inverses on the nonnegative half-line.

$$F(x)=Cx^b,\qquad W(x)=\frac{C}{\varphi}x^\varphi,\qquad F(W(x))=x.$$

By the mean value theorem the increment of W lies between successive values of F. Suppose eventually g and F are each at most K times the other. A constant R≥0 absorbs the initial terms. For all sufficiently large m, summing gives

$$\begin{aligned}F(m)&\le W(m+1)-W(m)\le F(m+1),\\ S(m)&\le K W(m+1)+R,\qquad W(m)\le K S(m)+R.\end{aligned}$$

## The error factor contracts

Set m=g(n), so S(m−1)<n≤S(m). Use the two bounds at m and m−1 respectively and apply the increasing function F. The inequality F(Kx+R)≤KᵇF(x)+F(R) gives

$$F(n)\le K^b(m+1)+F(R),\qquad m\le K^b F(n)+F(R)+1.$$

Start a strong induction with K=8 and R=0. Since 8ᵇ≤4 and both m and F(n) are at least one, these inequalities preserve a factor of eight. The first bound uses terms through m. When m=n use F(n)≤2n directly. The second needs terms only through m−1, always below n.

Let L be the infimum of all eventual factors K≥1. Both m and F(n) tend to infinity, so every factor strictly above Kᵇ absorbs the additive constants. Hence L≤Kᵇ. Raising to the power φ and taking the infimum forces L=1, proving that g(n)/F(n) tends to one.

$$L^\varphi\le K\quad\Longrightarrow\quad L^\varphi\le L,\qquad L\ge1.$$

## Return to the shortened sequence

Write N=n+a(n). Since a(n)=g(N) and b<1, the ratio n/N tends to one. A change of index now suffices. The second limit follows since b<16/25.

$$\frac nN=1-\frac{g(N)}N\longrightarrow1,\qquad \frac{a(n)}{n^b}=\frac{g(N)/N^b}{(n/N)^b}\longrightarrow C.$$

## Verification

Extract the project and run lake update. Then run lake build. Theorems golomb and shortened verify both block definitions, restore recovers the position, and coarse, improve, best and fine derive the original limit. Theorems A319434 and estimate_0640 check the two conclusions.

## Source and scope

N. J. A. Sloane · 2018-10-02 · [OEIS A319434](https://oeis.org/A319434) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A319/A319434.seq). For the classical asymptotic of [A001462](https://oeis.org/A001462), see [Marcus and Fine](https://www.jstor.org/stable/2314296) (1967). This note addresses the growth of the shortened sequence. The observation at 0.640 remains a finite-sample description. The separate nested formula in the entry is outside our scope. This note has not been peer reviewed and makes no claim of priority.
