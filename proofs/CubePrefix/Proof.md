# When a cube begins with its own base

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Write a positive integer $n$ and its cube in binary. When the cube starts with the bits of $n$, Howroyd observed that $n$ seems to be a power of two or close to a power of two times $\sqrt2$. The precise condition is a one-sided half-unit window, and there are infinitely many solutions of the second kind.

## From a prefix to a short interval

Dropping $k$ trailing bits leaves $n$ precisely if $n2^k\le n^3<(n+1)2^k$. Using $n^3=(n+1)(n^2-n+1)-1$ gives

$$n^2-n<2^k\le n^2.$$

If $k=2r$, the only possible square in this interval is $n^2$, so $n=2^r$. If $k=2r+1$, the integer $D_r=2\cdot4^r$ cannot be a square. Integrality makes the interval exactly equivalent to

$$n-\tfrac12<2^r\sqrt2<n.$$

## The next bit decides

Set $q_r=\lfloor\sqrt{D_r}\rfloor$. The only candidate at this scale is $n=q_r+1$. Doubling the half-unit condition gives

$$\left\lfloor(q_r+1)^3/D_r\right\rfloor=q_r+1\quad\Longleftrightarrow\quad q_{r+1}=2q_r+1.$$

On a miss we have $q_{r+1}=2q_r$. Thus the next bit of the binary expansion of $\sqrt2$ decides whether the candidate works.

## Both outcomes occur infinitely often

If every scale from $r$ onward missed, putting $v=2^j$ would give $q_{r+j}=v q_r$. Since the integer $D_r-q_r^2$ is at least one,

$$v^2\le D_{r+j}-(v q_r)^2<2v q_r+1.$$

This fails for large $v$. If every subsequent scale hit, use $q_{r+j}+1=v(q_r+1)$ and $(q_r+1)^2-D_r\ge1$ to obtain the same contradiction between quadratic and linear growth. Thus both outcomes recur infinitely often.

For $n\ge2$ the short interval cannot contain two distinct powers of two, so odd exponents give solutions outside the first family. The entry also includes zero separately.

## Verification

Extract the project and run lake update. Then run lake build. CubePrefix.digits links the actual digits to division, odd expresses the half-unit test via squares, all gives the classification, and digitTest, unbounded, gaps and extra give the bit test and infinitude results.

## Source and scope

Dhilan Lahoti · 2015-08-30 · [OEIS A261751](https://oeis.org/A261751) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A261/A261751.seq). See Andrew Howroyd’s 2019 observation in [A261751](https://oeis.org/A261751#COMMENTS). The formal proof uses integer arithmetic throughout. This note has not been peer reviewed and makes no claim of priority.
