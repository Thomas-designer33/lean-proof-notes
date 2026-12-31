# Reverse the columns of the ceiling sum

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Why does a double sum of ceilings count triples with $x+y=z$? After the columns are reversed, the row and column terms cancel. The correction has the size of a rectangle.

## From triples to a rectangle

Let $T(m)$ count integer triples satisfying $1\le x\le y<z\le m$ and $x+y=z$. Hurt conjectured

$$\sum_{i,j=1}^n\left\lceil\frac{i+j-n+3}{2}\right\rceil=T(3n).$$

For fixed $z$, choose $x$ between $1$ and $\lfloor z/2\rfloor$, with $y=z-x$. This is Chai Wah Wu's count in the entry. Pairing consecutive summands gives

$$T(m)=\sum_{z=1}^m\lfloor z/2\rfloor=\lfloor m/2\rfloor\lceil m/2\rceil.$$

## Reverse, then start at zero

Write the original row and column as $i+1,n-j$ for $0\le i,j<n$. The cell becomes $2+\lceil(i-j)/2\rceil$. Write $i=2a+u$ and $j=2b+v$ with remainders $u,v$ modulo two. The key line is

$$\left\lceil\frac{i-j}{2}\right\rceil=a-b+u(1-v).$$

There is no need to split into parity cases. Double the proposed answer and subtract $i-j$. The excess is $u(1-v)+(1-u)v$, which is nonnegative. Its complement in one is $uv+(1-u)(1-v)$, also nonnegative. This characterizes the ceiling even for negative inputs.

On summation, $a-b$ cancels. The term $u(1-v)$ marks the intersections of odd rows and even columns in the new indexing. There are $\lfloor n/2\rfloor\lceil n/2\rceil$ such cells. The sum is therefore

$$2n^2+T(n)=\bigl(n+\lfloor n/2\rfloor\bigr)\bigl(n+\lceil n/2\rceil\bigr)=T(3n).$$

## Every odd dilation

Replace the constant $2$ in each cell by $k(k+1)$. The same rectangle remains. For all nonnegative integers $n,k$,

$$\sum_{i,j=1}^n\left\lceil\frac{i+j-n+2k(k+1)-1}{2}\right\rceil=T\bigl((2k+1)n\bigr).$$

## Verification

Extract the project and run lake update. Then run lake build. ReversedGrid.specification identifies the triples, square handles an arbitrary integer constant, and general and A173102 give the extension and the original conjecture.

## Source and scope

Wesley Ivan Hurt · 2015-03-12 · [OEIS A173102](https://oeis.org/A173102) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A173/A173102.seq). The [entry history](https://oeis.org/A173102/internal) also records earlier formulas by Colin Barker and the count given by Chai Wah Wu in 2020. This note concerns Hurt's double ceiling sum and includes the known triple count in its formal proof. This note has not been peer reviewed and makes no claim of priority.
