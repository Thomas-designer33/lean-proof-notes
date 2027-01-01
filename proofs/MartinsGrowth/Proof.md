# The golden ratio in repeated addition

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Start with two ones. Read each term $m$ in turn and append $m$ new terms, each obtained by adding $m$ to the current last term. Wagner Martins estimated a growth exponent near 1.625 and asked whether it converges. We prove that the exact exponent is the golden ratio.

## Bounds from the first index

Following A364090, take $a(1)=a(2)=1$. The sequence begins $1,1,2,3,5,7,10,13,16,21,\ldots$. With $\varphi=(1+\sqrt5)/2$, we have for every $N\ge1$

$$2^{-10}N^\varphi\le a(N)\le 2^{26}N^\varphi,\qquad \lim_{N\to\infty}\frac{\log a(N)}{\log N}=\varphi.$$

The constants have slack. The proof assumes no power law and makes no inference from these bounds alone about a limit of $a(N)/N^\varphi$.

## Two contributions from one block

For prefix sums write $u_n=a(n+1)$ and set

$$S_k=\sum_{i<k}u_i,\qquad T_k=\sum_{i<k}u_i^2.$$

Reading $u_i$ appends $u_i$ terms and adds $u_i^2$ to the last one. Thus for $n\ge1$ there are $k=K(n)$ completed blocks and $r$ steps of the next block with

$$n=1+S_k+r,\qquad u_n=1+T_k+r u_k,\qquad 0\le r<u_k.$$

Set $K(0)=0$. Both $K$ and $u$ are nondecreasing, and $K(n)<n$ for positive $n$. In particular $u_{n+1}-u_n\le u_{K(n)}\le u_n$, with equality in the first comparison for $n\ge1$.

## Three integer inequalities

Put $N=n+1$, $k=K(n)$ and $j=\lfloor k/2\rfloor$. We need only

$$N^2\le8(k+1)u_n,\qquad (k+1)u_j\le4N,\qquad u_n^2\le4N^3u_{K(k)}.$$

For the first bound apply Cauchy–Schwarz to $2,r,u_0,\ldots,u_{k-1}$. Their sum is $N$, their sum of squares is $4+r^2+T_k\le4u_n$, and there are at most $2(k+1)$ terms. For the second, use just the latter half of the completed blocks. If $k>0$, then $(k-j)u_j\le S_k\le N$ and $k+1\le4(k-j)$. The corresponding bounds for zero index or an empty prefix hold directly.

The third bound looks back two levels. First $T_k\le S_ku_k$ gives $u_n\le Nu_k$. Now telescope the squares. For $i<k$ the difference factor is at most $u_{K(k)}$ and the sum factor is at most $3u_i$, so

$$u_k^2=1+\sum_{i<k}(u_{i+1}-u_i)(u_{i+1}+u_i)\le 1+3S_ku_{K(k)}\le4Nu_{K(k)}.$$

Combining the bounds gives the third inequality. Retaining the earlier index $K(k)$ makes the error in the upper-bound induction contract.

## Bounding the reading position

Write $X_n=\log(n+1)$, $Y_n=\log u_n$, $L=\log2$ and $\beta=2-\varphi$. The golden ratio satisfies

$$\beta(1+\varphi)=1,\qquad \varphi\beta^2=2\varphi-3,\qquad 0<\beta<1/2.$$

We prove $Y_n\ge\varphi X_n-10L$ by strong induction. The base case is immediate. For $n>0$, apply the induction hypothesis at $j<n$ and use $X_k\le X_j+L$ together with the second integer inequality. This yields

$$(1+\varphi)X_k\le X_n+14L,\qquad X_k\le\beta X_n+7L.$$

Substitute this bound in the logarithmic form of the first inequality to get

$$Y_n\ge2X_n-X_k-3L\ge\varphi X_n-10L.$$

Both the lower bound and the estimate on the reading position now hold at every index.

## One level further back

Apply the position bound once more to get $X_{K(k)}\le\beta^2 X_n+12L$. Use a separate strong induction for $Y_n\le\varphi X_n+26L$. At $n>0$ the third inequality and the induction hypothesis give

$$2Y_n\le3X_n+Y_{K(k)}+2L\le(3+\varphi\beta^2)X_n+(28+12\varphi)L.$$

The main term is exactly $2\varphi X_n$, and the error is at most $52L$. This closes the upper bound. Restoring $N=n+1$ and exponentiating gives the two power bounds. Dividing the logarithmic bounds by $\log N$ gives the claimed limit.

## Verification

Extract the project and run lake update. Then run lake build. Theorem cursor_spec obtains the block identities from the recursion, power_bounds gives the uniform bounds, and martins proves the logarithmic limit.

## Source and scope

Wagner Martins · 2023-07-09 · [OEIS A364090](https://oeis.org/A364090) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A364/A364090.seq). We follow the indexing and repetition counts in the entry and its Python program. The value 1.625 is an empirical estimate in the entry. The theorem answers the convergence question. This note has not been peer reviewed and makes no claim of priority.
