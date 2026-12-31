# One triangle, two proofs and a correction

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Schulte’s antidiagonal formula and matrix inverse both hold. The intervening identity has an indexing and sign problem. Cancelling the middle factorials in a matrix product reveals the correction.

## Half a Schröder sum

Write $C_j=\binom{2j}{j}/(j+1)$ and $T(n,k)=\binom{2n+1}{2k+1}C_{n-k}$ for $0\le k\le n$. To sum antidiagonal $n$, put $m=n+1$ and define

$$V_r=\binom{m+r}{m-r}C_r,\qquad 0\le r\le m.$$

Taking $r=n-2k$ gives $T(n-k,k)=V_r$ and selects precisely the terms with $m-r$ odd. To see that the two parity classes have equal weight, observe

$$mV_r=\binom mr\binom{m+r}{m-1}.$$

The second factor is a polynomial of degree $m-1$ in $r$. Its $m$th difference vanishes, so $\sum_r(-1)^{m-r}V_r=0$. The total sum is the large Schröder number. For $m\ge1$, half of it is the little Schröder number.

$$\sum_{k=0}^{\lfloor n/2\rfloor}T(n-k,k)=\mathrm{A001003}(n+1).$$

## Narayana numbers in the product

Let $N(d,j)=\binom dj\binom{d+1}j/(j+1)$ be the Narayana triangle indexed from zero. Write $h_j=\mathrm{A103365}(j+1)$ for the first column of $N^{-1}$. Thus $\sum_{j=0}^dN(d,j)h_j=\mathbf1_{d=0}$.

Writing $T$ as a factorial ratio cancels the middle factorials.

$$T(k+d,k+j)T(k+j,k)=T(k+d,k)N(d,j).$$

Multiplying by $h_j$ and summing gives $TU=I$. Symmetry $N(d,j)=N(d,d-j)$ lets us use $h_{d-j}$ for $UT=I$. This proves the third conjecture.

$$U(n,k)=T(n,k)h_{n-k}.$$

## No initial value repairs the second formula

The printed formula uses $(-1)^k\mathrm{A103365}(k)$. The sequence begins at index 1 with $1,-1$. Even if an arbitrary $c$ is assigned at index 0, rows 1 and 2 require

$$3c-3=0,\qquad 10c-30-10=0.$$

These equations are incompatible. The first column of $TU=I$ gives the corrected identity with the already signed $h_k$.

$$\sum_{k=0}^n T(n,k)(2k+1)C_k\,\mathrm{A103365}(k+1)=\mathbf1_{n=0}.$$

## Verification

Extract the project and run lake update. Then run lake build. NarayanaBridge.antidiagonal proves the first identity. column, bridge, inverse_right and inverse_left verify the two-sided inverse. impossible and corrected address the printed second formula and its replacement.

## Source and scope

Werner Schulte · 2017-01-12 · [OEIS A281000](https://oeis.org/A281000) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A281/A281000.seq). See [A001263](https://oeis.org/A001263), [A103365](https://oeis.org/A103365), [A006318](https://oeis.org/A006318) and [A001003](https://oeis.org/A001003). Lean defines the little Schröder numbers at positive indices using Cloitre’s binomial sum and the factor of two recorded by Somos. The inverse column is defined by its unit triangular equations. This note has not been peer reviewed and makes no claim of priority.
