# Every positive modulus is an eventual period

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Peter Bala conjectured that [A277614](https://oeis.org/A277614) is eventually periodic modulo every positive integer. We give both a period and a starting point. Write $k=2^e q$ with $q$ odd. The shift by $k$ works for all $n\ge4e$.

## First separate the two parameters

$$n\ge4e\quad\Longrightarrow\quad a(n+k)\equiv a(n)\pmod{k}.$$

Allow $c$ connection types for each pair of callers. Let $M_c(r)$ count matchings of $r$ people, with singletons allowed. Expanding the two factors of $\exp(x+cx^2/2)$ gives

$$M_c(r)=\sum_{j=0}^{\lfloor r/2\rfloor}\binom r{2j}(2j-1)!!\,c^j,\qquad a(n)=M_n(n).$$

The empty matching contributes one. Distinguishing whether the final person is idle or paired gives $M_c(0)=M_c(1)=1$ and

$$M_c(r+2)=M_c(r+1)+(r+1)cM_c(r).$$

Shifting the index by $k$ preserves the recurrence coefficients modulo $k$, and $M_c(k+1)\equiv M_c(k)$. Induction from these two initial values gives

$$M_c(k+r)\equiv M_c(k)M_c(r)\pmod k.$$

## An even weight makes a full block disappear

If $c=2t$, combine one factor of two per pair with the odd double factorial. For $j\ge1$,

$$2^j(2j-1)!!=(2j)(2j-1)\cdots(j+1).$$

The first factor satisfies $2j\binom{k}{2j}=k\binom{k-1}{2j-1}$. Thus every nonempty matching term of $M_{2t}(k)$ is divisible by $k$, leaving $M_{2t}(k)\equiv1$. Modulo the odd factor $q$, every $c$ has an even representative. Since $M_c(r)$ is an integer polynomial in $c$, this settles the odd factor and also the entire claim for even $n$.

## Four steps gain a factor of two for odd weights

It remains to treat powers of two when $c=n$ is odd. Repeated substitution gives

$$M_c(r+4)=(1+(2r+5)c)M_c(r+1)+(r+1)c(1+(r+3)c)M_c(r).$$

The first coefficient is even. With $u=(r+1)c$, the second is $u(u+1)+2uc$, also even. Induction gives $2^e\mid M_c(r)$ for $r\ge4e$. Replacing weight $n+k$ by $n$ modulo $k$ makes both sides zero modulo $2^e$. Combining the coprime moduli finishes the proof.

## Verification

Extract the project and run lake update. Then run lake build. TelephonePeriod.recM derives the recurrence from the finite sum. The key lemmas are shift, evenBlock and tail. Theorems uniform and Bala give the quantitative and original conclusions.

## Source and scope

Paul D. Hanna · 2016-11-10 · [OEIS A277614](https://oeis.org/A277614) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A277/A277614.seq). [Peter Bala's observation](https://oeis.org/A277614#COMMENTS) was posted on April 16, 2023. The formal proof starts with Peter Luschny's finite sum, using subscriber count as the recurrence index. See the two-parameter definition of [A359762](https://oeis.org/A359762). Neither the period $k$ nor the sufficient starting index $4e$ is asserted to be minimal. This note has not been peer reviewed and makes no claim of priority.
