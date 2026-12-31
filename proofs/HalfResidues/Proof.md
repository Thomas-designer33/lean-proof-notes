# Where two sequences of remainders equal one

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The [Fibonacci question](https://oeis.org/A270741) reduces $F_{n+2}-1$ modulo $F_{\lfloor n/2\rfloor}$. The [Pell question](https://oeis.org/A270708) reduces the sum of the first $n$ Pell numbers modulo $P_{\lfloor n/2\rfloor}$. On 23 March 2016, Michel Marcus observed patterns in the positions of one. Both problems fit a single formula.

## Partial sums and doubling

Choose positive integers $t,c$ with $tc=2$. Set $U_0=0,U_1=1,U_{n+2}=U_n+tU_{n+1}$ and $S_n=\sum_{j=0}^n U_j$. Then $tS_n+1=U_n+U_{n+1}$. For $t=1$ this gives $S_n=F_{n+2}-1$, while $t=2$ gives the Pell numbers.

Write $u=U_m,v=U_{m+1},\epsilon=m\bmod2$. Doubling and the Cassini identity give

$$U_{2m}=2uv-tu^2,\quad U_{2m+1}=u^2+v^2,\quad v^2=u^2+tuv+1-2\epsilon.$$

Substitution into the partial sum formula gives integer identities directly. This avoids dividing by $t$ modulo $u$.

$$S_{2m}+c\epsilon=u\big((c-1)u+(c+1)v\big),$$

$$S_{2m+1}+(c+2)\epsilon=1+u\big((c+1)u+(c+1+t)v\big).$$

## Locating the ones

For even $m$ the two remainders are zero and $1\bmod u$. For odd $m$ they are congruent to $-c,-c-1$. Only the size of the modulus matters. It is large enough from $F_5=5$ or $P_3=5$ onward. The earlier nontrivial exception comes from $F_3=2$, where $-3\equiv1\pmod2$.

$$\{n\ge2:a_{\rm Fib}(n)=1\}=\{7\}\cup\{4j+1:j\ge2\},$$

$$\{n\ge2:a_{\rm Pell}(n)=1\}=\{4j+1:j\ge1\}.$$

## Verification

Extract the project and run lake update. Then run lake build. HalfResidues.source identifies the Fibonacci definition, quotient gives the integer identities, and hitsFib and hitsPell prove both characterizations.

## Source and scope

Altug Alkan · 2016-03-22 · [OEIS A270741](https://oeis.org/A270741) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A270/A270741.seq). Both entries start at index two. The first term of [A222945](https://oeis.org/A222945), namely one, lies outside this range. Its remaining terms match the first set by [Sela Fried’s formula](https://arxiv.org/abs/2607.24832) recorded there. Lean proves the positions of the remainders. Fried’s counting formula is used for comparison only. This note has not been peer reviewed and makes no claim of priority.
