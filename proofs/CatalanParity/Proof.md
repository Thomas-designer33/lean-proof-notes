# A parity conjecture fails at index 2048

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The proposed test looks at the middle digit of the squared exponent. The true test reads the first two bits of the exponent itself. The difference yields infinitely many counterexamples.

## The question and the corrected rule

Let the integral series $C=x+C^2$ and $A$ both start with $x$, with $A(A-C)=x^2$. The proposed odd indices are $2^k$ with an odd-length binary square $k^2$ whose middle digit is zero. For $k=11$, the square is $1111001_2$ and its middle digit is one. Yet $a(2048)$ is odd.

Here is the precise rule. Keep exponent zero and every exponent that starts with binary $10$.

$$a(n)\equiv1\pmod 2\quad\Longleftrightarrow\quad n=2^k,\quad k=0\ \text{or}\ \exists j\ge0,\quad 2\cdot2^j\le k<3\cdot2^j.$$

## Only the diagonal survives composition

Work in characteristic two and write $W=A-C$. Eliminate $C(W)$ between $C(W)=x^2+W(W)$ and $C(W)=W+C(W)^2$ to get

$$W=x^2+x^4+W(W)+W(W)^2.$$

Try $W=\sum b_i x^{2^i}$. Frobenius pairs each off-diagonal contribution with its transpose. Each diagonal term then sends its coefficient to two adjacent positions, with the initial correction $x^2+x^4$.

$$W(W)=\sum_i b_i x^{2^{2i}},\qquad (b_0,b_1,b_2)=(0,1,0),\qquad b_i=b_{\lfloor i/2\rfloor}\quad(i\ge3).$$

Sparsity needs proof. Write $P_m$ for the first $m$ terms. If $x^t$ divides $W-P_m$, then $x^{2t}$ divides $W(W)-P_m(P_m)$. The outer error is evaluated at a series of order two. The inner error enters an additive polynomial with no linear term. Both precisions double. Induction gives $W\equiv P_m\bmod x^{2^m}$. Adding back $C=\sum x^{2^i}$ finishes the proof.

## An infinite family

Take $k=23\cdot 2^j$. The prefix stays $10$. Its square $529\cdot 4^j$ has $10+2j$ bits and hence no single middle digit. Every such $2^k$ contradicts the prediction.

For existence over the integers set $U=A-C$ and update $U\leftarrow Y-Y^2$ with $Y=x^2-U(U)$. In $x^2\mathbb Z[[x]]$, inputs agreeing modulo $x^d$ for $d\ge2$ give outputs agreeing modulo $x^{d+1}$ or better. Each coefficient stabilizes to a unique solution since the compositional inverse of $C$ is $x-x^2$.

## Verification

Extract the project and run lake update. Then run lake build. CatalanParity.parity proves the recursive criterion. Theorems counterexample and family certify the individual and parametric failures.

## Source and scope

Paul D. Hanna · 2024-07-07 · [OEIS A373310](https://oeis.org/A373310) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A373/A373310.seq). The proposed exponent set is [A279430](https://oeis.org/A279430). Lean assumes the defining equations and leading terms. The existence argument and the binary reading of the recursion are given in prose. This note has not been peer reviewed and makes no claim of priority.
