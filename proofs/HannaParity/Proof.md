# Two steps determine the parity

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Hanna conjectured that every coefficient of an implicit generating function from degree two onward is even. Modulo two, its denominator factors repeat every two steps. Two further steps tell us precisely which coefficients contain just one factor of two.

## Follow the remainder

In a formal power series ring put $D_0=1$ and write

$$D_n=\prod_{j=1}^n(1-jxA),\qquad A=\sum_{n\ge 0}\frac{x^n}{D_n}=\sum_{n\ge 0} a_n x^n.$$

The denominators are units since their constant terms are one. Multiply the remainder after the term indexed by $n$ by $D_n$. It satisfies

$$R_0=A-1,\qquad R_{n+1}=(1-(n+1)xA)R_n-x^{n+1}.$$

The equation says exactly that $x^{n+1}\mid R_n$ for every $n$. This is coefficientwise equality and requires no analytic convergence.

## One period is enough

Work modulo a positive integer $m$. Since $1-(j+m)xA=1-jxA$, subtracting the shifted recursions gives by induction

$$R_{m+n}-x^mR_n=D_n\bigl(R_m-x^m R_0\bigr).$$

The left side is divisible by $x^{n+1}$ and $D_n$ is a unit. Since this holds for every $n$, the expression in parentheses must vanish. A solution therefore satisfies a finite algebraic equation.

$$F_m(A):=R_m(A)-x^m(A-1)=0.$$

There is at most one solution. The recursion gives $R_j(A)-R_j(B)=(A-B)U_j$ with $U_0=1$. Each step preserves the constant term one of $U_j$, so $U_m-x^m$ is a unit. Subtracting two solutions gives $A=B$, even for composite moduli.

## Two steps and four

Modulo two, $1-2xA=1$, so $F_2(A)=(1-xA)(A-1-x)$. The first factor is a unit, giving

$$A\equiv 1+x\pmod 2.$$

Now work modulo four. Substitute $A=1+x+2B$ in the four-step recursion. All terms containing two factors of $2B$ vanish, leaving

$$F_4(1+x+2B)\equiv 2(1+x^3)(B-x^2-x^3-x^4)\pmod 4.$$

Taking $B=x^2+x^3+x^4$ gives a solution. Uniqueness identifies it with the reduction of the series. Hence

$$A\equiv 1+x+2(x^2+x^3+x^4)\pmod 4.$$

This proves the conjecture. In fact $a_2,a_3,a_4$ are all two modulo four and every coefficient from $a_5$ onward is divisible by four.

## Why a solution exists

Start at $A_0=1$. Once $R_n(A_n)$ is divisible by $x^{n+1}$, set

$$A_{n+1}=A_n-R_{n+1}(A_n).$$

The correction is still divisible by $x^{n+1}$, so earlier coefficients do not change. By the difference formula the new remainder equals the old one times $1-U_{n+1}$, gaining another factor of $x$. Stabilization of each coefficient gives a solution. The same difference formula proves uniqueness. This works over any commutative ring.

## Verification

Extract the project and run lake update. Then run lake build. HannaParity.criterion encodes the original equation. Theorems exists_unique and closed_iff establish unique existence and the periodic identity. Theorem hanna verifies parity separately, and residues and tail give the refinement modulo four.

## Source and scope

Paul D. Hanna · 2013-05-04 · [OEIS A225294](https://oeis.org/A225294) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A225/A225294.seq). This proves the [parity conjecture for A225294](https://oeis.org/A225294#COMMENTS) directly from the defining product denominators. The modulo-four result and the general periodic equation are extensions. This note has not been peer reviewed and makes no claim of priority.
