# A reflection that forces an odd quotient

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Why does dividing a coefficient just below the centre by a triangular number always give an odd integer? Replace the two in the quadratic term by a variable. Two reversals of the weights extract the entire triangular factor.

## A stronger statement than parity

For a positive integer n, Paul D. Hanna's question asks whether the following coefficient divided by Tₙ is always odd when t=2.

$$A_n(t)=[x^{n-1}]\prod_{k=1}^n(k+x+tkx^2),\qquad T_n=\frac{n(n+1)}2.$$

In fact there is an integer polynomial Qₙ satisfying

$$A_n(t)=T_n Q_n(t),\qquad Q_n(0)=1.$$

Thus at every integer t the quotient has the form 1+tz for some integer z. At n=3 we get A₃(t)=6+18t. Substituting two gives 42, and dividing by six gives seven.

## Reflecting an interval of weights

Write one factor as fᵤ(x). Take the weights from a through a+m and let B be the coefficient of degree m in their product.

$$f_u(x)=x+u(1+tx^2),\qquad B=[x^m]\prod_{i=0}^m f_{a+i}(x).$$

Reversing the list pairs a+i with a+m−i. Their sum is always D=2a+m, so modulo D reversal negates every weight. The congruences hold coefficient by coefficient in the integer polynomial ring.

$$f_{-u}(x)=-f_u(-x).$$

There are m+1 minus signs from the factors and m more from extracting degree m after replacing x by −x. Together these send B to −B. Reversal leaves the product unchanged, so

$$D\mid 2B.$$

## Insert a zero weight

First use weights one through n. Then D=n+1 and B=Aₙ(t). Insert weight zero. Its factor is simply x, so the same coefficient moves from degree n−1 to degree n. Now D=n.

$$n+1\mid 2A_n(t),\qquad n\mid 2A_n(t).$$

Consecutive integers are coprime, so their product divides 2Aₙ(t). Cancelling two shows that Tₙ divides Aₙ(t). Keeping t as an indeterminate ensures the quotient polynomial has integer coefficients.

## The constant term controls parity

Set t=0. To reach degree n−1 in the product of n linear factors we must take the constant from one factor and x from all others.

$$A_n(0)=1+2+\cdots+n=T_n.$$

Since Tₙ is positive, Qₙ(0)=1. Substituting t=2 now makes every nonconstant term even, proving the conjecture.

## Verification

Extract the project and run lake update. Then run lake build. Theorem mirror proves the reflection lemma and consecutive inserts the zero weight. Theorems normalized and all_parameters give the polynomial result. Theorems exact_division and A322894 verify divisibility and oddness.

## Source and scope

Paul D. Hanna · 2018-12-29 · [OEIS A322894](https://oeis.org/A322894) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A322/A322894.seq). We use n≥1 as in the definition. The formula comment starts at zero, where the denominator vanishes. See [A322893](https://oeis.org/A322893) for the numerator and [A322891](https://oeis.org/A322891) for the coefficient array. This note has not been peer reviewed and makes no claim of priority.
