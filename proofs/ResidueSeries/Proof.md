# A four-step shift for two remainder series

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The [previous note](https://power-series-lean-notes.sparseridge256.chatgpt.site/HalfResidues-en.html) determines the Fibonacci and Pell remainders. Colin Barker proposed a rational generating function for each. In both denominators the same second-order recurrence appears in powers of degree four.

## Group four terms in a polynomial

Keep $tc=2$ and $U_0=0,U_1=1,U_{m+2}=U_m+tU_{m+1}$. Let $T_m$ start with the remainder at index $2m$ as its constant term. For odd $m$ with $U_m\ge c+1$, the previous formulas give

$$T_m=(1+x)U_m+B+x^4T_{m+2},\qquad B=x^3-x-c(1+x).$$

The stride-two recurrence is $U_{m+4}+U_m=(t^2+2)U_{m+2}$. Put $y=x^4,k=t^2+2,D=1-ky+y^2$. Summing the constant and recurrent parts separately yields

$$T_m=(1+x)\frac{U_m+y(U_{m+2}-kU_m)}{D}+\frac{B}{1-y}.$$

Equivalently, substitute the proposed right side into the four-step formula. The error satisfies $E_m=x^4 E_{m+2}$, so every coefficient vanishes.

## Restore the initial terms

Both sequences start at index two, with the original powers retained. The Fibonacci case has an exceptional remainder at $m=3$, so attach its tail at $m=5$. The Pell case already works from $m=3$.

$$A_{\rm Fib}=x^7+x^9+x^{10}T_5,\qquad A_{\rm Pell}=x^5+x^6T_3.$$

Set $Q_t=(1-x)(1+x^2)(1+tx^2-x^4)(1-tx^2-x^4)$. Since $(1+x)Q_t=(1-y)D$, simplification gives

$$Q_1A_{\rm Fib}=x^7(1-x+2x^2+x^3-3x^4+3x^5-6x^6+5x^7+x^8-x^9+2x^{10}-2x^{11}),$$

$$Q_2A_{\rm Pell}=x^5(1+3x-6x^4+6x^5+x^8-x^9).$$

## Verification

Extract the project and run lake update. Then run lake build. ResidueSeries.stride and formula establish the common tail identity. Theorems fibHead and pellHead check the initial terms, and fib and pell certify the complete formulas.

## Source and scope

Altug Alkan · 2016-03-22 · [OEIS A270708](https://oeis.org/A270708) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A270/A270708.seq). See [A270708](https://oeis.org/A270708#FORMULA) and [A270741](https://oeis.org/A270741#FORMULA). This note proves different predictions from the same two entries as its predecessor. This note has not been peer reviewed and makes no claim of priority.
