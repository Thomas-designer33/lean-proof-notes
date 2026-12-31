# The last digit and the best modulus for a Stirling sum

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A last-digit observation for Penson and Gorska’s sequence predicts that every term ends in one. Treating it as a weighted sum of Stirling numbers of the second kind also gives the largest common divisor of the errors after any column cutoff.

## Move the denominator into the weights

Write $S(n,k)$ for the Stirling numbers of the second kind. For $n\ge1$ the sum is

$$a(n)=\sum_{k=1}^n S(n,k)w_k,\qquad w_k=\frac{(k+2)!(k+3)!}{144}.$$

Starting from $w_1=1$, each step multiplies by $(k+3)(k+4)$. The weights are integers and each divides every later weight.

## One column determines the last digit

Since $S(n,1)=1$ and $w_2=20$, every term is one modulo twenty. Retain one more column and use $S(n,2)=2^{n-1}-1$ and $w_3=600$ to obtain

$$a(n)\equiv1+20(2^{n-1}-1)\pmod{600}.$$

## Why the modulus cannot be larger

Let $C_r(n)$ retain the first $r$ columns, taking $S(n,k)=0$ for $k>n$. Every remaining weight is a multiple of $w_{r+1}$. In row $r+1$ only the diagonal term remains and its value is exactly $w_{r+1}$. Thus for every positive integer $M$,

$$\bigl(\forall n\ge1,\ a(n)\equiv C_r(n)\pmod M\bigr)\quad\Longleftrightarrow\quad M\mid w_{r+1}.$$

## Verification

Extract the project and run lake update. Then run lake build. StirlingCut.scaled checks division in the original sum, optimal gives the equivalence, and last and finer verify the two congruences. The code’s w i denotes the weight of column i+1.

## Source and scope

Karol A. Penson and Katarzyna Gorska · 2015-10-05 · [OEIS A262960](https://oeis.org/A262960) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A262/A262960.seq). The question comes from the [last-digit observation in A262960](https://oeis.org/A262960#COMMENTS). The Stirling numbers are Mathlib’s Nat.stirlingSecond. This note has not been peer reviewed and makes no claim of priority.
