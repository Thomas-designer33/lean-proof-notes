# Blocks of four in two square-power series

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

One sequence starts with 1, 1, 1, 2 and the other with 1, −1, 1, 0. In each successive block of four, the first three entries share a parity, the last is even, and the first and third agree modulo four. Why do both sign choices give the same rules?

## Two equations, one question

Take a formal power series A over the integers with zero constant term. Write a(n) for its coefficient of degree n. For s equal to 1 or −1, solve

$$\Theta(A)=\sum_{j\ge1}(-1)^{j-1}A^{j^2}=\frac{x}{1-sx}=R.$$

The signs 1 and −1 give A354651 and A355151, respectively. The bilateral sum is 1−2Θ(A), with the same denominator and numerators 1−3x and 1−x. The title of A354651 gives 1/(1−x), whose constant term 1 contradicts the zero on the left. We use x/(1−x) as implied by formula (1) and the program in that entry.

For every k ≥ 0 the conclusions are

$$a(4k)\equiv0\pmod2,\quad a(4k+1)\equiv a(4k+2)\equiv a(4k+3)\pmod2,$$

$$a(4k+1)\equiv a(4k+3)\pmod4.$$

They hold for any R with zero constant, odd coefficients in every positive degree, and equal first and third entries modulo four in each block.

## The even squares copy the whole series

Factor one A out of the odd squares and collect the even squares with a plus sign in V.

$$U=1+A^8+A^{24}+\cdots,\qquad V=A^4+A^{16}+A^{36}+\cdots,\qquad AU=R+V.$$

Signs disappear modulo two. An even square is four times a square, and raising a series over the two-element field to the fourth power simply scales all degrees by four. Thus

$$V\equiv\Theta(A)^4\equiv R(x^4)\pmod2.$$

Consequently the coefficients of AU modulo two are 1+1 at positive multiples of four and 1 at all other positive degrees. The constant is zero. Each block reads 1, 1, 1, 0.

## Square the congruence once more

For any integral series F write F(x)² = F(x²)+2B(x). Squaring makes the cross term divisible by four. Applying the first congruence below to F² and then substituting x² for x in the same congruence gives the second.

$$F(x)^4\equiv F(x^2)^2,\qquad F(x)^8\equiv F(x^4)^2\pmod4.$$

Even squares are multiples of four. Odd squares are one more than a multiple of eight. Modulo four, V therefore has only even degrees and U has only degrees divisible by four. All odd coefficients of AU agree with those of R modulo four.

## Cancelling U

The constant coefficient of U is 1, and multiplication by U only mixes degrees in the same residue class modulo four. If a product vanishes on one class, induction in increasing degree forces its other factor to vanish there too. This works modulo two and modulo four.

Apply this to class 0 of AU, then to classes 2 and 3 of (1−x)AU, to obtain all the parity assertions. Finally class 3 of (1−x²)AU vanishes modulo four. Cancelling U gives the desired agreement of the first and third entries in every block.

## Why a solution exists

Start with the zero constant term. In degree n the only unknown is a(n) itself. Every nonlinear power uses at least two factors of positive degree, so all its contributions are already known. Subtraction determines a unique integral solution. Lean retains squares through the index 2N+1 and proves stability through degree N, with no analytic convergence assumption.

## Verification

Extract the project and run lake update. Then run lake build. Theorems solution and unique construct and characterize the solution. Theorem bilateral checks the normalization, blocks proves the general result, and A354651 and A355151 give the two instances.

## Source and scope

Paul D. Hanna · 2022-06-18 · [OEIS A354651](https://oeis.org/A354651) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A354/A354651.seq). See also Paul D. Hanna's [A355151](https://oeis.org/A355151), 21 June 2022. We count C.1 through C.3 for the two entries as one problem and use formula (1) of A354651. We leave the separate question about signs in A355151 aside. This note has not been peer reviewed and makes no claim of priority.
