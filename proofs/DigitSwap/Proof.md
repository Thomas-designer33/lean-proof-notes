# Three digit counts reduce to a swap

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Concatenate the number of odd digits, the total digit count and the number of even digits, in that order. Repeat. Why do 33 and 220 alternate while 22 and 231 stay put?

## Four numbers account for every outcome

Write f for this step. Zero has one digit. Drop leading zeros after concatenation and keep trailing zeros. For example, 33 has two odd digits, two digits in total and zero even digits, giving 220. In return, 220 gives 033, or 33.

Every nonnegative integer eventually reaches one of these three orbits. The proof works in every base of at least seven, interpreting the following strings in that base.

$$22\longmapsto22,\qquad231\longmapsto231,\qquad33\longleftrightarrow220.$$

## Reduce the length to at most three

Let B be the base, L the current digit count, and k the number of digits in L. Each count is at most L, so the output has at most 3k digits. This shortens the input whenever L>3. For k=1 this is immediate. For k≥2 use

$$3k<B^{k-1}\le L.$$

The strict inequality starts at 6<B. Increasing k by one adds only three on the left and multiplies the middle term by B.

## The digit sum is even

Once L≤3, let u count the odd digits. Each field fits one digit. The sum of the three output digits is 2L, so the number of odd digits in the output is even. Dropping an initial zero leaves that count unchanged. The next state has two or three digits and zero or two odd digits.

$$u+L+(L-u)=2L.$$

## Two indicators change places

Write the current length as 2+x and the number of odd digits as 2y, where x and y are each zero or one. The next output consists of the digits

$$P(x,y)=(2y,\ 2+x,\ 2+x-2y)_B.$$

The leading digit survives exactly when y is one, giving length 2+y. It is always even, while the other two digits both have parity x. The output therefore has 2x odd digits. The next concatenation swaps the two indicators.

$$f(P(x,y))=P(y,x).$$

Equal indicators give fixed points and unequal ones alternate. In decimal P(x,y)=22+11x+198y, giving 22 and 231 on the diagonal and 33 and 220 off it.

## Verification

Extract the project and run lake update. Then run lake build. Theorem descend proves length reduction and enter proves the parity constraint. Theorems transposition and tail give the swap and the full tail for B≥7. A308005 and cycles give the decimal conclusion.

## Source and scope

N. J. A. Sloane · 2019-05-12 · [OEIS A308005](https://oeis.org/A308005) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A308/A308005.seq). The field order here is odd count, total length, even count. [Coppenbarger](https://www.fq.math.ca/Papers1/56-2/coppenbarger03242018.pdf) studies a related variant with the total length first. Only the orbit question of A308005 is counted. This note has not been peer reviewed and makes no claim of priority.
