# A difference of inverse indices flips signs

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Starting at 2, the two inverse indices give 8−4=4. Starting at 4 brings us back to 2. The pairing comes from a reversible sign change in balanced ternary.

## Two indexing systems

Write a nonnegative integer in ordinary base three and read every 2 as −1, retaining the place values. From left to right multiply the nonzero digits by +1, −1, +1, −1 and so on, skipping zeros. This gives F, the map in A333773. Let G be its inverse. A333780 asks whether the following difference is a self-inverse permutation of the nonnegative integers.

$$A(n)=G(-n)-G(n).$$

## Separate the digits from the signs

The last balanced ternary digit of any integer z is −1, 0 or 1. The following quotient and digit are unique, and the absolute value of the quotient strictly decreases for nonzero z.

$$q(z)=\left\lfloor\frac{z+1}{3}\right\rfloor,\qquad d(z)=z-3q(z).$$

Let R read the ordinary digit 2 as −1, and let W write the balanced digit −1 back as 2. These operations are inverses digit by digit. Let T reverse the sign of the second, fourth, sixth and subsequent even-numbered nonzero digits from the left.

Zeros stay put. A second pass flips exactly the same positions, restoring every digit. Negating the entire integer changes signs but leaves the positions unchanged. Consequently

$$T(Tz)=z,\qquad T(-z)=-Tz,\qquad F=T\circ R,\qquad G=W\circ T.$$

## What the subtraction does

At a digit +1, subtracting the two ordinary codes in the order opposite first gives 2−1=1. At −1 it gives 1−2=−1. A zero contributes nothing. Summing with the original place values yields

$$W(-z)-W(z)=z.$$

Substitute T(n) for z and both inverse indices disappear.

$$G(-n)-G(n)=W(-T(n))-W(T(n))=T(n).$$

The leading nonzero digit determines the sign because all lower place values together weigh less. T keeps the leading digit, so nonnegative inputs stay nonnegative. Applying T again returns the original number.

## Fixed points and width

For example, the balanced form of 2 is 3−1. Flipping its second nonzero digit gives 3+1=4. Whenever a second nonzero digit exists it changes. Thus the only nonnegative fixed points are zero and the powers of three.

$$A(n)=n\iff n=0\ \text{or}\ n=3^j\ (j\ge0).$$

The transformation preserves the set of words of at most k balanced digits. Within each corresponding nonnegative interval all nonfixed elements are paired off.

$$2A(n)<3^k\iff 2n<3^k.$$

## Verification

Extract the project and run lake update. Then run lake build. Theorem append_digit checks the digit rule, inverse proves invertibility, and inverse_difference and digit_action reduce the index difference. Theorems A333780, fixed and blocks establish the self-inverse permutation, fixed points and invariant intervals.

## Source and scope

Rémy Sigrist · 2020-04-05 · [OEIS A333780](https://oeis.org/A333780) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A333/A333780.seq). The inverse indices refer to [A333773](https://oeis.org/A333773). The two entries are counted as one problem. The proof handles the signed difference and its nonnegativity before identifying it with natural-number subtraction. This note has not been peer reviewed and makes no claim of priority.
