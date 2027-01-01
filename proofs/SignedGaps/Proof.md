# Why a complement can jump six but never five

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Three greedy sequences come with two gap conjectures each. A single recursion on the integers explains all six, and also predicts where one selection pattern reappears in reverse in the other two.

## Three views of one rule

Scan the positive integers in increasing order from one. Each selected x forbids two images from being selected later. Write A, B and C for the selected sets under these respective rules, corresponding to [A325417](https://oeis.org/A325417), [A325462](https://oeis.org/A325462), and [A325440](https://oeis.org/A325440).

$$A\colon (2x,3x+1),\quad B\colon (2x,3x-1),\quad C\colon (2x-1,3x-1).$$

For each rule the gaps between consecutive selections belong to the first set below, and the gaps between consecutive rejections belong to the second. Both colours occur infinitely often.

$$D=\{1,2,3,4\},\qquad E=\{1,2,3,4,6\}.$$

For instance, 11 and 17 are consecutive rejections in C, with all five integers in between selected. Why can a shorter gap of five never occur?

## Colouring the integers

Let G(t) mean that t is selected. Assign either colour to zero. For a nonzero t select it exactly when neither of its possible integer predecessors is selected. Ignore nonintegral predecessors.

$$G(t)\ \Longleftrightarrow\ \nexists u\in\mathbb Z,\ G(u)\ \land\ (2u=t\ \lor\ 3u+1=t).$$

Every predecessor has smaller absolute value. With zero rejected, reading t=x gives A and reading t=−x gives B. With zero selected, reading t=x−1 gives C. In C the number 1 maps to itself, but only earlier selections count, so it is retained.

A rejected odd number can only be a second image, hence is congruent to one modulo six. Any four consecutive integers contain two odd numbers two apart. They cannot both be rejected. This proves the gap bound for selections.

## Why six selections in a row are impossible

First observe that t and 3t have the same colour whenever t is a multiple of three. Away from zero neither can be a second image. If odd they are both selected. If even each has the opposite colour from its half. Divide both by two and apply induction.

$$3\mid t\quad\Longrightarrow\quad G(t)\longleftrightarrow G(3t).$$

If six consecutive nonzero integers were all selected, the halves of their three even members would be consecutive rejections. The restriction on rejected odd numbers forces these halves to be

$$6m,\quad 6m+1,\quad 6m+2.$$

The middle rejection forces 2m to be selected. The double of the last term, 12m+4, is selected, so its predecessor 4m+1 is rejected. This odd number is one modulo six, making m a multiple of three. The scaling rule now gives 2m and 6m the same colour, a contradiction. Thus rejections are at most six apart.

## The two orientations of a gap of five

Suppose two consecutive rejections are five apart, with all four intermediate numbers selected. Exactly one endpoint is odd.

If the right endpoint is odd, the left endpoint is 6m+2. The halves of the two interior even numbers, 3m+2 and 3m+3, are both rejected. Neither is one modulo three, so both would be even, impossible for consecutive numbers.

If the left endpoint is odd it equals 6m+1, forcing 2m to be selected. The two interior halves 3m+1 and 3m+2 are rejected. The latter must be even, so the former is odd and forces m to be selected. A nonzero m and its double cannot both be selected. At m equal to zero we would need both 1 and 2 rejected, yet rejecting 2 requires selecting 1.

## A pattern returns in reverse

There is a further consequence. Mark each positive integer as selected or rejected, and let A(x), B(x) and C(x) denote the respective marks. For a natural number b and a positive integer z, take j from 1 to 2ᵇ−1. With N equal to 6ᵇz we have

$$A(N-j)=C(N-j+1)=B(j)=B(N+j).$$

In fact, any negative t strictly between −2ᵇ and zero keeps its colour after translation by any integer multiple of 6ᵇ, even if we change the seed. Translation by a multiple of six preserves the types of predecessors present. Passing to a predecessor divides the translation by two or three, leaving a multiple of 6ᵇ⁻¹. The original predecessor has absolute value strictly below 2ᵇ⁻¹. Induction on b proves the claim.

For b=4 and z=1, the ten marks of B at positions 1 through 10 reappear backwards in A at 1286 through 1295 and in C at 1287 through 1296. Filled circles denote selections.

## Verification

Extract the project and run lake update. Then run lake build. Theorem least_rule connects the scan to the least available term. Theorems scale, no_six, no_five and both give the two gap restrictions. Three paired theorems named by OEIS identifiers apply the result. Theorem mirror proves the reflection formula.

## Source and scope

Clark Kimberling · 2019-05-03 · [OEIS A325445](https://oeis.org/A325445) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A325/A325445.seq). The first pair also includes [A325444](https://oeis.org/A325444). The other pairs are [A325526](https://oeis.org/A325526) and [A325527](https://oeis.org/A325527), then [A325530](https://oeis.org/A325530) and [A325531](https://oeis.org/A325531). Complements are taken in the positive integers, including numbers blocked by the initial 1. We count the six gap conjectures as one problem and prove containment in the stated sets. This note has not been peer reviewed and makes no claim of priority.
