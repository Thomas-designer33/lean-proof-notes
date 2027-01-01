# Why seven consecutive selections are impossible

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Selecting a positive integer rules out its double and its three-halves rounded down. A gap conjecture becomes a descent problem. Seven consecutive selections would create a pattern that forces a smaller copy of itself.

## Three pairs of forbidden images

Scan the positive integers from one, keeping each integer unless an earlier selection has blocked it. Every selected x blocks F(x) together with one other number, as follows.

$$F(x)=\lfloor 3x/2\rfloor,\qquad G\colon 2x,\quad H\colon 2x+1,\quad J\colon 3x.$$

Consider consecutive gaps among the selections and among the rejections separately. The following pairs bound these two kinds of gaps, in that order.

$$G\colon (6,7),\qquad H\colon (6,9),\qquad J\colon (3,5).$$

In addition, J cannot have a rejection gap of four. The difficult bound is the second one for G, which rules out seven consecutive selections.

## Tripling preserves the colour

Focus on G and write G(x) for selection. The image of F is confined to residues zero and one modulo three. Hence all numbers congruent to five modulo six are selected. This gives the first bound and forces all numbers congruent to seven modulo nine to be rejected, since they are the F images of these compulsory selections.

If x is selected, the only potential blockers of 3x are 2x and, when integral, 3x/2. Selection of x already excludes both. Conversely, if x was rejected as a double, tripling the selected blocker gives a blocker of 3x.

If x is the F image of a selected y and y is even, then 2x=3y is selected. If y is odd, then 2x is two modulo three and its only possible blocker is x itself, already rejected. Again 2x is selected. In either case F(2x)=3x is rejected. Thus

$$G(3x)\ \Longleftrightarrow\ G(x).$$

There is also a parity restriction. If 9p+1 is selected, p must be even. Otherwise its half is rejected and is two modulo three, so it must be twice a selected v. Now 4v=9p+1 forces p to be three modulo four. Then (3p+1)/2 is five modulo six and must be selected, yet its F image is v, a contradiction.

## What seven selections would force

Suppose seven consecutive selections start at x. Since 2 is rejected, x is at least three. Let j be the first integer with F(j) at least x, namely the ceiling of 2x/3. If j is not a multiple of six, take the number congruent to five in its block of six starting at a multiple of six. Its F image lies inside the seven selections, a contradiction.

Indeed, if 6p<j≤6p+5, then x is at least 9p+1 and at most F(6p+5)=9p+7. Thus j=6p, so x is either 9p−1 or 9p.

Selection of 9p+1 forces p even. Half of 9p+4 is rejected and is two modulo three, so it must be even. Thus p=4k. Every number from 36k through 36k+5 is selected. Taking halves and F predecessors gives two intervals of rejections.

$$[18k,18k+2],\qquad [24k,24k+3].$$

Removing factors of three shows that 2k, 8k and 8k+1 are rejected. Only 9k+1 can block 18k+2, so 9k+1 is selected and k is even. Its predecessor 6k+1 is rejected, and the only possible blocker of 6k+1 is 4k+1.

## Three residues and a descent

We have reached a positive even k and positive integers r and s congruent to one and two modulo three respectively. Initially r=4 and s=8. They satisfy

$$\neg G(2k),\quad\neg G(8k),\quad G(rk+1),\quad\neg G(sk+1).$$

If k is two modulo three, sk+1 is five modulo six, impossible. If k is one modulo three, then 2k and 8k are both two modulo three. Their rejection forces k and 4k to be selected. Since k is even, its half is rejected and is two modulo three, so k/4 is also an integer and selected.

Now k/4, k and 4k are all one modulo three. Multiplication by four cycles the residues 1, 4 and 7 modulo nine. One of our three selections must therefore be seven modulo nine, impossible.

This leaves k=3v. Since v is positive and even, the odd number 3tv+1 can only be blocked by 2tv+1 for positive t. Together with invariance under tripling, this preserves the four conditions and both coefficient residues under

$$(k,r,s)\longmapsto(v,2s,2r).$$

The positive integer k cannot decrease indefinitely. This rules out seven consecutive selections.

## The other rules

H always selects numbers two modulo six, and J always selects numbers two modulo three. If every d consecutive positive integers contain a selection, then every block of ⌈3d/2⌉ integers starting at x≥2 contains a rejection. The F images of the d integers starting at ⌈2x/3⌉ all lie in that block. At the initial boundary 2 is selected and 3 rejected.

A rejection gap of four for J would have to run from 3m to 3m+4. The interior selections 3m+1 and 3m+3 force 2m+1, 2m+2 and m+1 to be rejected. Neither of the first two consecutive numbers can be two modulo three, so 2m+1 is divisible by three. Then m+1 is two modulo three, a contradiction.

## Verification

Extract the project and run lake update. Then run lake build. Theorem least_rule verifies the greedy definition. Theorems triple, even_index, aligned, descent and no_seven give the descent proof. Theorem stretch transfers the window bounds. A325518 through A325523 cover the six gap restrictions.

## Source and scope

Clark Kimberling · 2019-05-06 · [OEIS A325519](https://oeis.org/A325519) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A325/A325519.seq). The other entries are [A325518](https://oeis.org/A325518), [A325520](https://oeis.org/A325520), [A325521](https://oeis.org/A325521), [A325522](https://oeis.org/A325522) and [A325523](https://oeis.org/A325523). The conjecture for A325521 is under examples. Positive complements include numbers blocked by 1. The six restrictions count as one problem. This note has not been peer reviewed and makes no claim of priority.
