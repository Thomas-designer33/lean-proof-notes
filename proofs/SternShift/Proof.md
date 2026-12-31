# Two Stern formulas four places apart

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Let $f(0)=0,f(1)=1$ and set $f(2j)=2f(j)$ and $f(2j+1)=f(j)\oplus f(j+1)$, with bitwise exclusive or. Of the two formulas listed as unproved, the first holds and the second works only at the initial index. Changing the shift in the second formula from minus two to plus two gives an identity.

## Start at a binary boundary

Write $M_n=3\cdot2^n$ and $u_n=M_n-3$. Since $f(3)=3$, doubling gives $f(M_n)=M_n$. Let $T_n=f(M_n-1)$. The odd recurrence gives

$$T_{n+1}=T_n\oplus M_n,\qquad M_n=2^n\oplus 2^{n+1}.$$

The shared bit cancels when taken twice. Starting with $T_0=2$ gives $T_n=3\oplus2^n$. For $n\ge2$ there are no overlapping one-bits, so

$$f(u_n+2)=2^n+3.$$

## The middle term is always five

Doubling gives $f(M_{n-1}-2)=2T_{n-2}=6\oplus2^{n-1}$. Taking its exclusive or with $T_{n-1}$ cancels the high bit again. For all $n\ge2$,

$$f(u_n)=(6\oplus2^{n-1})\oplus(3\oplus2^{n-1})=5.$$

## The negative shift loses one doubling

For $n\ge3$, applying the odd recurrence at $u_n-2$ gives

$$f(u_n-2)=f(u_{n-1})\oplus(6\oplus2^{n-1})=3\oplus2^{n-1}=2^{n-1}+3.$$

The proposed formula therefore fails throughout $n\ge3$. At $n=2$ the argument is seven and the value really is seven. A further consequence is $f(n)\equiv n\pmod4$, since the outputs at adjacent inputs have opposite parity and there is no carry from the bottom bit.

## Verification

Extract the project and run lake update. Then run lake build. SternShift.first proves the first formula, second identifies every valid index for the second, actual and corrected give the true formulas at the two shifts, and defect proves divisibility of the difference by four.

## Source and scope

Antti Karttunen · 2015-12-10 · [OEIS A264977](https://oeis.org/A264977) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A264/A264977.seq). See the two final formulas in [A264977](https://oeis.org/A264977#FORMULA) with [A068156](https://oeis.org/A068156) and [A062709](https://oeis.org/A062709). The divisibility observation in [A265397](https://oeis.org/A265397) also follows from the mod-four relation already listed in A264977. This note has not been peer reviewed and makes no claim of priority.
