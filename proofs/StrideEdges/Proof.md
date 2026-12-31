# Twelve identities from strides of three and five

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Starting with the [border theorem](https://power-series-lean-notes.sparseridge256.chatgpt.site/PascalEdges-en.html), we can handle many subsequences of the modified Pascal triangle $T$ at once. Every downward step applies the same matrix to two consecutive Fibonacci numbers.

## The trace controls the recurrence

Write $E_m=F_{2m}, O_m=F_{2m+1}$. For this column vector the one-, three- and five-step matrices are as follows. The last two have determinant one and traces 18 and 123.

$$M=\begin{pmatrix}1&1\\1&2\end{pmatrix},\quad M^3=\begin{pmatrix}5&8\\8&13\end{pmatrix},\quad M^5=\begin{pmatrix}34&55\\55&89\end{pmatrix}.$$

Hence every linear combination sampled at the chosen stride satisfies $f_{m+2}+f_m=k f_{m+1}$. Write $f=c+dU$ and choose $dr=(k-2)c$. This gives the affine recurrence

$$U_0=a,\quad U_1=b,\quad U_{m+2}=kU_{m+1}-U_m+r.$$

## Three linear combinations

Below $U(a,b,r)$ denotes term $m$ at $k=18$, with $m\ge0$. The three basic linear forms have coefficients $(3,4),(1,2),(-1,2)$ on $(E_{3m},O_{3m})$. The [third-layer formulas](https://power-series-lean-notes.sparseridge256.chatgpt.site/PascalEdges-en.html) supply the other two entries.

$$T(3m+3,1)=4U(1,19,0)=4+8U(0,9,8).$$

$$T(3m+4,3)=8U(1,10,-8).$$

$$T(3m+2,3m+2)=2+32U(0,1,1)=2U(1,17,0).$$

$$T(3m+3,3m+1)=4+32U(0,1,1).$$

$$T(3m+2,2)=2+16U(0,1,2)=2U(1,9,0).$$

The recurrences in order are [A049629](https://oeis.org/A049629), [A119032](https://oeis.org/A119032), [A133273](https://oeis.org/A133273), [A049664](https://oeis.org/A049664), [A007805](https://oeis.org/A007805), [A049683](https://oeis.org/A049683) and [A023039](https://oeis.org/A023039). A119032 and A133273 start at one, so we take their term $m+1$.

## Differences at consecutive starting rows

We also have $T(2m+1,2m+1)=F_{4m+1}$ and $T(5m+4,1)=11V_m$ where $V$ has $k=123,(a,b,r)=(1,124,0)$. The third column equals a shifted left edge plus four. Subtraction cancels that constant, giving identities for every $m\ge0$. Here $L$ denotes the Lucas numbers.

$$T(m+9,3)-T(m+5,3)=15F_{2m+9}.$$

$$T(m+9,3)-T(m+4,3)=11L_{2m+8}.$$

## Verification

Extract the project and run lake update. Then run lake build. StrideEdges.scale handles affine recurrences. Theorems thirdLeft, thirdRight, second, oddRight and fifthLeft verify the sampled rows, and gapFour and gapFive prove the differences.

## Source and scope

Yuriy Sibirmovsky · 2016-09-12 · [OEIS A276472](https://oeis.org/A276472) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A276/A276472.seq). See the [original entry](https://oeis.org/A276472#FORMULA), [A033889](https://oeis.org/A033889) and [A097842](https://oeis.org/A097842). Use $m=4(n-1)$ and $m=5(n-1)$ respectively in the last two identities to recover the proposed strides. The note uses the listed sequence formulas without addressing other combinatorial interpretations. This note has not been peer reviewed and makes no claim of priority.
