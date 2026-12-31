# Ten alternate-row identities and one invariant

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

[Note 118](https://power-series-lean-notes.sparseridge256.chatgpt.site/PascalEdges-en.html#question) gives the edges of the modified Pascal triangle [A276472](https://oeis.org/A276472). The entry also predicts a family of Fibonacci products on alternate rows. A single pair of variables organizes them all.

## Doubling the index

For $m\ge0$, put $f=F_{2m}$ and $g=F_{2m+1}$, with $F_0=0,F_1=1$. The next pair is $(f+g,f+2g)$. This substitution preserves the first equation below and proves the other two by induction.

$$g^2-fg-f^2=1,\qquad F_{4m}=2fg-f^2,\qquad F_{4m+1}=f^2+g^2.$$

Insert these into the [edge formulas](https://power-series-lean-notes.sparseridge256.chatgpt.site/PascalEdges-en.html#question) and use the invariant to eliminate $g^2$. With $T(n,3)=T(n-1,1)+4$, this determines six entries.

$$T(2m+2,1)=1+5fg,\qquad T(2m+2,2)=2+5f^2,$$

$$T(2m+3,1)=4+5f(f+2g),\qquad T(2m+3,2)=3+5f(f+g),$$

$$T(2m+3,3)=5(1+fg),\qquad T(2m+4,3)=3+5g(f+g).$$

The first four products are [A081018](https://oeis.org/A081018), [A049684](https://oeis.org/A049684), [A003482](https://oeis.org/A003482) and [A058038](https://oeis.org/A058038) at $m$. The last two use [A206351](https://oeis.org/A206351) at $m+1$ and [A081016](https://oeis.org/A081016) at $m$.

## Divisibility from a single product

Set $v=f(f+g)$. It starts at zero and its next value is $(f+g)(2f+3g)=2v+3g(f+g)$, so $3\mid v$. Write $R=T(2m+3,2m+2)$ and $B=T(2m+3,2)$. Substitution gives

$$R=3(1+fg)+4v=F_{4m+4},\qquad B=3+5v=L_{4m+2}.$$

These are three times [A004187](https://oeis.org/A004187) at $m+1$ and [A049685](https://oeis.org/A049685) at $m$. Adding and subtracting gives

$$R+B=3F_{4m+3},\qquad \frac R3-\frac{T(2m+3,3)}5=4\frac v3.$$

The two sequences are [A033891](https://oeis.org/A033891) and [A092521](https://oeis.org/A092521), with the second used from $m=1$ as in the entry. Divisibility ensures exact quotients.

## Verification

Extract the project and run lake update. Then run lake build. AlternateEdges.cassini, doubling and thirdProduct provide the basic identities. Theorems evenRows, oddRows, thirdColumn and oddLinks verify the alternate-row formulas.

## Source and scope

Yuriy Sibirmovsky · 2016-09-12 · [OEIS A276472](https://oeis.org/A276472) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A276/A276472.seq). This addresses the alternate-row predictions in [A276472](https://oeis.org/A276472#FORMULA). The identifications use the cited Fibonacci and Lucas formulas, including the links from A206351 to A081018 and from A092521 to A058038. This note has not been peer reviewed and makes no claim of priority.
