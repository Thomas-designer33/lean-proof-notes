# Why new Pascal boundaries bring in Fibonacci numbers

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The interior of [A276472](https://oeis.org/A276472) adds the two entries above as usual. Each new endpoint adds its inward neighbor to the previous endpoint. The first row is 1, the second is 1, 2. A pair of consecutive numbers explains several predictions in the entry.

## The same matrix on both sides

Read either side from the outside in as $(a,b)$. Computing the inward neighbor first gives $(2a+b,a+b)$ in the next row. The two initial vectors are $(1,2)$ and $(2,1)$. Set $n=m+2$ and $f=F_{2m},g=F_{2m+1}$, with $F_0=0,F_1=1$.

$$(T(n,1),T(n,2))=(2f+g,2g-f),\quad (T(n,n),T(n,n-1))=(f+2g,f+g).$$

Induction simply replaces $(f,g)$ by $(f+g,f+2g)$. The left entries are $L_{2n-3},L_{2n-4}$, or [A002878](https://oeis.org/A002878) and [A005248](https://oeis.org/A005248) at $n-2$. The right entries are $F_{2n-1},F_{2n-2}$, or [A001519](https://oeis.org/A001519) at $n$ and [A001906](https://oeis.org/A001906) at $n-1$.

Adding the endpoints gives $3T(n,n-1)$. Going back two rows gives the following identities for $n\ge4$. The first also holds at $n=3$ by the first row.

$$T(n,1)=T(n,n)-T(n-2,n-2),\qquad T(n,2)=T(n,n-1)-T(n-2,n-3).$$

## Only one pair of extra terms in the row sum

Let $S_n$ denote the row sum. Interior Pascal addition uses each old endpoint just once. Adding the new endpoints brings the multiplicity of every old entry to two, plus the two new inward neighbors.

$$S_{n+1}=2S_n+3F_{2n-1},\qquad S_2=3.$$

Induction gives the full and interior sums, three times [A105693](https://oeis.org/A105693) at $n-1$ and [A258109](https://oeis.org/A258109) at $n$. The Fibonacci formula extends the latter to zero at $n=2$.

$$S_n=3(F_{2n}-2^{n-1}),\qquad S_n-T(n,1)-T(n,n)=3(F_{2n-1}-2^{n-1}).$$

## Mirror pairs sum to multiples of three

The endpoint sum is a multiple of three, and interior addition preserves this property. Induction from row two gives

$$T(n,k)+T(n,n+1-k)\equiv0\pmod3.$$

Residues one and two reflect to each other, and zero reflects to zero. An odd row's middle entry pairs with itself, so it is divisible by three from row three on.

## Verification

Extract the project and run lake update. Then run lake build. PascalEdges.edges, sides, twoBack and depthThree describe the borders. Theorems totals and inside give the row sums. Theorems reflection and center prove the congruences.

## Source and scope

Yuriy Sibirmovsky · 2016-09-12 · [OEIS A276472](https://oeis.org/A276472) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A276/A276472.seq). This treats the borders, row sums and reflection questions in [A276472](https://oeis.org/A276472#FORMULA). All identities use the one-based recurrence. The first entry of row three in the two-row difference follows directly from the starting rows. This note has not been peer reviewed and makes no claim of priority.
