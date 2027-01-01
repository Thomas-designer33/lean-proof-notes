# Why a triangle counts triangular matrices

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The last entry 61 in one row doubles to 122 at the start of the next. To see where the two comes from in a matrix, add a column and allow it to be empty.

## Two rules from two sums

Set T(0,0)=1. For n≥1 and 0≤k≤n, add the terms to the left of k in this row and the terms from k onward in the previous row. We will show that T(n,0) counts upper triangular binary matrices of order n with no zero row or column. The empty matrix counts once.

$$T(n,k)=\sum_{i<k}T(n,i)+\sum_{k\le i<n}T(n-1,i).$$

One step to the right changes a single term in each sum. The last entry equals the sum of the others in its row, so the row sum doubles that last entry. Row zero stands alone.

$$\begin{aligned}T(n,k+1)&=2T(n,k)-T(n-1,k) &&(0\le k<n),\\T(n+1,0)&=2T(n,n)&&(n\ge1),\\T(1,0)&=1.\end{aligned}$$

## Allow some empty columns

Append r columns on the right and allow each to be empty. Every original column and every row must still contain a one. Write F(n,r) for the count and w(r)=2ʳ−1. The bottom row can put ones only in the last ordinary column and the extra columns.

Temporarily allow the last ordinary column to be empty too. After filling the nonempty bottom row, we have n rows and r+1 optional columns above it. Subtract the boards that never use the newly optional column.

$$F(0,r)=1,\qquad F(n+1,r)=w(r+1)F(n,r+1)-w(r)F(n,r).$$

## Shift the diagonal by one column

Start U(n,0,r)=F(n,r) and use the horizontal rule for T. This rule acts in the same way for every r, so each fixed column k inherits the matrix recurrence. Write D(n,r)=U(n,n,r) and take one more step.

$$\begin{aligned}U(n+1,k,r)&=w(r+1)U(n,k,r+1)-w(r)U(n,k,r) &&(k\le n),\\D(n+1,r)&=w(r+1)\big(2D(n,r+1)-D(n,r)\big).\end{aligned}$$

One optional column separates D from F. In row one, D(1,r)=w(r+1) and F(1,r+1)=2ʳ⁺¹. Multiply the diagonal recurrence by 2ʳ⁺¹. The two terms in parentheses now take the induction hypothesis at r+1 and r respectively. Their difference gives F(n+1,r+1).

$$2^{r+1}D(n,r)=w(r+1)F(n,r+1)\qquad(n\ge1).$$

## Back to the triangle

Take r=0. Since w(0)=0 and w(1)=1, the matrix recurrence feeds straight into the shift identity.

$$F(n+1,0)=F(n,1)=2D(n,0)\qquad(n\ge1).$$

This supplies the doubling rule. Since F(0,0)=F(1,0)=1, reading each row from left to right gives U(n,k,0)=T(n,k). In particular, T(n,0)=F(n,0).

## Verification

Extract the project and run lake update. Then run lake build. Theorem count proves finiteness and counts the matrices. Theorem shift proves the identity. Theorems triangle_model and agrees establish existence and uniqueness on the triangular domain for the original two sums. A318301 states the left-edge result.

## Source and scope

Nicolas Nagel · 2018-08-24 · [OEIS A318301](https://oeis.org/A318301) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A318/A318301.seq). The matrix definition is from [A005321](https://oeis.org/A005321). Lean lists rows from bottom to top, recording each by the set of columns containing a one. Our related note [FishburnFractions](https://github.com/Thomas-designer33/lean-proof-notes/tree/main/proofs/FishburnFractions) concerns continued fractions for the matrix generating function. Here we count only the identity with A318301. This note has not been peer reviewed and makes no claim of priority.
